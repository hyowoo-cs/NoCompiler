//! The typed checker's results for one function, as Rust inference reads them
//! (`nocompiler-typed check --export-json`, format `nocompiler-typed export v0`): the
//! signature (parameters, input registers, precondition, capabilities), the variable each entry
//! register holds, the loops (head, last, variables, measure) and the edge substitutions.
//!
//! These are hints for the search only (sampling, candidate ranking): every fact a certificate
//! carries is still checked, and type-derived facts enter the theorem only through the proved
//! lemmas on the Lean side.

// (loops, thetas, outputs: read by the candidate ranking to come)
#![allow(dead_code)]

use serde_json::Value;

use super::inference::Rng;

/// A linear term `k + Σ c·v` over the export's variables.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lin {
    pub k: i128,
    pub terms: Vec<(i128, u32)>,
}

/// A Presburger formula (with the typed checker's `mul` atom `z = x·y`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fm {
    True,
    False,
    /// `a ≤ b`
    Le(Lin, Lin),
    /// `a = b`
    Eq(Lin, Lin),
    /// `d ∣ e`
    Dvd(i128, Lin),
    And(Vec<Fm>),
    Or(Vec<Fm>),
    Not(Box<Fm>),
    /// `z = x·y`
    Mul(Lin, Lin, Lin),
}

/// A byte capability of a signature: `base ↦ bytes[len]` (when `guard` holds).
#[derive(Clone, Debug)]
pub struct Cap {
    pub guard: Fm,
    pub base: Lin,
    pub len: Lin,
    pub rw: bool,
}

/// A function's signature.
#[derive(Clone, Debug, Default)]
pub struct Sig {
    pub params: Vec<u32>,
    /// `(register number, value)` at entry.
    pub ins: Vec<(u8, Lin)>,
    pub pre: Vec<Fm>,
    /// Borrowed and taken byte capabilities.
    pub caps: Vec<Cap>,
    pub outs: Vec<(u8, Lin)>,
    pub stack: u64,
}

/// A loop of the typed checker: head and last instruction (word index in the function), the
/// loop variables, the measure.
#[derive(Clone, Debug)]
pub struct Loop {
    pub head: usize,
    pub last: usize,
    pub vars: Vec<u32>,
    pub meas: Option<Lin>,
}

/// An edge substitution `θ` into a loop head (`from = None`: the entry).
#[derive(Clone, Debug)]
pub struct Theta {
    pub from: Option<usize>,
    pub to: usize,
    pub theta: Vec<(u32, Lin)>,
}

/// One function's typed results.
#[derive(Clone, Debug)]
pub struct FnTypes {
    pub name: String,
    pub names: Vec<String>,
    pub sig: Sig,
    /// The entry variable each (callee-saved, ABI) register holds: `(register, variable)`.
    pub reg_var: Vec<(u8, u32)>,
    pub loops: Vec<Loop>,
    pub thetas: Vec<Theta>,
    /// The linked entry address, when the export was made against an image.
    pub entry: Option<u64>,
}

fn int(v: &Value) -> Option<i128> {
    match v {
        Value::String(s) => s.parse().ok(),
        Value::Number(n) => n.as_i64().map(i128::from),
        _ => None,
    }
}

fn lin(v: &Value) -> Option<Lin> {
    let k = int(v.get("const")?)?;
    let terms = v
        .get("terms")?
        .as_array()?
        .iter()
        .map(|t| Some((int(t.get(0)?)?, t.get(1)?.as_u64()? as u32)))
        .collect::<Option<Vec<_>>>()?;
    Some(Lin { k, terms })
}

fn fm(v: &Value) -> Option<Fm> {
    if let Some(s) = v.as_str() {
        return match s {
            "tt" => Some(Fm::True),
            "ff" => Some(Fm::False),
            _ => None,
        };
    }
    let o = v.as_object()?;
    let (key, a) = o.iter().next()?;
    let list = |a: &Value| a.as_array()?.iter().map(fm).collect::<Option<Vec<_>>>();
    Some(match key.as_str() {
        "le" => Fm::Le(lin(a.get(0)?)?, lin(a.get(1)?)?),
        "eq" => Fm::Eq(lin(a.get(0)?)?, lin(a.get(1)?)?),
        "dvd" => Fm::Dvd(int(a.get(0)?)?, lin(a.get(1)?)?),
        "and" => Fm::And(list(a)?),
        "or" => Fm::Or(list(a)?),
        "not" => Fm::Not(Box::new(fm(a)?)),
        "mul" => Fm::Mul(lin(a.get(0)?)?, lin(a.get(1)?)?, lin(a.get(2)?)?),
        _ => return None,
    })
}

fn regs(v: &Value) -> Option<Vec<(u8, Lin)>> {
    v.as_array()?
        .iter()
        .map(|p| Some((p.get(0)?.as_u64()? as u8, lin(p.get(1)?)?)))
        .collect()
}

fn cap(v: &Value) -> Option<Cap> {
    let b = v.get("kind")?.get("bytes")?;
    Some(Cap {
        guard: fm(v.get("guard")?)?,
        base: lin(b.get("base")?)?,
        len: lin(b.get("len")?)?,
        rw: b.get("mode")?.as_str()? == "rw",
    })
}

fn sig(v: &Value) -> Option<Sig> {
    let caps = v
        .get("borrow")?
        .as_array()?
        .iter()
        .filter_map(|b| cap(b.get("cap")?))
        .chain(v.get("take")?.as_array()?.iter().filter_map(cap))
        .collect();
    let pre = fm(v.get("pre")?)?;
    Some(Sig {
        params: v
            .get("params")?
            .as_array()?
            .iter()
            .map(|p| p.as_u64().map(|x| x as u32))
            .collect::<Option<_>>()?,
        ins: regs(v.get("inRegs")?)?,
        pre: match pre {
            Fm::And(v) => v,
            Fm::True => vec![],
            f => vec![f],
        },
        caps,
        outs: regs(v.get("outRegs")?)?,
        stack: v.get("stack").and_then(int).unwrap_or(0).max(0) as u64,
    })
}

impl FnTypes {
    /// The function `name` of an RV64 export (`--export-json`); `None` when the export is of
    /// another format or does not hold the function.
    pub fn from_json(j: &Value, name: &str) -> Option<FnTypes> {
        if j.get("target").and_then(Value::as_str) == Some("aarch64") {
            return Self::from_a64_json(j, name);
        }
        if j.get("format")?.as_str()? != "nocompiler-typed export v0" {
            return None;
        }
        let names = j
            .get("names")?
            .as_array()?
            .iter()
            .map(|n| n.as_str().unwrap_or("").to_string())
            .collect();
        let f = j
            .get("functions")?
            .as_array()?
            .iter()
            .find(|f| f.get("name").and_then(Value::as_str) == Some(name))?;
        let sig = sig(j.get("sigs")?.get(name)?)?;
        let reg_var = f
            .get("regVar")?
            .as_array()?
            .iter()
            .map(|p| Some((p.get(0)?.as_u64()? as u8, p.get(1)?.as_u64()? as u32)))
            .collect::<Option<_>>()?;
        let loops = f
            .get("loops")?
            .as_array()?
            .iter()
            .map(|l| {
                Some(Loop {
                    head: l.get("head")?.as_u64()? as usize,
                    last: l.get("last")?.as_u64()? as usize,
                    vars: l
                        .get("vars")?
                        .as_array()?
                        .iter()
                        .map(|v| v.as_u64().map(|x| x as u32))
                        .collect::<Option<_>>()?,
                    meas: l.get("meas").and_then(lin),
                })
            })
            .collect::<Option<_>>()?;
        let thetas = f
            .get("thetas")?
            .as_array()?
            .iter()
            .map(|t| {
                Some(Theta {
                    from: t.get("from")?.as_u64().map(|x| x as usize),
                    to: t.get("to")?.as_u64()? as usize,
                    theta: t
                        .get("theta")?
                        .as_array()?
                        .iter()
                        .map(|p| Some((p.get(0)?.as_u64()? as u32, lin(p.get(1)?)?)))
                        .collect::<Option<_>>()?,
                })
            })
            .collect::<Option<_>>()?;
        Some(FnTypes {
            name: name.to_string(),
            names,
            sig,
            reg_var,
            loops,
            thetas,
            entry: f.get("entry").and_then(Value::as_u64),
        })
    }

    /// The function `name` of an AArch64 export (`--export-json`: per function its `sig`,
    /// `regVar` and loops; no edge substitutions).
    fn from_a64_json(j: &Value, name: &str) -> Option<FnTypes> {
        let f = j
            .get("functions")?
            .as_array()?
            .iter()
            .find(|f| f.get("name").and_then(Value::as_str) == Some(name))?;
        if !f.get("error").is_none_or(Value::is_null) {
            return None;
        }
        Some(FnTypes {
            name: name.to_string(),
            names: vec![],
            sig: sig(f.get("sig")?)?,
            reg_var: f
                .get("regVar")?
                .as_array()?
                .iter()
                .map(|p| Some((p.get(0)?.as_u64()? as u8, p.get(1)?.as_u64()? as u32)))
                .collect::<Option<_>>()?,
            loops: f
                .get("loops")?
                .as_array()?
                .iter()
                .map(|l| {
                    Some(Loop {
                        head: l.get("head")?.as_u64()? as usize,
                        last: l.get("last")?.as_u64()? as usize,
                        vars: vec![],
                        meas: None,
                    })
                })
                .collect::<Option<_>>()?,
            thetas: vec![],
            entry: None,
        })
    }

    /// `FILE.json:FN` (the `cert infer --left-typed` argument).
    pub fn load(spec: &str) -> Result<FnTypes, String> {
        let (file, name) = spec
            .rsplit_once(':')
            .ok_or_else(|| format!("{spec}: FILE.json:FN expected"))?;
        let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
        let j: Value = serde_json::from_str(&text).map_err(|e| format!("{file}: {e}"))?;
        FnTypes::from_json(&j, name)
            .ok_or_else(|| format!("{file}: no typed export of {name} (format v0)"))
    }
}

// ---------------------------------------------------------------------------------------------
// Loop trip counts (hints for the loop alignment)

impl Lin {
    /// `self[θ]`: each variable θ binds replaced by its expression.
    fn subst(&self, theta: &[(u32, Lin)]) -> Lin {
        let mut out = Lin {
            k: self.k,
            terms: vec![],
        };
        for &(c, v) in &self.terms {
            match theta.iter().find(|b| b.0 == v) {
                Some((_, e)) => {
                    out.k += c * e.k;
                    for &(d, w) in &e.terms {
                        out.add_term(c * d, w);
                    }
                }
                None => out.add_term(c, v),
            }
        }
        out
    }
    fn add_term(&mut self, c: i128, v: u32) {
        match self.terms.iter_mut().find(|t| t.1 == v) {
            Some(t) => t.0 += c,
            None => self.terms.push((c, v)),
        }
        self.terms.retain(|t| t.0 != 0);
    }
}

/// A loop's iterations from its entry: `start / step` with `start` over the entry registers
/// (`(register, coefficient)`, the constant dropped).
#[derive(Clone, Debug, PartialEq)]
pub struct Trips {
    pub head: u64,
    pub start: Vec<(u8, i128)>,
    pub step: i128,
}

impl FnTypes {
    /// Each loop's trip count, from its measure, the edge into its head (the start) and its back
    /// edge (the decrease per iteration), over the entry registers (the inputs' parameters and
    /// the registers' entry variables). Loops without a measure, a constant decrease or a start
    /// over the entry registers are left out. Needs the linked entry (`entry`).
    pub fn trips(&self) -> Vec<Trips> {
        let Some(entry) = self.entry else {
            return vec![];
        };
        let reg_of = |v: u32| -> Option<u8> {
            self.sig
                .ins
                .iter()
                .find(|(_, e)| e.k == 0 && e.terms == [(1, v)])
                .map(|p| p.0)
                .or_else(|| self.reg_var.iter().find(|p| p.1 == v).map(|p| p.0))
        };
        let mut out = vec![];
        for l in &self.loops {
            let Some(m) = &l.meas else { continue };
            let back = self
                .thetas
                .iter()
                .find(|t| t.to == l.head && t.from == Some(l.last));
            let into = self
                .thetas
                .iter()
                .find(|t| t.to == l.head && t.from != Some(l.last));
            let (Some(back), Some(into)) = (back, into) else {
                continue;
            };
            let dec = m.sub(&m.subst(&back.theta));
            if !dec.terms.is_empty() || dec.k <= 0 {
                continue;
            }
            let start = m.subst(&into.theta);
            let regs: Option<Vec<(u8, i128)>> = start
                .terms
                .iter()
                .map(|&(c, v)| reg_of(v).map(|r| (r, c)))
                .collect();
            let Some(mut regs) = regs else { continue };
            if regs.is_empty() {
                continue;
            }
            regs.sort();
            out.push(Trips {
                head: entry + 4 * l.head as u64,
                start: regs,
                step: dec.k,
            });
        }
        out
    }
}

/// The visit ratio `(kl, kr)` (`ratios`' form: `k:1` or `1:k`, `k ≤ max`) the trip counts of a
/// left and a right loop predict: the left head is visited `kl / kr` times as often, when the two
/// starts are proportional over the same entry registers.
pub fn predicted_ratio(l: &Trips, r: &Trips, max: usize) -> Option<(usize, usize)> {
    if l.start.len() != r.start.len() || l.start.iter().zip(&r.start).any(|(a, b)| a.0 != b.0) {
        return None;
    }
    // visits_L / visits_R = (cL / stepL) / (cR / stepR), the same for every register
    let (num, den) = (l.start[0].1 * r.step, r.start[0].1 * l.step);
    if den == 0
        || l.start
            .iter()
            .zip(&r.start)
            .any(|(a, b)| a.1 * r.step * den != b.1 * l.step * num)
    {
        return None;
    }
    let max = max as i128;
    if num > 0 && den > 0 && num % den == 0 && num / den <= max {
        Some(((num / den) as usize, 1))
    } else if num > 0 && den > 0 && den % num == 0 && den / num <= max {
        Some((1, (den / num) as usize))
    } else {
        None
    }
}

// ---------------------------------------------------------------------------------------------
// Evaluation over a (partial) assignment

/// A partial assignment of the export's variables.
pub type Env = std::collections::HashMap<u32, i128>;

impl Lin {
    pub fn eval(&self, env: &Env) -> Option<i128> {
        let mut s = self.k;
        for &(c, v) in &self.terms {
            s = s.checked_add(c.checked_mul(*env.get(&v)?)?)?;
        }
        Some(s)
    }
    fn vars(&self) -> impl Iterator<Item = u32> + '_ {
        self.terms.iter().filter(|t| t.0 != 0).map(|t| t.1)
    }
    /// `self − other`
    fn sub(&self, o: &Lin) -> Lin {
        let mut terms = self.terms.clone();
        for &(c, v) in &o.terms {
            match terms.iter_mut().find(|t| t.1 == v) {
                Some(t) => t.0 -= c,
                None => terms.push((-c, v)),
            }
        }
        terms.retain(|t| t.0 != 0);
        Lin {
            k: self.k - o.k,
            terms,
        }
    }
    /// The single variable `v` with coefficient 1 (`v + k`).
    pub fn var_plus(&self) -> Option<(u32, i128)> {
        match self.terms.as_slice() {
            [(1, v)] => Some((*v, self.k)),
            _ => None,
        }
    }
}

impl Fm {
    /// Three-valued: `None` when a variable it needs is unassigned.
    pub fn eval(&self, env: &Env) -> Option<bool> {
        Some(match self {
            Fm::True => true,
            Fm::False => false,
            Fm::Le(a, b) => a.eval(env)? <= b.eval(env)?,
            Fm::Eq(a, b) => a.eval(env)? == b.eval(env)?,
            Fm::Dvd(d, e) => *d != 0 && e.eval(env)?.rem_euclid(*d) == 0,
            Fm::Mul(z, x, y) => Some(z.eval(env)?) == x.eval(env)?.checked_mul(y.eval(env)?),
            Fm::Not(g) => !g.eval(env)?,
            Fm::And(v) => {
                let mut unknown = false;
                for g in v {
                    match g.eval(env) {
                        Some(false) => return Some(false),
                        None => unknown = true,
                        _ => {}
                    }
                }
                if unknown {
                    return None;
                }
                true
            }
            Fm::Or(v) => {
                let mut unknown = false;
                for g in v {
                    match g.eval(env) {
                        Some(true) => return Some(true),
                        None => unknown = true,
                        _ => {}
                    }
                }
                if unknown {
                    return None;
                }
                false
            }
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Signature-guided sampling

/// Where the sampled buffers start: above the untyped sampler's (`0x1000_0000 + …`) small
/// values, one 16 MiB slot each (16 MiB aligned).
const BUF_BASE: i128 = 0x1000_0000;
const BUF_SLOT: i128 = 0x0100_0000;

/// What the precondition says of one variable alone: bounds and a residue.
#[derive(Clone, Debug)]
struct Dom {
    lo: Option<i128>,
    hi: Option<i128>,
    /// `v ≡ r (mod d)`
    modulus: Option<(i128, i128)>,
}

impl Sig {
    /// The parameters a capability is based at (`base = ρ + k`): they get buffer addresses.
    fn address_params(&self) -> Vec<u32> {
        let mut v: Vec<u32> = self
            .caps
            .iter()
            .filter_map(|c| c.base.var_plus().map(|p| p.0))
            .collect();
        v.dedup();
        v
    }

    fn dom(&self, v: u32) -> Dom {
        let mut d = Dom {
            lo: None,
            hi: None,
            modulus: None,
        };
        for f in &self.pre {
            match f {
                // a ≤ b with a single variable on one side: c·v + k ≤ 0 or ≥ 0
                Fm::Le(a, b) => {
                    let e = a.sub(b); // e ≤ 0
                    if let [(c, w)] = e.terms.as_slice() {
                        if *w != v || *c == 0 {
                            continue;
                        }
                        // c·v ≤ −k
                        let rhs = -e.k;
                        if *c > 0 {
                            let h = rhs.div_euclid(*c);
                            d.hi = Some(d.hi.map_or(h, |x: i128| x.min(h)));
                        } else {
                            // (−c)·v ≥ k  ⇒ v ≥ ceil(k / −c)
                            let c2 = -*c;
                            let l = -((-e.k).div_euclid(c2));
                            d.lo = Some(d.lo.map_or(l, |x: i128| x.max(l)));
                        }
                    }
                }
                Fm::Dvd(m, e) => {
                    if let [(1, w)] = e.terms.as_slice() {
                        if *w == v && *m > 0 {
                            d.modulus = Some((*m, (-e.k).rem_euclid(*m)));
                        }
                    }
                }
                _ => {}
            }
        }
        d
    }

    /// Equations `Σ … = …` that define one variable (coefficient ±1) from the others.
    fn definitions(&self, fixed: &[u32]) -> Vec<(u32, Lin)> {
        let mut defs: Vec<(u32, Lin)> = Vec::new();
        for f in &self.pre {
            if let Fm::Eq(a, b) = f {
                let e = a.sub(b); // e = 0
                if let Some(&(c, v)) = e.terms.iter().find(|(c, v)| {
                    (*c == 1 || *c == -1) && !fixed.contains(v) && !defs.iter().any(|(w, _)| w == v)
                }) {
                    // v = −(e − c·v)/c
                    let mut rest = e.clone();
                    rest.terms.retain(|t| t.1 != v);
                    let rest = if c == 1 {
                        Lin {
                            k: -rest.k,
                            terms: rest.terms.iter().map(|&(c, w)| (-c, w)).collect(),
                        }
                    } else {
                        rest
                    };
                    defs.push((v, rest));
                }
            }
        }
        defs
    }

    /// All variables the signature's entry mentions.
    fn vars(&self) -> Vec<u32> {
        let mut vs: Vec<u32> = self.params.clone();
        for (_, e) in &self.ins {
            vs.extend(e.vars());
        }
        vs.sort();
        vs.dedup();
        vs
    }

    /// One assignment of the parameters that meets the precondition, if a few tries find one.
    pub fn sample(&self, rng: &mut Rng) -> Option<Env> {
        self.sample_at(rng, BUF_BASE)
    }

    /// The byte buffers of an assignment: `(base, len)` of each unguarded capability whose
    /// extent the assignment determines.
    pub fn buffers(&self, env: &Env) -> Vec<(u64, u64)> {
        self.caps
            .iter()
            .filter(|c| c.guard == Fm::True)
            .filter_map(|c| {
                let (b, n) = (c.base.eval(env)?, c.len.eval(env)?);
                (b >= 0 && n > 0 && b + n <= 1 << 64).then_some((b as u64, n as u64))
            })
            .collect()
    }

    /// `sample` with the buffers above `buf_base` (an ISA's sampler keeps its own regions).
    pub fn sample_at(&self, rng: &mut Rng, buf_base: i128) -> Option<Env> {
        let addr = self.address_params();
        let defs = self.definitions(&addr);
        let free: Vec<u32> = self
            .vars()
            .into_iter()
            .filter(|v| !defs.iter().any(|(w, _)| w == v))
            .collect();
        let doms: Vec<(u32, Dom)> = free.iter().map(|&v| (v, self.dom(v))).collect();
        for _ in 0..64 {
            let mut env = Env::new();
            for (v, d) in &doms {
                let x = if let Some(slot) = addr.iter().position(|a| a == v) {
                    // a slot of its own, the slots' group drawn (no address is a constant)
                    let group = addr.len() as i128 * rng.below(1 << 20) as i128;
                    buf_base + BUF_SLOT * (group + slot as i128)
                } else {
                    pick(rng, d)
                };
                let x = match d.modulus {
                    Some((m, r)) => x + (r - x).rem_euclid(m),
                    None => x,
                };
                let step = d.modulus.map_or(1, |m| m.0);
                let x = match d.hi {
                    Some(h) if x > h => x - (x - h + step - 1) / step * step,
                    _ => x,
                };
                env.insert(*v, x);
            }
            for _ in 0..defs.len() {
                for (v, e) in &defs {
                    if let Some(x) = e.eval(&env) {
                        env.insert(*v, x);
                    }
                }
            }
            let ok = self.pre.iter().all(|f| f.eval(&env) == Some(true))
                && self.ins.iter().all(|(_, e)| e.eval(&env).is_some());
            if ok {
                return Some(env);
            }
        }
        None
    }

    /// The entry registers of an assignment.
    pub fn registers(&self, env: &Env) -> Vec<(u8, u64)> {
        self.ins
            .iter()
            .filter_map(|(r, e)| Some((*r, e.eval(env)? as u64)))
            .collect()
    }

    /// Does an entry state meet the precondition, as far as the input registers determine the
    /// variables (`None`: some atom names a variable the registers do not determine)?
    pub fn admits(&self, regs: &dyn Fn(u8) -> u64) -> Option<bool> {
        let mut env = Env::new();
        // a register whose value names one unknown variable determines it; repeat
        for _ in 0..=self.ins.len() {
            let mut changed = false;
            for (r, e) in &self.ins {
                let unknown: Vec<(i128, u32)> = e
                    .terms
                    .iter()
                    .filter(|t| t.0 != 0 && !env.contains_key(&t.1))
                    .copied()
                    .collect();
                let [(c, v)] = unknown.as_slice() else {
                    continue;
                };
                let rest: i128 = e.k
                    + e.terms
                        .iter()
                        .filter(|t| t.1 != *v)
                        .map(|t| t.0 * env.get(&t.1).copied().unwrap_or(0))
                        .sum::<i128>();
                // the register value minus the rest, read as a signed 64-bit number
                let diff = (regs(*r) as i128 - rest) as u64 as i64 as i128;
                if diff % c != 0 {
                    return Some(false);
                }
                let x = diff / c;
                // an unsigned reading when the variable cannot be negative
                let d = self.dom(*v);
                let x = if x < 0 && d.lo.is_some_and(|l| l >= 0) {
                    x + (1i128 << 64) / c.abs()
                } else {
                    x
                };
                env.insert(*v, x);
                changed = true;
            }
            if !changed {
                break;
            }
        }
        let mut all = true;
        for f in &self.pre {
            match f.eval(&env) {
                Some(false) => return Some(false),
                None => all = false,
                _ => {}
            }
        }
        all.then_some(true)
    }
}

/// A value for a variable with domain `d`: small values, the bounds, or uniform in a window.
fn pick(rng: &mut Rng, d: &Dom) -> i128 {
    let lo = d.lo.unwrap_or(0);
    let hi = d.hi.unwrap_or(lo + 200).max(lo);
    let span = (hi - lo).min(1 << 20) as u64;
    match rng.below(8) {
        0 => lo,
        1 => hi,
        2..=4 => lo + rng.below(span.min(16) + 1) as i128,
        _ => lo + rng.below(span.min(256) + 1) as i128,
    }
}

// ---------------------------------------------------------------------------------------------
// Entry facts from the signature

impl Sig {
    /// The variables an input register names alone (`r = v + k`): `v = r − k`.
    fn reg_of(&self, names: &[&str; 32]) -> std::collections::HashMap<u32, String> {
        let mut m = std::collections::HashMap::new();
        for (r, e) in &self.ins {
            if let Some((v, k)) = e.var_plus() {
                let t = match k {
                    0 => names[*r as usize & 31].to_string(),
                    k if k > 0 => format!("({} - {k})", names[*r as usize & 31]),
                    k => format!("({} + {})", names[*r as usize & 31], -k),
                };
                m.entry(v).or_insert(t);
            }
        }
        m
    }

    /// Candidate entry facts over the input registers, in the certificate notation: the
    /// precondition's atoms (equations, bounds, divisibility by a power of two) and the relations
    /// between input registers that share variables (`a1 = ρ + 8n`, `a0 = ρ`). Candidates only:
    /// the checker keeps those the signature entails (`sigEntails`), so a wrong reading of a
    /// bound as an unsigned comparison costs a query, never soundness.
    pub fn entry_facts(&self, names: &[&str; 32]) -> Vec<String> {
        let m = self.reg_of(names);
        let term = |e: &Lin| -> Option<String> {
            let mut parts: Vec<String> = Vec::new();
            for &(c, v) in &e.terms {
                let r = m.get(&v)?;
                parts.push(match c {
                    0 => continue,
                    1 => r.clone(),
                    c if c > 0 => format!("{c} * {r}"),
                    c => format!("0 - {} * {r}", -c),
                });
            }
            if e.k != 0 || parts.is_empty() {
                parts.push(if e.k >= 0 {
                    e.k.to_string()
                } else {
                    format!("0 - {}", -e.k)
                });
            }
            Some(format!("({})", parts.join(" + ")))
        };
        fn go(f: &Fm, term: &dyn Fn(&Lin) -> Option<String>) -> Option<String> {
            Some(match f {
                Fm::Eq(a, b) => format!("{} == {}", term(a)?, term(b)?),
                Fm::Le(a, b) => format!("{} <=u {}", term(a)?, term(b)?),
                Fm::Dvd(d, e) if *d > 1 && (*d as u128).is_power_of_two() && *d < 1 << 63 => {
                    format!("({} & {}) == 0", term(e)?, d - 1)
                }
                Fm::Or(v) => format!(
                    "({})",
                    v.iter()
                        .map(|g| go(g, term))
                        .collect::<Option<Vec<_>>>()?
                        .join(" || ")
                ),
                _ => return None,
            })
        }
        let mut out: Vec<String> = Vec::new();
        let mut atoms: Vec<&Fm> = Vec::new();
        fn flat<'a>(f: &'a Fm, out: &mut Vec<&'a Fm>) {
            match f {
                Fm::And(v) => v.iter().for_each(|g| flat(g, out)),
                f => out.push(f),
            }
        }
        self.pre.iter().for_each(|f| flat(f, &mut atoms));
        for f in atoms {
            // a single-variable bound or residue is already in the per-register bounds
            if let Some(t) = go(f, &term) {
                out.push(t);
            }
        }
        // input registers sharing variables: their difference (a multiple, an order)
        for (i, (r1, e1)) in self.ins.iter().enumerate() {
            for (r2, e2) in &self.ins[i + 1..] {
                let d = e2.sub(e1);
                if d.terms.len() != 1 || d.terms.len() == e1.terms.len() + e2.terms.len() {
                    continue;
                }
                let (a, b) = (names[*r1 as usize & 31], names[*r2 as usize & 31]);
                let c = d.terms[0].0.unsigned_abs();
                if c > 1 && c.is_power_of_two() && c < 1 << 63 && d.k == 0 {
                    out.push(format!("(({b} - {a}) & {}) == 0", c - 1));
                }
                out.push(format!("{a} <=u {b}"));
                out.push(format!("{b} <=u {a}"));
            }
        }
        out.sort();
        out.dedup();
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn l(k: i128, t: &[(i128, u32)]) -> Lin {
        Lin {
            k,
            terms: t.to_vec(),
        }
    }

    /// 16 ≤ n ≤ 128, 8 ∣ n; m = 4n + 8; n + m ≤ 256: every sample meets them.
    #[test]
    fn samples_meet_the_precondition() {
        let (n, m, rho) = (1, 2, 0);
        let s = Sig {
            params: vec![rho, n, m],
            ins: vec![
                (10, l(0, &[(1, rho)])),
                (11, l(0, &[(1, n)])),
                (12, l(0, &[(1, m)])),
            ],
            pre: vec![
                Fm::Le(l(16, &[]), l(0, &[(1, n)])),
                Fm::Le(l(0, &[(1, n)]), l(128, &[])),
                Fm::Dvd(8, l(0, &[(1, n)])),
                Fm::Eq(l(0, &[(1, m)]), l(8, &[(4, n)])),
                Fm::Le(l(0, &[(1, n), (1, m)]), l(256, &[])),
                Fm::Dvd(8, l(0, &[(1, rho)])),
            ],
            caps: vec![Cap {
                guard: Fm::True,
                base: l(0, &[(1, rho)]),
                len: l(0, &[(8, n)]),
                rw: false,
            }],
            outs: vec![],
            stack: 0,
        };
        let mut rng = Rng(0x1234_5678_9abc_def1);
        let mut seen = std::collections::HashSet::new();
        for _ in 0..200 {
            let env = s.sample(&mut rng).expect("a sample");
            assert!(s.pre.iter().all(|f| f.eval(&env) == Some(true)), "{env:?}");
            assert!(env[&rho] >= BUF_BASE);
            let regs = s.registers(&env);
            let get = |r: u8| regs.iter().find(|x| x.0 == r).map_or(0, |x| x.1);
            assert_eq!(s.admits(&get), Some(true));
            seen.insert(env[&n]);
        }
        assert!(seen.len() >= 3, "{seen:?}");
        // a state with n = 12 breaks 8 ∣ n
        let get = |r: u8| match r {
            10 => 0x1000_0000,
            11 => 12,
            12 => 56,
            _ => 0,
        };
        assert_eq!(s.admits(&get), Some(false));
    }

    /// `a1 = ρ + 8n` determines n from a0 and a1.
    #[test]
    fn admits_solves_affine_inputs() {
        let (rho, n) = (0, 1);
        let s = Sig {
            params: vec![rho, n],
            ins: vec![(10, l(0, &[(1, rho)])), (11, l(0, &[(1, rho), (8, n)]))],
            pre: vec![Fm::Le(l(0, &[(1, n)]), l(100, &[]))],
            ..Default::default()
        };
        let ok = |a1: u64| move |r: u8| if r == 10 { 0x1000_0000 } else { a1 };
        assert_eq!(s.admits(&ok(0x1000_0000 + 8 * 7)), Some(true));
        assert_eq!(s.admits(&ok(0x1000_0000 + 8 * 101)), Some(false));
        assert_eq!(s.admits(&ok(0x1000_0000 + 3)), Some(false));
    }

    /// Trip counts from the measure and the edges: `k` from `n` by 1 against `j` from `n` by 2
    /// predict the left head visited twice as often (2:1).
    #[test]
    fn trip_counts_predict_the_ratio() {
        let lin = |k: i128, terms: &[(i128, u32)]| Lin {
            k,
            terms: terms.to_vec(),
        };
        let f = |step: i128| FnTypes {
            name: "f".into(),
            names: vec![],
            sig: Sig {
                params: vec![0, 1],
                ins: vec![(10, lin(0, &[(1, 0)])), (11, lin(0, &[(1, 1)]))],
                pre: vec![],
                caps: vec![],
                outs: vec![],
                stack: 0,
            },
            reg_var: vec![],
            loops: vec![Loop {
                head: 2,
                last: 6,
                vars: vec![9],
                meas: Some(lin(0, &[(1, 9)])),
            }],
            thetas: vec![
                Theta {
                    from: Some(1),
                    to: 2,
                    theta: vec![(9, lin(0, &[(1, 1)]))],
                },
                Theta {
                    from: Some(6),
                    to: 2,
                    theta: vec![(9, lin(-step, &[(1, 9)]))],
                },
            ],
            entry: Some(0x1000),
        };
        let (l, r) = (f(1).trips(), f(2).trips());
        assert_eq!(l.len(), 1);
        assert_eq!(l[0].head, 0x1008);
        assert_eq!(l[0].start, vec![(11, 1)]);
        assert_eq!(predicted_ratio(&l[0], &r[0], 16), Some((2, 1)));
        assert_eq!(predicted_ratio(&r[0], &l[0], 16), Some((1, 2)));
        assert_eq!(predicted_ratio(&l[0], &l[0], 16), Some((1, 1)));
    }
}
