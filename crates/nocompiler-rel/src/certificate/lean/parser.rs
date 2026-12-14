//! Lean terms (as `Cert.toLean` prints them) back to trees.

use crate::certificate::*;

/// A value of the Lean subset `Cert.toLean` prints.
#[derive(Clone, Debug, PartialEq)]
pub enum LVal {
    Rec(Vec<(String, LVal)>),
    List(Vec<LVal>),
    Tuple(Vec<LVal>),
    Tm(String, Vec<LVal>),
    Int(i128),
    Bool(bool),
    Name(String),
}

impl LVal {
    pub(in crate::certificate) fn get(&self, k: &str) -> Option<&LVal> {
        match self {
            LVal::Rec(kv) => kv.iter().find(|(n, _)| n == k).map(|(_, v)| v),
            _ => None,
        }
    }
    pub(crate) fn int(&self) -> Result<i128, String> {
        match self {
            LVal::Int(i) => Ok(*i),
            v => Err(format!("integer expected, got {v:?}")),
        }
    }
    pub(crate) fn list(&self) -> &[LVal] {
        match self {
            LVal::List(xs) | LVal::Tuple(xs) => xs,
            _ => &[],
        }
    }
    pub(crate) fn name(&self) -> Result<&str, String> {
        match self {
            LVal::Name(n) => Ok(n),
            v => Err(format!("name expected, got {v:?}")),
        }
    }
    pub(crate) fn boolean(&self) -> Option<bool> {
        match self {
            LVal::Bool(b) => Some(*b),
            _ => None,
        }
    }
}

pub(in crate::certificate) fn lean_tokens(s: &str) -> Vec<String> {
    let c: Vec<char> = s.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < c.len() {
        let ch = c[i];
        if ch == '0' && i + 1 < c.len() && c[i + 1] == 'x' {
            let mut j = i + 2;
            while j < c.len() && c[j].is_ascii_hexdigit() {
                j += 1;
            }
            if j + 2 < c.len() && c[j] == '#' && c[j + 1] == '6' && c[j + 2] == '4' {
                out.push(c[i..j + 3].iter().collect());
                i = j + 3;
                continue;
            }
        }
        if ch == ':' && i + 1 < c.len() && c[i + 1] == '=' {
            out.push(":=".into());
            i += 2;
            continue;
        }
        if "{}[](),:".contains(ch) {
            out.push(ch.to_string());
            i += 1;
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' || ch == '.' {
            let mut j = i + 1;
            while j < c.len()
                && (c[j].is_ascii_alphanumeric() || c[j] == '_' || c[j] == '.' || c[j] == '\'')
            {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if ch.is_ascii_digit() || (ch == '-' && i + 1 < c.len() && c[i + 1].is_ascii_digit()) {
            let mut j = i + 1;
            while j < c.len() && c[j].is_ascii_digit() {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        i += 1; // anything else (spaces …) is skipped
    }
    out
}

pub(crate) struct LeanParser {
    pub(in crate::certificate) toks: Vec<String>,
    pub(in crate::certificate) i: usize,
}

impl LeanParser {
    pub(crate) fn new(s: &str) -> Self {
        LeanParser {
            toks: lean_tokens(s),
            i: 0,
        }
    }
    pub(in crate::certificate) fn peek(&self) -> Option<&str> {
        self.toks.get(self.i).map(|s| s.as_str())
    }
    pub(in crate::certificate) fn take(&mut self, t: Option<&str>) -> Result<String, String> {
        let tok = self.toks.get(self.i).cloned().ok_or("unexpected end")?;
        if let Some(t) = t {
            if tok != t {
                return Err(format!("expected {t}, got {tok}"));
            }
        }
        self.i += 1;
        Ok(tok)
    }
    pub(crate) fn value(&mut self) -> Result<LVal, String> {
        let t = self.peek().ok_or("unexpected end")?.to_string();
        match t.as_str() {
            "some" => {
                self.take(Some("some"))?;
                Ok(LVal::Tm("some".into(), vec![self.value()?]))
            }
            "{" => {
                self.take(Some("{"))?;
                let mut rec = Vec::new();
                while self.peek() != Some("}") {
                    let k = self.take(None)?;
                    self.take(Some(":="))?;
                    let v = self.value()?;
                    rec.push((k, v));
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some("}"))?;
                Ok(LVal::Rec(rec))
            }
            "[" => {
                self.take(Some("["))?;
                let mut xs = Vec::new();
                while self.peek() != Some("]") {
                    xs.push(self.value()?);
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some("]"))?;
                Ok(LVal::List(xs))
            }
            "(" => {
                self.take(Some("("))?;
                if self.peek().is_some_and(|p| p.starts_with('.')) {
                    let name = self.take(None)?[1..].to_string();
                    let mut args = Vec::new();
                    while self.peek() != Some(")") {
                        args.push(self.value()?);
                    }
                    self.take(Some(")"))?;
                    return Ok(LVal::Tm(name, args));
                }
                let mut xs = Vec::new();
                let mut ascribed = false;
                while self.peek() != Some(")") {
                    xs.push(self.value()?);
                    // a type ascription `(x : T)` (as `to-lean` writes them): the value alone
                    if self.peek() == Some(":") {
                        self.take(Some(":"))?;
                        while !matches!(self.peek(), Some(")") | Some(",") | None) {
                            self.take(None)?;
                        }
                        ascribed = true;
                    }
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some(")"))?;
                if ascribed && xs.len() == 1 {
                    return Ok(xs.pop().unwrap_or(LVal::Tuple(vec![])));
                }
                Ok(LVal::Tuple(xs))
            }
            _ => {
                self.take(None)?;
                if let Some(h) = t.strip_suffix("#64") {
                    return Ok(LVal::Int(
                        i128::from_str_radix(&h[2..], 16).map_err(|e| e.to_string())?,
                    ));
                }
                if t == "true" || t == "false" {
                    return Ok(LVal::Bool(t == "true"));
                }
                if let Ok(i) = t.parse::<i128>() {
                    return Ok(LVal::Int(i));
                }
                Ok(LVal::Name(t.rsplit('.').next().unwrap_or(&t).to_string())) // NoCompiler.ROp.add -> add
            }
        }
    }
}

pub(in crate::certificate) const M64: i128 = 1 << 64;

pub(in crate::certificate) fn wrap64(i: i128) -> u64 {
    i.rem_euclid(M64) as u64
}

/// A parsed Lean term as a tree.
pub(in crate::certificate) fn tm_raw(v: &LVal) -> Result<T, String> {
    let LVal::Tm(name, a) = v else {
        return Err(format!("a term expected, got {v:?}"));
    };
    let arg = |k: usize| a.get(k).ok_or(format!("{name}: missing argument"));
    let sub = |k: usize| -> Result<Box<T>, String> { Ok(b(tm_raw(arg(k)?)?)) };
    let n = |k: usize| -> Result<String, String> { Ok(arg(k)?.name()?.to_string()) };
    Ok(match name.as_str() {
        "var" => T::Var(arg(0)?.int()? as u64),
        "hv" => T::Hv(arg(0)?.boolean().ok_or("hv: side")?, arg(1)?.int()? as u64),
        "lit" => T::Lit(wrap64(arg(0)?.int()?)),
        "blit" => T::Blit(arg(0)?.boolean().ok_or("blit: bool")?),
        "mvar" => T::Mvar(arg(0)?.int()? as u64),
        "rop" => T::Rop(n(0)?, sub(1)?, sub(2)?),
        "rwop" => T::Rwop(n(0)?, sub(1)?, sub(2)?),
        "br" => T::Br(n(0)?, sub(1)?, sub(2)?),
        "uop" => T::Uop(n(0)?, sub(1)?),
        "sh" => T::Sh(n(0)?, sub(1)?, arg(2)?.int()? as u64),
        "shw" => T::Shw(n(0)?, sub(1)?, arg(2)?.int()? as u64),
        "ld" => T::Ld(n(0)?, sub(1)?, sub(2)?),
        "b2w" => T::B2w(sub(0)?),
        "bnot" => T::Bnot(sub(0)?),
        "ite" => T::Ite(sub(0)?, sub(1)?, sub(2)?),
        "st" => T::St(arg(0)?.int()? as u64, sub(1)?, sub(2)?, sub(3)?),
        "uf" => T::Uf(arg(0)?.int()? as u64, sub(1)?, sub(2)?, sub(3)?),
        _ => return Err(format!("unknown term constructor {name}")),
    })
}

/// Cosmetic: drop `0 +` and `1 *` (the checker normalises anyway).
pub(in crate::certificate) fn tidy(t: T) -> T {
    let t = match t {
        T::Rop(o, x, y) => T::Rop(o, b(tidy(*x)), b(tidy(*y))),
        T::Rwop(o, x, y) => T::Rwop(o, b(tidy(*x)), b(tidy(*y))),
        T::Br(o, x, y) => T::Br(o, b(tidy(*x)), b(tidy(*y))),
        T::Uop(o, x) => T::Uop(o, b(tidy(*x))),
        T::Sh(o, x, n) => T::Sh(o, b(tidy(*x)), n),
        T::Shw(o, x, n) => T::Shw(o, b(tidy(*x)), n),
        T::Ld(o, m, a) => T::Ld(o, b(tidy(*m)), b(tidy(*a))),
        T::B2w(c) => T::B2w(b(tidy(*c))),
        T::Bnot(c) => T::Bnot(b(tidy(*c))),
        T::Ite(c, x, y) => T::Ite(b(tidy(*c)), b(tidy(*x)), b(tidy(*y))),
        T::St(w, m, a, v) => T::St(w, b(tidy(*m)), b(tidy(*a)), b(tidy(*v))),
        T::Uf(k, x, y, z) => T::Uf(k, b(tidy(*x)), b(tidy(*y)), b(tidy(*z))),
        t => t,
    };
    match t {
        T::Rop(o, x, y) if o == "add" && *x == T::Lit(0) => *y,
        T::Rop(o, x, y) if o == "add" && *y == T::Lit(0) => *x,
        T::Rop(o, x, y) if o == "mul" && *x == T::Lit(1) => *y,
        T::Rop(o, x, y) if o == "mul" && *y == T::Lit(1) => *x,
        t => t,
    }
}

pub fn tm_of_lean(v: &LVal) -> Result<T, String> {
    Ok(tidy(tm_raw(v)?))
}

/// A certificate's Lean text (`parse_certificate_lean`'s output) as the search port's
/// certificate, for the Rust explanation of a given certificate (`REL_CERT_EXPLAIN`). Fields the
/// port does not model are dropped; Lean's check stays the authority.
pub(crate) fn search_cert_of_lean(text: &str) -> Result<crate::search::check::Cert, String> {
    use crate::search::check::Cert;
    let c = LeanParser::new(text).value()?;
    let tm = |v: &LVal| -> Result<crate::symbolic::term::P, String> {
        crate::search::of_t(&tm_of_lean(v)?).ok_or_else(|| "a term the port does not model".into())
    };
    let int = |v: Option<&LVal>, d: i128| v.and_then(|x| x.int().ok()).unwrap_or(d);
    let terms = |v: Option<&LVal>| -> Result<Vec<_>, String> {
        v.map(|x| x.list().iter().map(tm).collect())
            .unwrap_or(Ok(vec![]))
    };
    let outs = c
        .get("outs")
        .map(|o| {
            o.list()
                .iter()
                .filter_map(|r| r.int().ok())
                .map(|r| r as usize)
                .collect()
        })
        .unwrap_or_default();
    let mut x = Cert::new(outs, int(c.get("zone"), 0) as u64, terms(c.get("pre"))?);
    x.exits = c
        .get("exits")
        .map(|v| {
            v.list()
                .iter()
                .filter_map(|a| a.int().ok())
                .map(|a| a as u64)
                .collect()
        })
        .unwrap_or_default();
    let addrs = |k: &str| -> Vec<u64> {
        c.get(k)
            .map(|v| {
                v.list()
                    .iter()
                    .filter_map(|a| a.int().ok())
                    .map(|a| a as u64)
                    .collect()
            })
            .unwrap_or_default()
    };
    let regs = |v: &LVal| -> Vec<usize> {
        v.list()
            .iter()
            .filter_map(|r| r.int().ok())
            .map(|r| r as usize)
            .collect()
    };
    x.same = addrs("same");
    x.selfs = addrs("self");
    x.self_reads = c.get("selfReads").map(regs).unwrap_or_default();
    for t in c
        .get("frames")
        .map(|v| v.list().to_vec())
        .unwrap_or_default()
    {
        if let LVal::Tuple(v) = &t
            && let [a, k] = &v[..]
        {
            x.frames.push((a.int()? as u64, k.int()? as u64));
        }
    }
    for t in c.get("abi").map(|v| v.list().to_vec()).unwrap_or_default() {
        if let LVal::Tuple(v) = &t
            && let [a, rd, rs] = &v[..]
        {
            x.abi.push((a.int()? as u64, regs(rd), regs(rs)));
        }
    }
    for (k, cut) in c
        .get("cuts")
        .map(|v| v.list().to_vec())
        .unwrap_or_default()
        .iter()
        .enumerate()
    {
        x.cuts.push(search_cut_of_lval(cut, k as i128 + 1)?);
    }
    Ok(x)
}

fn search_tm(v: &LVal) -> Result<crate::symbolic::term::P, String> {
    crate::search::of_t(&tm_of_lean(v)?).ok_or_else(|| "a term the port does not model".into())
}

/// A Lean `Cut` literal as the search port's cut (`mem` defaulting to `mem0`).
pub(crate) fn search_cut_of_lval(
    cut: &LVal,
    mem0: i128,
) -> Result<crate::search::check::Cut, String> {
    use crate::search::check::Cut;
    let int = |v: Option<&LVal>, d: i128| v.and_then(|x| x.int().ok()).unwrap_or(d);
    let terms = |v: Option<&LVal>| -> Result<Vec<_>, String> {
        v.map(|x| x.list().iter().map(search_tm).collect())
            .unwrap_or(Ok(vec![]))
    };
    let mut y = Cut::new(
        int(cut.get("pcL"), 0) as u64,
        int(cut.get("pcR"), 0) as u64,
        int(cut.get("kL"), 1) as usize,
        int(cut.get("kR"), 1) as usize,
        int(cut.get("mem"), mem0) as u64,
    );
    y.vars = cut
        .get("vars")
        .map(|v| {
            v.list()
                .iter()
                .filter_map(|i| i.int().ok())
                .map(|i| i as u64)
                .collect()
        })
        .unwrap_or_default();
    let regs = |key: &str| -> Result<Vec<(usize, crate::symbolic::term::P)>, String> {
        cut.get(key)
            .map(|v| {
                v.list()
                    .iter()
                    .map(|q| Ok((q.list()[0].int()? as usize, search_tm(&q.list()[1])?)))
                    .collect()
            })
            .unwrap_or(Ok(vec![]))
    };
    y.regs_l = regs("regsL")?;
    y.regs_r = regs("regsR")?;
    // AArch64 vector-register halves (Lean slot `vS j h`): the port keeps a vector register as
    // its 16 bytes, so a half binds its 8 byte slots to the term's bytes
    for (side, key) in [(0, "xregsL"), (1, "xregsR")] {
        for (slot, t) in regs(key)? {
            let (j, h) = ((slot - 65) / 17, (slot - 65) % 17);
            if j >= 32 || h >= 2 {
                return Err(format!("{key}: {slot} is not a vector-register half"));
            }
            let bytes: [usize; 8] =
                std::array::from_fn(|k| crate::isa::aarch64::search::vec_byte_slot(j, 8 * h + k));
            for (k, &b) in bytes.iter().enumerate() {
                use crate::symbolic::term::{ROp, ShOp, lit, rop, sh};
                let byte = if k == 0 {
                    t.clone()
                } else {
                    sh(ShOp::Srli, &t, 8 * k as u64)
                };
                let out = if side == 0 {
                    &mut y.regs_l
                } else {
                    &mut y.regs_r
                };
                out.push((b, rop(ROp::And, &byte, &lit(0xff))));
            }
            y.halves[side].push((bytes, t));
        }
    }
    y.facts = terms(cut.get("facts"))?;
    let slots = |key: &str| -> Result<Vec<_>, String> {
        cut.get(key)
            .map(|v| {
                v.list()
                    .iter()
                    .map(|q| {
                        let q = q.list();
                        Ok((search_tm(&q[0])?, q[1].int()? as u64, search_tm(&q[2])?))
                    })
                    .collect()
            })
            .unwrap_or(Ok(vec![]))
    };
    y.slots_l = slots("slotsL")?;
    y.slots_r = slots("slotsR")?;
    y.base_r = cut.get("baseR").and_then(|v| v.boolean()).unwrap_or(false);
    Ok(y)
}

/// A reorder `AExp` literal.
fn aexp_of_lval(v: &LVal) -> Result<crate::search::reorder::AExp, String> {
    use crate::search::reorder::AExp;
    let LVal::Tm(n, a) = v else {
        return Err(format!("an AExp expected, got {v:?}"));
    };
    let arg = |k: usize| a.get(k).ok_or(format!("{n}: missing argument"));
    let sub = |k: usize| -> Result<Box<AExp>, String> { Ok(Box::new(aexp_of_lval(arg(k)?)?)) };
    Ok(match n.as_str() {
        "lit" => AExp::Lit(wrap64(arg(0)?.int()?)),
        "reg" => AExp::Reg(arg(0)?.int()? as usize),
        "slot" => AExp::Slot(arg(0)?.int()? as usize, wrap64(arg(1)?.int()?)),
        "cvar" => AExp::Cvar(arg(0)?.int()? as u64),
        "add" => AExp::Add(sub(0)?, sub(1)?),
        "mul" => AExp::Mul(sub(0)?, sub(1)?),
        "rw" => AExp::Rw(
            crate::symbolic::term::RWOp::parse(arg(0)?.name()?).ok_or("rw: operation")?,
            sub(1)?,
            sub(2)?,
        ),
        _ => return Err(format!("unknown AExp constructor {n}")),
    })
}

fn spec_of_lval(v: &LVal) -> Result<crate::search::reorder::Spec, String> {
    for k in ["jumps", "maps", "bufs", "ccs", "exitBufs", "decls"] {
        if v.get(k).is_some_and(|x| !x.list().is_empty()) {
            return Err(format!("reorder (search port): `{k}` is not modelled"));
        }
    }
    let int = |k: &str, d: i128| v.get(k).and_then(|x| x.int().ok()).unwrap_or(d);
    let need = |k: &str| v.get(k).ok_or(format!("reorder spec: no {k}"));
    let exitc = match v.get("exitC") {
        Some(LVal::Tm(n, a)) if n == "some" => Some(search_cut_of_lval(&a[0], 1)?),
        _ => None,
    };
    let wzone = match v.get("wzone") {
        Some(LVal::Tm(n, a)) if n == "some" => {
            let t = a[0].list();
            Some((t[0].int()? as u64, t[1].int()? as u64))
        }
        _ => None,
    };
    Ok(crate::search::reorder::Spec {
        c: search_cut_of_lval(need("C")?, 1)?,
        exit: int("exit", 0) as u64,
        rank: aexp_of_lval(need("rank")?)?,
        n: aexp_of_lval(need("N")?)?,
        cells: need("cells")?
            .list()
            .iter()
            .map(aexp_of_lval)
            .collect::<Result<_, _>>()?,
        zone: int("zone", 0) as u64,
        zone_hi: int("zoneHi", 0) as u64,
        wzone,
        fuel: int("fuel", 64) as usize,
        exitc,
    })
}

/// A `reorder … block`'s Lean `Block` literal (`parse_certificate`'s `reorders`) as the search
/// port's block.
pub(crate) fn search_block_of_lean(text: &str) -> Result<crate::search::reorder::Block, String> {
    let v = LeanParser::new(text).value()?;
    for k in ["preL", "preR"] {
        if v.get(k).is_some() {
            return Err(format!(
                "reorder block (search port): `{k}` is not modelled"
            ));
        }
    }
    let r = v.get("R").ok_or("block: no R")?;
    if r.get("links").is_some_and(|x| !x.list().is_empty()) {
        return Err("reorder block (search port): links are not modelled".into());
    }
    let pairs = |k: &str| -> Result<Vec<_>, String> {
        v.get(k)
            .map(|x| {
                x.list()
                    .iter()
                    .map(|q| Ok((search_tm(&q.list()[0])?, search_tm(&q.list()[1])?)))
                    .collect()
            })
            .unwrap_or(Ok(vec![]))
    };
    let int = |k: &str, d: i128| v.get(k).and_then(|x| x.int().ok()).unwrap_or(d) as u64;
    Ok(crate::search::reorder::Block {
        l: spec_of_lval(r.get("left").ok_or("block: no left")?)?,
        r: spec_of_lval(r.get("right").ok_or("block: no right")?)?,
        out: search_tm(r.get("out").ok_or("block: no out")?)?,
        len: search_tm(r.get("len").ok_or("block: no len")?)?,
        bind: v
            .get("bind")
            .map(|x| {
                x.list()
                    .iter()
                    .map(|q| Ok((q.list()[0].int()? as u64, search_tm(&q.list()[1])?)))
                    .collect::<Result<Vec<_>, String>>()
            })
            .unwrap_or(Ok(vec![]))?,
        keep_l: pairs("keepL")?,
        keep_r: pairs("keepR")?,
        off: int("off", 65536),
        off_xl: int("offXL", 131072),
        off_xr: int("offXR", 196608),
        m_x: int("mX", 7),
    })
}
