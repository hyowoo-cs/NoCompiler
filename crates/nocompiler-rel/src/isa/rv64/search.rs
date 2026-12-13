//! RV64 data for the ported certificate search (`crate::search`): the symbolic step of
//! Lean's `ISA/RV64/Rel/Lowered.lean` (each instruction's terms as its lowering gives them) and
//! the loop data of `ISA/RV64/Rel/Certificate/Infer.lean` (backward `branch`/`jal` targets,
//! `jal`/`jalr` with a link fall through, arguments a0–a7, no signed facts).

use crate::equivalence::Side as Func;
use crate::search::{Isa, Res, Side};
use crate::symbolic::arithmetic::norm::nf;
use crate::symbolic::term::{self as tm, LdOp, P, Tm};
use nocompiler_rv::isa::{Instr, decode};
use std::collections::BTreeMap;
use std::rc::Rc;

pub(crate) struct Rv64 {
    code: BTreeMap<u64, Instr>,
}

impl Rv64 {
    pub(crate) fn new(side: &Func) -> Result<Rv64, String> {
        let ranges: Vec<(u64, u64)> = std::iter::once((side.entry, side.size))
            .chain(side.callees.iter().map(|c| (c.0, c.1)))
            .collect();
        let mut code = BTreeMap::new();
        for &(entry, size) in &ranges {
            let start = entry
                .checked_sub(side.base)
                .filter(|n| n % 4 == 0)
                .ok_or("entry is outside the aligned code image")?
                / 4;
            let words = side
                .words
                .get(start as usize..(start + size / 4) as usize)
                .ok_or("function is outside the code image")?;
            for (i, &w) in words.iter().enumerate() {
                let pc = entry + 4 * i as u64;
                // (no instruction: no step there, as Lean's `Code.instr`)
                if let Some(ins) = decode(w) {
                    code.insert(pc, ins);
                }
            }
        }
        Ok(Rv64 { code })
    }
}

fn sext(v: u32, bits: u8) -> u64 {
    let v = v as i64;
    (if v & (1 << (bits - 1)) != 0 {
        v - (1 << bits)
    } else {
        v
    }) as u64
}

fn get(s: &Side, r: u8) -> P {
    if r == 0 {
        tm::lit(0)
    } else {
        s.regs[r as usize].clone()
    }
}

fn set(s: &mut Side, r: u8, t: P) {
    if r != 0 {
        s.set(r as usize, t);
    }
}

fn rop(o: &str, a: &P, b: &P) -> P {
    nf(&tm::rop(
        tm::ROp::parse(o).expect("an RV64 operation"),
        a,
        b,
    ))
}

fn ld_op(o: nocompiler_rv::isa::LdOp) -> LdOp {
    LdOp::parse(o.lean()).expect("an RV64 load")
}

impl Isa for Rv64 {
    fn nslots(&self) -> usize {
        32
    }
    fn sp(&self) -> usize {
        2
    }
    fn in_dom(&self, pc: u64) -> bool {
        self.code.contains_key(&pc)
    }
    fn sym(
        &self,
        pc: u64,
        s: &Side,
        ld: &dyn Fn(LdOp, &P, &P) -> P,
        _exit: &dyn Fn(u64) -> bool,
    ) -> Res {
        let Some(&i) = self.code.get(&pc) else {
            return Res::Dead;
        };
        let mut n = s.clone();
        n.pc = Some(pc.wrapping_add(4));
        let imm = |v: u32, b: u8| tm::lit(sext(v, b));
        match i {
            Instr::Unimp => return Res::Dead,
            Instr::Ecall => return Res::Stuck,
            Instr::Lui(rd, k) => set(&mut n, rd.0, tm::lit(sext(k.value << 12, 32))),
            Instr::Auipc(rd, k) => set(
                &mut n,
                rd.0,
                tm::lit(pc.wrapping_add(sext(k.value << 12, 32))),
            ),
            Instr::Jal(rd, off) => {
                let t = pc.wrapping_add(sext(off.value, off.bits));
                if t & 3 != 0 {
                    return Res::Dead;
                }
                set(&mut n, rd.0, tm::lit(pc.wrapping_add(4)));
                n.pc = Some(t);
            }
            Instr::Jalr(rd, rs1, off) => {
                let t = rop("add", &get(s, rs1.0), &imm(off.value, off.bits));
                let to = match &*t {
                    Tm::Lit(a) => {
                        let a = a & !1;
                        if a & 3 != 0 {
                            return Res::Dead;
                        }
                        Some(a)
                    }
                    _ if Rc::ptr_eq(&t, &crate::search::var(1)) => None,
                    _ => return Res::Stuck,
                };
                set(&mut n, rd.0, tm::lit(pc.wrapping_add(4)));
                n.pc = to;
            }
            Instr::Branch(op, a, b, off) => {
                let t = pc.wrapping_add(sext(off.value, off.bits));
                let c = nf(&tm::br(
                    tm::BrOp::parse(op.lean()).expect("an RV64 branch"),
                    &get(s, a.0),
                    &get(s, b.0),
                ));
                let mut y = s.clone();
                y.pc = Some(t);
                if t & 3 != 0 {
                    return Res::Stuck;
                }
                return Res::Fork(c, y, n);
            }
            Instr::Load(op, rd, rs1, off) => {
                let a = rop("add", &get(s, rs1.0), &imm(off.value, off.bits));
                if rd.0 != 0 {
                    let v = ld(ld_op(op), &s.mem, &a);
                    set(&mut n, rd.0, v);
                }
            }
            Instr::Store(op, rs1, rs2, off) => {
                let a = rop("add", &get(s, rs1.0), &imm(off.value, off.bits));
                n.mem = crate::search::st(op.width(), &s.mem, &a, &get(s, rs2.0));
            }
            Instr::IOp(op, rd, rs1, k) => {
                let o = match op.lean() {
                    "addi" => "add",
                    "slti" => "slt",
                    "sltiu" => "sltu",
                    "xori" => "xor",
                    "ori" => "or",
                    _ => "and",
                };
                set(&mut n, rd.0, rop(o, &get(s, rs1.0), &imm(k.value, k.bits)));
            }
            Instr::Addiw(rd, rs1, k) => set(
                &mut n,
                rd.0,
                nf(&tm::rwop(
                    tm::RWOp::Addw,
                    &get(s, rs1.0),
                    &imm(k.value, k.bits),
                )),
            ),
            Instr::Shift(op, rd, rs1, k) => set(
                &mut n,
                rd.0,
                nf(&tm::sh(
                    tm::ShOp::parse(op.lean()).expect("an RV64 shift"),
                    &get(s, rs1.0),
                    k.value as u64,
                )),
            ),
            Instr::ShiftW(op, rd, rs1, k) => set(
                &mut n,
                rd.0,
                nf(&tm::mk(Tm::Shw(
                    tm::ShWOp::parse(op.lean()).expect("an RV64 shift"),
                    get(s, rs1.0),
                    k.value as u64,
                ))),
            ),
            Instr::ROp(op, rd, a, b) => {
                set(&mut n, rd.0, rop(op.lean(), &get(s, a.0), &get(s, b.0)))
            }
            Instr::RWOp(op, rd, a, b) => set(
                &mut n,
                rd.0,
                nf(&tm::rwop(
                    tm::RWOp::parse(op.lean()).expect("an RV64 operation"),
                    &get(s, a.0),
                    &get(s, b.0),
                )),
            ),
            Instr::UOp(op, rd, a) => set(
                &mut n,
                rd.0,
                nf(&tm::mk(Tm::Uop(
                    tm::UOp::parse(op.lean()).expect("an RV64 operation"),
                    get(s, a.0),
                ))),
            ),
        }
        Res::Next(n)
    }
    fn pcs(&self) -> Vec<u64> {
        self.code.keys().copied().collect()
    }
    fn next_pc(&self, pc: u64) -> u64 {
        pc.wrapping_add(4)
    }
    fn target(&self, pc: u64) -> Option<u64> {
        match self.code.get(&pc)? {
            Instr::Branch(_, _, _, off) | Instr::Jal(_, off) => {
                Some(pc.wrapping_add(sext(off.value, off.bits)))
            }
            _ => None,
        }
    }
    fn falls(&self, pc: u64) -> bool {
        match self.code.get(&pc) {
            Some(Instr::Jal(rd, _)) | Some(Instr::Jalr(rd, _, _)) => rd.0 != 0,
            _ => true,
        }
    }
    fn inv_regs(&self) -> Vec<usize> {
        (1..32).collect()
    }
    fn arg_regs(&self) -> Vec<usize> {
        (10..18).collect()
    }
    fn entry_var(&self, i: u64) -> bool {
        (3..32).contains(&i)
    }
    fn signed_facts(&self) -> bool {
        false
    }
    fn const_needs_w(&self) -> bool {
        false
    }
    fn keep(&self) -> Vec<usize> {
        vec![] // the drivers' `outs` hold what must agree (Lean `checkWith … []`)
    }
}
