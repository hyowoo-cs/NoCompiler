"""Emit the two lifted byte functions and their proofs for Function.lean."""
import z3 as z


def definition(name, expr, args):
    """Share the symbolic DAG using Lean lets. Reject unsupported operations."""
    expr = z.simplify(expr)
    lines = []
    cache = {}

    def visit(e):
        key = e.get_id()
        if key in cache:
            return cache[key]
        if z.is_bv_value(e):
            return f"{e.as_long()}#{e.size()}"
        if z.is_true(e) or z.is_false(e):
            return str(e).lower()
        op = e.decl().name()
        if not e.num_args():
            if op.startswith("P"):
                return f"(q {int(op[1:])})"
            if op.startswith("product_"):
                return "p"
            if op not in ("a", "b", "input1", "input2", "rounded"):
                raise ValueError(op)
            return op
        xs = [visit(c) for c in e.children()]
        symbols = {"bvadd": "+", "bvmul": "*", "bvor": "|||", "bvand": "&&&",
                   "bvshl": "<<<", "concat": "++", "=": "==", "and": "&&", "or": "||"}
        if op in symbols:
            term = f" {symbols[op]} ".join(xs)
        elif op in ("bvashr", "bvsle", "bvule"):
            fn = {"bvashr": "sshiftRight'", "bvsle": "sle", "bvule": "ule"}[op]
            term = f"BitVec.{fn} {xs[0]} {xs[1]}"
        elif op == "if":
            term = f"if {xs[0]} then {xs[1]} else {xs[2]}"
        elif op == "extract":
            hi, lo = e.decl().params()
            term = f"BitVec.extractLsb' {lo} {hi-lo+1} {xs[0]}"
        elif op in ("bvnot", "not"):
            term = ("~~~" if op == "bvnot" else "!") + xs[0]
        else:
            raise ValueError(op)
        var = f"t{len(lines)}"
        lines.append(f"  let {var} := {term}")
        cache[key] = var
        return var

    result = visit(expr)
    return "\n".join([f"def {name} (q : Params) {args} : BitVec {expr.size()} :=", *lines, "  "+result])


def emit(path, stages, clamp):
    out = ["import Function", "namespace Tflm.Add", "set_option maxRecDepth 8192",
           "set_option maxHeartbeats 4000000", "set_option linter.unusedVariables false"]
    for name, (x, y, l, r) in stages.items():
        args, values = ("(input1 input2 : W)", "input1 input2") if name == "output" else ("(a b : B)", "a b")
        for suffix, expr in zip("XYLR", [x, y, l, r]):
            out.append(definition(name+suffix, expr, args + (" (p : X)" if suffix in "LR" else "")))
        out.append(f"""
theorem {name}Eq (q : Params) (valid : Valid q) {args} (p : X)
    (h : Domain ({name}X q {values}) ({name}Y q {values}) p) :
    {name}L q {values} p = {name}R q {values} p := by
  unfold Valid at valid
  unfold Domain {name}X {name}Y at h
  unfold {name}L {name}R
  split at h <;> bv_decide
""")
    for side, expr in zip("LR", clamp):
        out.append(definition("clamp"+side, expr, "(rounded : W)"))
        out.append(f"""
def element{side} (q : Params) (a b : B) : B :=
  let p1 := product (input1X q a b) (input1Y q a b)
  let p2 := product (input2X q a b) (input2Y q a b)
  let x := input1{side} q a b p1
  let y := input2{side} q a b p2
  let p := product (outputX q x y) (outputY q x y)
  clamp{side} q (output{side} q x y p)
""")
    out.append("""
theorem baseline_add (base src1 src2 dst : X) (n : W) (mem : Memory)
    (sep : Separate base dst n.toInt.toNat)
    (valid : n.toInt.toNat > 0 → Valid (parameters base mem)) :
    run elementL (parameters base) src1 src2 dst n.toInt.toNat mem =
    run elementR (fun _ => parameters base mem) src1 src2 dst n.toInt.toNat mem := by
  refine allLengths _ _ ?_ _ _ _ _ _ _ sep valid
  intro q ok a b
  unfold elementL elementR
  simp only [input1Eq q ok a b _ (domain _ _), input2Eq q ok a b _ (domain _ _)]
  rw [outputEq q ok _ _ _ (domain _ _)]
  rfl

#print axioms baseline_add
end Tflm.Add
""")
    path.write_text("\n\n".join(out))
