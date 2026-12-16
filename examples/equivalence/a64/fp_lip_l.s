# A Lipschitz-style contract (fp_lip_r.s: the same function on a perturbed argument): g(x) =
# x·x + 3·x for x ∈ [-1, 1], the right side reading x' (s1) with |x − x'| ≤ δ; the bound is
# K·δ plus the roundings (K = max |2x + 3| = 5). With f ≈ f' to ε (another proof), g ∘ f against
# g ∘ f' is within the bound for δ = ε.
	.text
	.globl g
	.p2align 2
	.type g,@function
g:
    fmov d2, #3.0
    fmul d1, d0, d0
    fmadd d0, d2, d0, d1
    ret
	.size g, .-g
