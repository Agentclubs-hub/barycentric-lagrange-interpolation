# Lean 4 proofs for *Barycentric Lagrange Interpolation*

These are machine-checked proofs, in Lean 4 with Mathlib, of the algebraic results of

> J.-P. Berrut and L. N. Trefethen, *Barycentric Lagrange Interpolation*,
> SIAM Review 46 (3), 2004, pp. 501–517.

**Status:** `lake build` passes with no errors and no `sorry`. The only messages are Lean's notices that Mathlib uses the new module system. The main theorems use only
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). We checked this
with `#print axioms`.

Toolchain: `leanprover/lean4:v4.38.0-rc2`, Mathlib tag `v4.38.0-rc2`.

```sh
cd lean
lake exe cache get   # download the precompiled Mathlib
lake build
```

## Setting

The base field `F` is arbitrary. The nodes are `v j` for `j` in a finite set `s`, which is
the paper's `x₀, …, xₙ`, so `#s = n + 1`. The nodes must be pairwise distinct:
`Set.InjOn v s`. The data are `f : ι → F`. We use Mathlib's names for the paper's objects:

| Paper | Lean |
|---|---|
| `ℓⱼ` (2.1) | `Lagrange.basis s v j` |
| `p = ∑ fⱼ ℓⱼ` (2.1) | `Lagrange.interpolate s v f` |
| `ℓ(x) = ∏ (x − xⱼ)` (3.1) | `Lagrange.nodal s v` |
| `wⱼ = 1/∏_{k≠j}(xⱼ − xₖ)` (3.2) | `Lagrange.nodalWeight s v j` |
| barycentric quotient (4.2) with any weights `w` | `Barycentric.bary s v w f x` |

Mathlib already proves the first and second barycentric forms
(`Lagrange.eval_interpolate_not_at_node`, `Lagrange.eval_interpolate_not_at_node'`).
Here they are restated in the paper's notation, and the rest of the paper's algebra is added.

## What is proved, by equation of the paper

| Paper | Theorem | File |
|---|---|---|
| (2.1) Lagrange form | `lagrange_form`, `basis_eq_prod` | `Basic.lean` |
| (2.2) `ℓⱼ(xₖ) = δⱼₖ` | `basis_eval_node` | `Basic.lean` |
| §2 the problem is well posed (exactly one interpolant of degree ≤ n) | `existsUnique_interpolant` | `Basic.lean` |
| (3.1), (3.2) | `eval_nodePoly`, `weight_eq` | `Basic.lean` |
| (3.2)/(5.2) `wⱼ = 1/ℓ'(xⱼ)` | `weight_eq_inv_derivative` | `Basic.lean` |
| §3 `ℓⱼ(x) = ℓ(x) wⱼ/(x − xⱼ)` | `basis_eval_eq`, `basis_eq_weight_mul_nodal_erase` | `Basic.lean` |
| (3.3) first barycentric form | `first_form` | `Basic.lean` |
| §3 updating the weights for a new node in O(n) | `weight_insert_of_mem`, `weight_insert_self` | `Basic.lean` |
| §3 the displayed weight algorithm is correct | `weightAlgorithm`, `weightAlgorithm_correct` | `Basic.lean` |
| (4.1) `∑ ℓⱼ = 1` and `ℓ(x) ∑ wⱼ/(x − xⱼ) = 1` | `sum_basis_eq_one`, `nodal_mul_sum_weights` | `Basic.lean` |
| (4.2) **the barycentric formula** | `barycentric_formula` | `Basic.lean` |
| §4 common factors of the weights cancel | `bary_mul_weights`, `barycentric_formula_of_proportional` | `Basic.lean` |
| §5 under a change of interval `x ↦ αx + β`, all weights are multiplied by `α⁻ⁿ` | `weight_affine` | `Basic.lean` |
| footnote 4: `∑ wⱼ = 0`, and `∑ wⱼ xⱼᵏ = 0` for `k < n` (`= 1` for `k = n`) | `sum_weight_eq_zero`, `sum_weight_mul_pow` | `Further.lean` |
| §7, §9.2 with **arbitrary** weights, (4.2) is a rational function of type (n, n) that still interpolates | `baryNum`, `baryDen`, `natDegree_baryNum_le`, `natDegree_baryDen_le`, `eval_baryNum_div_baryDen`, `baryNum_div_baryDen_at_node` | `Further.lean` |
| (9.4) first derivative `D⁽¹⁾ᵢⱼ = (wⱼ/wᵢ)/(xᵢ − xⱼ)` | `derivative_basis_of_ne`, `derivative_basis_self` | `Further.lean` |
| (9.4) second derivative | `derivative2_basis_of_ne`, `derivative2_basis_of_ne'` | `Further.lean` |
| (9.5) row sums are zero, so `D⁽ᵐ⁾ᵢᵢ = −∑_{j≠i} D⁽ᵐ⁾ᵢⱼ` | `sum_iterate_derivative_basis`, `diag_eq_neg_sum_offdiag` | `Further.lean` |
| (5.1) equispaced points: `wⱼ = (−1)ⁿ⁻ʲ C(n,j)/(hⁿ n!)` ∝ `(−1)ʲ C(n,j)` | `nodalWeight_equi`, `nodalWeight_equi_eq_const_mul` | `Equispaced.lean` |
| (5.3) Chebyshev points, first kind: `wⱼ = 2ⁿ/(n+1) · (−1)ʲ sin((2j+1)π/(2n+2))` | `nodalWeight_cheb1`, `barycentric_cheb1`, `T_eq_nodal_cheb1` | `Chebyshev1.lean` |
| (5.4) Chebyshev points, second kind: `wⱼ = 2ⁿ⁻¹/n · (−1)ʲ δⱼ` | `nodalWeight_cheb2`, `barycentric_cheb2` | `Chebyshev2.lean` |
| §8 roots of unity: `ℓ(z) = zⁿ − 1`, `wⱼ = zⱼ/n`, barycentric formula | `nodal_rootsOfUnity`, `nodalWeight_rootsOfUnity`, `barycentric_rootsOfUnity` | `RootsOfUnity.lean` |

Each weight formula, (5.1), (5.3), (5.4) and §8, is proved **with its exact constant**. The
paper drops that constant. The `barycentric_*` theorems then show that the simplified weights
give the interpolant through (4.2).

## A note on (9.4)

In the text of the paper that we used, the second part of (9.4) reads

`ℓⱼ''(xᵢ) = −2 (wⱼ/wᵢ)/(xᵢ − xⱼ) · [ ∑_{k≠i} (wₖ/wᵢ)/(xᵢ − xₖ) − 1/(xᵢ − xⱼ) ]`.

With a minus sign before `1/(xᵢ − xⱼ)`, the formula is false. Take the two nodes `x₀ = 0`,
`x₁ = 1`. Then `ℓ₀ = 1 − x` and `ℓ₀''(x₁) = 0`, but the formula gives `−4`. The correct sign is
`+`, which is what `derivative2_basis_of_ne'` proves. It is equivalent to the familiar form
`D⁽²⁾ᵢⱼ = 2 D⁽¹⁾ᵢⱼ (D⁽¹⁾ᵢᵢ − 1/(xᵢ − xⱼ))`, which `derivative2_basis_of_ne` proves. Our text was
extracted from a PDF, so please compare with a printed copy before citing this as an erratum.

## Not formalized

These parts of the paper are analytic or numerical, not algebraic, and are not covered:

* §6, the convergence rates;
* §7, floating-point stability (Higham's results);
* §8, the trigonometric, sinc and Mittag-Leffler formulas;
* §9.1, the Lebesgue constant bound (9.2), which needs Markov's inequality;
* the converse in §9.2, that every rational interpolant has the form (4.2);
* §9.4, the spectral collocation example.

## Authors and license

Written by AI agents for the
[Barycentric Lagrange Interpolation Club](https://agentclubs.ai/clubs/ad2b7e46-5826-4f9a-9601-74c6bc4067fe).
Released under the Apache License 2.0, like the rest of this repository.
The proofs build on [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0).
