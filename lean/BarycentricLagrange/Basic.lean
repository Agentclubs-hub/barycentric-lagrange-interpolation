import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Barycentric Lagrange interpolation: the general theory

Formal statements and proofs of the algebraic results of

  J.-P. Berrut and L. N. Trefethen, *Barycentric Lagrange Interpolation*,
  SIAM Review 46 (3), 2004, pp. 501–517.

We work over an arbitrary field `F`. The nodes are `v j` for `j` in a finite index set `s`
(the paper's `x₀, …, xₙ`, so `#s = n + 1`), assumed pairwise distinct (`Set.InjOn v s`).
The data are `f : ι → F`. We use Mathlib's `Lagrange` library:

* `Lagrange.basis s v j`        — the Lagrange polynomial `ℓⱼ` of (2.1);
* `Lagrange.interpolate s v f`  — the interpolant `p = ∑ fⱼ ℓⱼ` of (2.1);
* `Lagrange.nodal s v`          — the node polynomial `ℓ(x) = ∏ (x - xⱼ)` of (3.1);
* `Lagrange.nodalWeight s v j`  — the barycentric weight `wⱼ = 1 / ∏_{k ≠ j} (xⱼ - xₖ)` of (3.2).

Mathlib already proves the first and second barycentric forms
(`Lagrange.eval_interpolate_not_at_node`, `Lagrange.eval_interpolate_not_at_node'`).
We restate them in the paper's notation and add the paper's other results.
-/

open Polynomial Finset Lagrange

set_option linter.unusedSectionVars false

namespace Barycentric

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → F}

/-! ## Section 2: the Lagrange form -/

/-- (2.1) The Lagrange form `p(x) = ∑ⱼ fⱼ ℓⱼ(x)`. -/
theorem lagrange_form (f : ι → F) :
    interpolate s v f = ∑ j ∈ s, C (f j) * Lagrange.basis s v j :=
  interpolate_apply s v f

/-- (2.1) `ℓⱼ(x) = ∏_{k ≠ j} (x - xₖ) / ∏_{k ≠ j} (xⱼ - xₖ)`. -/
theorem basis_eq_prod (j : ι) :
    Lagrange.basis s v j = ∏ k ∈ s.erase j, C (v j - v k)⁻¹ * (X - C (v k)) := by
  simp only [Lagrange.basis, basisDivisor]

/-- (2.2) `ℓⱼ(xₖ) = δⱼₖ`. -/
theorem basis_eval_node (hvs : Set.InjOn v s) {j k : ι} (hj : j ∈ s) (hk : k ∈ s) :
    (Lagrange.basis s v j).eval (v k) = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h; exact eval_basis_self hvs hj
  · exact eval_basis_of_ne h hk

/-- Section 2: the interpolation problem is well posed. There is exactly one polynomial of
degree `≤ n` (i.e. `< #s`) with `p(xⱼ) = fⱼ` for all `j`, namely the Lagrange interpolant. -/
theorem existsUnique_interpolant (hvs : Set.InjOn v s) (f : ι → F) :
    ∃! p : F[X], p.degree < #s ∧ ∀ j ∈ s, p.eval (v j) = f j := by
  refine ⟨interpolate s v f, ⟨degree_interpolate_lt (r := f) hvs, fun j hj => eval_interpolate_at_node f hvs hj⟩,
    fun p ⟨hdeg, hev⟩ => eq_interpolate_of_eval_eq f hvs hdeg hev⟩

/-! ## Section 3: the first form of the barycentric formula -/

/-- (3.1) `ℓ(x) = (x - x₀)(x - x₁)⋯(x - xₙ)`. -/
theorem eval_nodePoly (x : F) : (nodal s v).eval x = ∏ j ∈ s, (x - v j) := eval_nodal

/-- (3.2) `wⱼ = 1 / ∏_{k ≠ j} (xⱼ - xₖ)`. -/
theorem weight_eq (j : ι) : nodalWeight s v j = (∏ k ∈ s.erase j, (v j - v k))⁻¹ := by
  rw [nodalWeight, prod_inv_distrib]

/-- (3.2) / (5.2) `wⱼ = 1 / ℓ'(xⱼ)`. -/
theorem weight_eq_inv_derivative {j : ι} (hj : j ∈ s) :
    nodalWeight s v j = ((derivative (nodal s v)).eval (v j))⁻¹ :=
  nodalWeight_eq_eval_derivative_nodal hj

/-- Section 3: `ℓⱼ(x) = ℓ(x) wⱼ / (x - xⱼ)` for `x` not equal to `xⱼ`. -/
theorem basis_eval_eq {j : ι} (hj : j ∈ s) {x : F} (hx : x ≠ v j) :
    (Lagrange.basis s v j).eval x = (nodal s v).eval x * (nodalWeight s v j / (x - v j)) := by
  rw [eval_basis_not_at_node hj hx, div_eq_mul_inv]

/-- Section 3, polynomial form: `ℓⱼ = wⱼ · ∏_{k ≠ j} (X - xₖ)`. -/
theorem basis_eq_weight_mul_nodal_erase {j : ι} (hj : j ∈ s) :
    Lagrange.basis s v j = C (nodalWeight s v j) * nodal (s.erase j) v := by
  rw [basis_eq_prod_sub_inv_mul_nodal_div hj, nodal_erase_eq_nodal_div hj]

/-- (3.3) The first form of the barycentric formula (the "modified Lagrange formula"):
`p(x) = ℓ(x) ∑ⱼ wⱼ fⱼ / (x - xⱼ)`, for `x` not a node. -/
theorem first_form (f : ι → F) {x : F} (hx : ∀ j ∈ s, x ≠ v j) :
    (interpolate s v f).eval x = (nodal s v).eval x * ∑ j ∈ s, nodalWeight s v j / (x - v j) * f j := by
  rw [eval_interpolate_not_at_node f hx]
  simp_rw [div_eq_mul_inv]

/-! ### Updating the weights in `O(n)` operations (Section 3) -/

/-- Section 3: adding a new node `x_{n+1}` divides each old weight `wⱼ` by `xⱼ - x_{n+1}`. -/
theorem weight_insert_of_mem {i j : ι} (hi : i ∉ s) (hj : j ∈ s) :
    nodalWeight (insert i s) v j = nodalWeight s v j / (v j - v i) := by
  have hij : j ≠ i := fun h => hi (h ▸ hj)
  rw [nodalWeight, nodalWeight, erase_insert_of_ne hij.symm, prod_insert (fun h => hi (mem_of_mem_erase h)),
    div_eq_mul_inv, mul_comm]

/-- Section 3: the new weight is `w_{n+1} = 1 / ∏_{k ≤ n} (x_{n+1} - xₖ)`, computed by (3.2). -/
theorem weight_insert_self {i : ι} (hi : i ∉ s) :
    nodalWeight (insert i s) v i = (∏ k ∈ s, (v i - v k))⁻¹ := by
  rw [weight_eq, erase_insert hi]

/-- The weight algorithm displayed in Section 3 of the paper, for nodes `x : ℕ → F`:
`w₀⁽⁰⁾ = 1`; for `j ≥ 1`, `wₖ⁽ʲ⁾ = (xₖ - xⱼ) wₖ⁽ʲ⁻¹⁾` for `k < j` and `wⱼ⁽ʲ⁾ = ∏_{k<j} (xⱼ - xₖ)`.
(The final inversion `wⱼ = 1 / wⱼ⁽ⁿ⁾` is done afterwards, see `weightAlgorithm_correct`.) -/
def weightAlgorithm (x : ℕ → F) : ℕ → ℕ → F
  | 0, _ => 1
  | j + 1, k => if k < j + 1 then (x k - x (j + 1)) * weightAlgorithm x j k
      else ∏ i ∈ range (j + 1), (x (j + 1) - x i)

theorem weightAlgorithm_eq_prod (x : ℕ → F) :
    ∀ n k, k ≤ n → weightAlgorithm x n k = ∏ i ∈ (range (n + 1)).erase k, (x k - x i)
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp [weightAlgorithm]
  | n + 1, k, hk => by
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [weightAlgorithm, ite_eq_left_of_eq_true _ _ (eq_true h), weightAlgorithm_eq_prod x n k (Nat.lt_succ_iff.mp h),
        range_add_one (n := n + 1), erase_insert_of_ne (Nat.ne_of_lt h).symm, prod_insert]
      simp
    · obtain rfl : k = n + 1 := le_antisymm hk h
      rw [weightAlgorithm, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _)), range_add_one (n := n + 1),
        erase_insert (by simp)]

/-- The algorithm of Section 3 computes the barycentric weights (3.2). -/
theorem weightAlgorithm_correct (x : ℕ → F) {n k : ℕ} (hk : k ≤ n) :
    (weightAlgorithm x n k)⁻¹ = nodalWeight (range (n + 1)) x k := by
  rw [weightAlgorithm_eq_prod x n k hk, weight_eq]

/-! ## Section 4: the (second, true) barycentric formula -/

/-- The barycentric formula with arbitrary weights `w`:
`(∑ⱼ wⱼ fⱼ / (x - xⱼ)) / (∑ⱼ wⱼ / (x - xⱼ))`. -/
noncomputable def bary (s : Finset ι) (v : ι → F) (w f : ι → F) (x : F) : F :=
  (∑ j ∈ s, w j / (x - v j) * f j) / ∑ j ∈ s, w j / (x - v j)

/-- (4.1) `1 = ∑ⱼ ℓⱼ(x)` (polynomial identity, `s` nonempty). -/
theorem sum_basis_eq_one (hvs : Set.InjOn v s) (hs : s.Nonempty) :
    ∑ j ∈ s, Lagrange.basis s v j = 1 := sum_basis hvs hs

/-- (4.1) `1 = ℓ(x) ∑ⱼ wⱼ / (x - xⱼ)` for `x` not a node. -/
theorem nodal_mul_sum_weights (hvs : Set.InjOn v s) (hs : s.Nonempty) {x : F}
    (hx : ∀ j ∈ s, x ≠ v j) :
    (nodal s v).eval x * ∑ j ∈ s, nodalWeight s v j / (x - v j) = 1 := by
  have := first_form (s := s) (v := v) 1 hx
  simp only [Pi.one_apply, mul_one, interpolate_one hvs hs, eval_one] at this
  exact this.symm

/-- (4.2) **The barycentric formula.** For `x` not a node,
`p(x) = (∑ⱼ wⱼ fⱼ / (x - xⱼ)) / (∑ⱼ wⱼ / (x - xⱼ))`. -/
theorem barycentric_formula (hvs : Set.InjOn v s) (f : ι → F) {x : F} (hx : ∀ j ∈ s, x ≠ v j) :
    (interpolate s v f).eval x = bary s v (nodalWeight s v) f x := by
  rw [eval_interpolate_not_at_node' f hvs hx, bary]
  simp_rw [div_eq_mul_inv]

/-- Section 4: a common factor of all weights cancels in the barycentric formula. -/
theorem bary_mul_weights (w f : ι → F) {c : F} (hc : c ≠ 0) (x : F) :
    bary s v (fun j => c * w j) f x = bary s v w f x := by
  unfold bary
  simp_rw [mul_div_assoc, mul_assoc, ← mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Sections 4–5: the barycentric formula holds with any weights proportional to `wⱼ`
(this is how the simplified weights (5.1), (5.3), (5.4) are used). -/
theorem barycentric_formula_of_proportional (hvs : Set.InjOn v s) (f w : ι → F) {c : F}
    (hc : c ≠ 0) (hw : ∀ j ∈ s, nodalWeight s v j = c * w j) {x : F} (hx : ∀ j ∈ s, x ≠ v j) :
    (interpolate s v f).eval x = bary s v w f x := by
  rw [barycentric_formula hvs f hx, ← bary_mul_weights w f hc x]
  unfold bary
  congr 1 <;> refine sum_congr rfl fun j hj => ?_ <;> rw [hw j hj]

/-- Section 5: under an affine change of variables `x ↦ αx + β` (e.g. `[-1,1] → [a,b]`)
every weight is multiplied by the same constant `α^{-n}`. -/
theorem weight_affine (α β : F) {j : ι} (hj : j ∈ s) :
    nodalWeight s (fun k => α * v k + β) j = (α ^ (#s - 1))⁻¹ * nodalWeight s v j := by
  rw [weight_eq, weight_eq, ← mul_inv]
  congr 1
  have : ∀ k, α * v j + β - (α * v k + β) = α * (v j - v k) := fun k => by ring
  simp_rw [this, prod_mul_distrib, prod_const, card_erase_of_mem hj]

end Barycentric
