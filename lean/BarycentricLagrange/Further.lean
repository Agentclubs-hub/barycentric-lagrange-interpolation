import BarycentricLagrange.Basic

/-!
# Barycentric Lagrange interpolation: further results

From Berrut & Trefethen, *Barycentric Lagrange Interpolation*, SIAM Review 46 (3), 2004:

* footnote 4 of Section 3: `∑ⱼ wⱼ = 0`, and more generally `∑ⱼ wⱼ xⱼᵏ = 0` for `k < n`;
* Sections 7 and 9.2: the barycentric formula with *arbitrary* weights is a rational function
  of type `(n, n)` that still interpolates the data;
* Section 9.3: the entries of the differentiation matrices, eqs. (9.4) and (9.5).
-/

open Polynomial Finset Lagrange

set_option linter.unusedSectionVars false

namespace Barycentric

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → F}

/-! ## Moments of the barycentric weights (Section 3, footnote 4) -/

/-- `∑ⱼ wⱼ xⱼᵏ = 0` for `0 ≤ k < n` (here `n + 1 = #s`), and `= 1` for `k = n`. -/
theorem sum_weight_mul_pow (hvs : Set.InjOn v s) (k : ℕ) (hk : k < #s) :
    ∑ j ∈ s, nodalWeight s v j * v j ^ k = if k = #s - 1 then 1 else 0 := by
  have h := coeff_eq_sum hvs (P := (X : F[X]) ^ k) (by
    rw [degree_X_pow]; exact_mod_cast hk)
  rw [coeff_X_pow] at h
  rw [show (if k = #s - 1 then (1 : F) else 0) = if #s - 1 = k then 1 else 0 by
    simp only [eq_comm]]
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_pow, eval_X, weight_eq, div_eq_mul_inv, mul_comm]

/-- Footnote 4 of Section 3: for at least two nodes, `∑ⱼ wⱼ = 0`. -/
theorem sum_weight_eq_zero (hvs : Set.InjOn v s) (hs : 2 ≤ #s) :
    ∑ j ∈ s, nodalWeight s v j = 0 := by
  have := sum_weight_mul_pow hvs 0 (by omega)
  simpa [show (0 : ℕ) ≠ #s - 1 by omega] using this

/-! ## Rational interpolation with arbitrary weights (Sections 7 and 9.2) -/

/-- Numerator `ℓ(x) ∑ⱼ wⱼ fⱼ / (x - xⱼ)` of the barycentric formula, as a polynomial. -/
noncomputable def baryNum (s : Finset ι) (v : ι → F) (w f : ι → F) : F[X] :=
  ∑ j ∈ s, C (w j * f j) * nodal (s.erase j) v

/-- Denominator `ℓ(x) ∑ⱼ wⱼ / (x - xⱼ)` of the barycentric formula, as a polynomial. -/
noncomputable def baryDen (s : Finset ι) (v : ι → F) (w : ι → F) : F[X] :=
  ∑ j ∈ s, C (w j) * nodal (s.erase j) v

theorem natDegree_baryNum_le (w f : ι → F) : (baryNum s v w f).natDegree ≤ #s - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_nodal, card_erase_of_mem hj]

theorem natDegree_baryDen_le (w : ι → F) : (baryDen s v w).natDegree ≤ #s - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_nodal, card_erase_of_mem hj]

/-- Off the nodes, `baryNum / baryDen` is the barycentric formula with weights `w`. -/
theorem eval_baryNum_div_baryDen (w f : ι → F) {x : F} (hx : ∀ j ∈ s, x ≠ v j) :
    (baryNum s v w f).eval x / (baryDen s v w).eval x = bary s v w f x := by
  have hℓ : (nodal s v).eval x ≠ 0 := by
    rw [eval_nodal, prod_ne_zero_iff]; exact fun j hj => sub_ne_zero.mpr (hx j hj)
  have key : ∀ j ∈ s, (nodal (s.erase j) v).eval x = (nodal s v).eval x / (x - v j) := by
    intro j hj
    rw [eval_nodal, eval_nodal, ← mul_prod_erase s (fun k => x - v k) hj,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hx j hj))]
  simp only [baryNum, baryDen, eval_finsetSum, eval_mul, eval_C, bary]
  have e1 : ∑ j ∈ s, w j * f j * (nodal (s.erase j) v).eval x =
      (nodal s v).eval x * ∑ j ∈ s, w j / (x - v j) * f j := by
    rw [mul_sum]; exact sum_congr rfl fun j hj => by rw [key j hj]; ring
  have e2 : ∑ j ∈ s, w j * (nodal (s.erase j) v).eval x =
      (nodal s v).eval x * ∑ j ∈ s, w j / (x - v j) := by
    rw [mul_sum]; exact sum_congr rfl fun j hj => by rw [key j hj]; ring
  rw [e1, e2, mul_div_mul_left _ _ hℓ]

/-- Sections 7 and 9.2: with *arbitrary* weights (only `wₖ ≠ 0` is needed), the rational
function `baryNum / baryDen` (numerator and denominator of degree `≤ n`) interpolates the
data: its value at `xₖ` is `fₖ`. -/
theorem baryNum_div_baryDen_at_node (hvs : Set.InjOn v s) (w f : ι → F) {k : ι} (hk : k ∈ s)
    (hw : w k ≠ 0) :
    (baryNum s v w f).eval (v k) / (baryDen s v w).eval (v k) = f k := by
  have hz : ∀ j ∈ s, j ≠ k → (nodal (s.erase j) v).eval (v k) = 0 := fun j hj hjk =>
    eval_nodal_at_node (mem_erase.mpr ⟨fun h => hjk h.symm, hk⟩)
  have hp : (nodal (s.erase k) v).eval (v k) ≠ 0 := by
    rw [eval_nodal, prod_ne_zero_iff]
    intro j hj
    obtain ⟨hjk, hj⟩ := mem_erase.mp hj
    exact sub_ne_zero.mpr fun h => hjk (hvs hj hk h.symm)
  simp only [baryNum, baryDen, eval_finsetSum, eval_mul, eval_C]
  rw [sum_eq_single k (fun j hj hjk => by rw [hz j hj hjk, mul_zero]) (fun h => absurd hk h),
    sum_eq_single k (fun j hj hjk => by rw [hz j hj hjk, mul_zero]) (fun h => absurd hk h)]
  field_simp

/-- With the true weights (3.2), `baryDen` is the constant `1` and `baryNum` is `p`. -/
theorem baryNum_nodalWeight (f : ι → F) :
    baryNum s v (nodalWeight s v) f = interpolate s v f := by
  rw [baryNum, interpolate_apply]
  refine sum_congr rfl fun j hj => ?_
  rw [basis_eq_weight_mul_nodal_erase hj, C_mul]; ring

theorem baryDen_nodalWeight (hvs : Set.InjOn v s) (hs : s.Nonempty) :
    baryDen s v (nodalWeight s v) = 1 := by
  rw [← sum_basis hvs hs, baryDen]
  exact sum_congr rfl fun j hj => (basis_eq_weight_mul_nodal_erase hj).symm

/-! ## Differentiation matrices (Section 9.3) -/

/-- Logarithmic derivative of a node polynomial away from its nodes. -/
theorem eval_derivative_nodal_of_ne (u : Finset ι) {a : F} (ha : ∀ k ∈ u, a ≠ v k) :
    (derivative (nodal u v)).eval a = (nodal u v).eval a * ∑ m ∈ u, (a - v m)⁻¹ := by
  rw [derivative_nodal, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [eval_nodal, eval_nodal, ← mul_prod_erase u (fun k => a - v k) hm, mul_comm (a - v m),
    mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (ha m hm)), mul_one]

theorem eval_iterate_derivative_two_X_sub_C_mul (a : F) (q : F[X]) :
    (derivative^[2] ((X - C a) * q)).eval a = 2 * (derivative q).eval a := by
  simp [Function.iterate_succ, derivative_mul]
  ring

/-- The diagonal entry `D⁽¹⁾ᵢᵢ = ℓᵢ'(xᵢ) = ∑_{k ≠ i} 1 / (xᵢ - xₖ)`. -/
theorem derivative_basis_self (hvs : Set.InjOn v s) {i : ι} (hi : i ∈ s) :
    (derivative (Lagrange.basis s v i)).eval (v i) = ∑ k ∈ s.erase i, (v i - v k)⁻¹ := by
  have hne : ∀ k ∈ s.erase i, v i ≠ v k := fun k hk h =>
    (mem_erase.mp hk).1 (hvs (mem_erase.mp hk).2 hi h.symm)
  rw [basis_eq_weight_mul_nodal_erase hi, derivative_C_mul, eval_mul, eval_C,
    eval_derivative_nodal_of_ne _ hne, ← mul_assoc, weight_eq, eval_nodal,
    inv_mul_cancel₀ (prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hne k hk)), one_mul]

/-- (9.4), first part: for `i ≠ j`, `D⁽¹⁾ᵢⱼ = ℓⱼ'(xᵢ) = (wⱼ / wᵢ) / (xᵢ - xⱼ)`. -/
theorem derivative_basis_of_ne (hvs : Set.InjOn v s) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) :
    (derivative (Lagrange.basis s v j)).eval (v i) =
      (nodalWeight s v j / nodalWeight s v i) / (v i - v j) := by
  have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hij, hi⟩
  have hvij : v i - v j ≠ 0 := sub_ne_zero.mpr fun h => hij (hvs hi hj h)
  have hP : (∏ k ∈ (s.erase i).erase j, (v i - v k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr fun h =>
      (mem_erase.mp (mem_erase.mp hk).2).1 (hvs (mem_erase.mp (mem_erase.mp hk).2).2 hi h.symm)
  rw [basis_eq_weight_mul_nodal_erase hj, derivative_C_mul, eval_mul, eval_C,
    eval_nodal_derivative_eval_node_eq hi', eval_nodal, erase_right_comm,
    weight_eq (j := i), ← mul_prod_erase (s.erase i) (fun k => v i - v k) (mem_erase.mpr ⟨hij.symm, hj⟩)]
  field_simp

/-- (9.4), second part, in the form `D⁽²⁾ᵢⱼ = 2 D⁽¹⁾ᵢⱼ (D⁽¹⁾ᵢᵢ - 1 / (xᵢ - xⱼ))` for `i ≠ j`. -/
theorem derivative2_basis_of_ne (hvs : Set.InjOn v s) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) :
    (derivative^[2] (Lagrange.basis s v j)).eval (v i) =
      2 * (derivative (Lagrange.basis s v j)).eval (v i) *
        ((derivative (Lagrange.basis s v i)).eval (v i) - (v i - v j)⁻¹) := by
  have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hij, hi⟩
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hne : ∀ k ∈ (s.erase j).erase i, v i ≠ v k := fun k hk h =>
    (mem_erase.mp hk).1 (hvs (mem_erase.mp (mem_erase.mp hk).2).2 hi h.symm)
  -- `ℓⱼ'(xᵢ) = wⱼ q(xᵢ)` where `q = ∏_{k ≠ i, j} (X - xₖ)`
  have h1 : (derivative (Lagrange.basis s v j)).eval (v i) =
      nodalWeight s v j * (nodal ((s.erase j).erase i) v).eval (v i) := by
    rw [basis_eq_weight_mul_nodal_erase hj, derivative_C_mul, eval_mul, eval_C,
      eval_nodal_derivative_eval_node_eq hi']
  have hsum : (derivative (Lagrange.basis s v i)).eval (v i) - (v i - v j)⁻¹ =
      ∑ k ∈ (s.erase j).erase i, (v i - v k)⁻¹ := by
    rw [derivative_basis_self hvs hi, ← add_sum_erase _ _ hj', erase_right_comm]; ring
  rw [h1, hsum, basis_eq_weight_mul_nodal_erase hj, iterate_derivative_C_mul, eval_mul, eval_C,
    nodal_eq_mul_nodal_erase hi', eval_iterate_derivative_two_X_sub_C_mul,
    eval_derivative_nodal_of_ne _ hne]
  ring

/-- (9.5): the rows of the differentiation matrices sum to zero, because `∑ⱼ ℓⱼ = 1`.
For every order `m ≥ 1`, `∑ⱼ ℓⱼ⁽ᵐ⁾(x) = 0`. -/
theorem sum_iterate_derivative_basis (hvs : Set.InjOn v s) (hs : s.Nonempty) {m : ℕ}
    (hm : 1 ≤ m) (x : F) :
    ∑ j ∈ s, (derivative^[m] (Lagrange.basis s v j)).eval x = 0 := by
  have h : derivative^[m] (∑ j ∈ s, Lagrange.basis s v j) = 0 := by
    rw [sum_basis hvs hs]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_succ_apply, derivative_one, iterate_derivative_zero]
  rw [← eval_finsetSum, ← iterate_derivative_sum, h, eval_zero]

/-- (9.5): the diagonal entry is minus the sum of the off-diagonal ones in its row:
`D⁽ᵐ⁾ᵢᵢ = -∑_{j ≠ i} D⁽ᵐ⁾ᵢⱼ`. -/
theorem diag_eq_neg_sum_offdiag (hvs : Set.InjOn v s) {i : ι} (hi : i ∈ s) {m : ℕ} (hm : 1 ≤ m) :
    (derivative^[m] (Lagrange.basis s v i)).eval (v i) =
      -∑ j ∈ s.erase i, (derivative^[m] (Lagrange.basis s v j)).eval (v i) := by
  have := sum_iterate_derivative_basis hvs ⟨i, hi⟩ hm (v i)
  rw [← add_sum_erase _ _ hi] at this
  linear_combination this

/-- (9.4), second part, in the form printed in the paper, with `D⁽¹⁾ᵢₖ = (wₖ/wᵢ)/(xᵢ - xₖ)`:
`D⁽²⁾ᵢⱼ = -2 D⁽¹⁾ᵢⱼ (∑_{k ≠ i} D⁽¹⁾ᵢₖ + 1 / (xᵢ - xⱼ))`. -/
theorem derivative2_basis_of_ne' (hvs : Set.InjOn v s) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) :
    (derivative^[2] (Lagrange.basis s v j)).eval (v i) =
      -2 * ((nodalWeight s v j / nodalWeight s v i) / (v i - v j)) *
        (∑ k ∈ s.erase i, (nodalWeight s v k / nodalWeight s v i) / (v i - v k) + (v i - v j)⁻¹) := by
  have hrow : ∑ k ∈ s.erase i, (nodalWeight s v k / nodalWeight s v i) / (v i - v k) =
      -(derivative (Lagrange.basis s v i)).eval (v i) := by
    have := diag_eq_neg_sum_offdiag hvs hi (m := 1) le_rfl
    simp only [Function.iterate_one] at this
    rw [this, neg_neg]
    refine sum_congr rfl fun k hk => ?_
    rw [derivative_basis_of_ne hvs hi (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm]
  rw [derivative2_basis_of_ne hvs hi hj hij, hrow, derivative_basis_of_ne hvs hi hj hij]
  ring

end Barycentric
