import BarycentricLagrange.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Barycentric weights of Chebyshev points of the first kind

Reference: J.-P. Berrut and L. N. Trefethen, *Barycentric Lagrange Interpolation*,
SIAM Review 46(3), 2004, eq. (5.3).

For the Chebyshev points of the first kind `x_j = cos((2j+1)π/(2n+2))`, `j = 0, …, n`,
the barycentric weights `w_j = ∏_{k ≠ j} (x_j - x_k)⁻¹` are
`w_j = (2^n / (n+1)) · (-1)^j · sin((2j+1)π/(2n+2))`.

Proof: `T_{n+1} = 2^n · ℓ` where `ℓ` is the nodal polynomial, so
`w_j = 1 / ℓ'(x_j) = 2^n / T'_{n+1}(x_j) = 2^n / ((n+1) U_n(x_j))`, and
`U_n(cos θ) sin θ = sin((n+1)θ)`.
-/

open Real Polynomial

namespace Barycentric

/-- Chebyshev points of the first kind: x_j = cos((2j+1)π/(2n+2)), j = 0..n. -/
noncomputable def cheb1 (n : ℕ) (j : ℕ) : ℝ := Real.cos ((2 * j + 1) * π / (2 * n + 2))

lemma cheb1_eq (n j : ℕ) :
    cheb1 n j = Real.cos ((2 * j + 1) * π / (2 * ((n + 1 : ℕ) : ℝ))) := by
  unfold cheb1; push_cast; ring_nf

theorem cheb1_injOn (n : ℕ) : Set.InjOn (cheb1 n) (Finset.range (n + 1)) := by
  have h := (Finset.range (n + 1)).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup (n + 1))
  intro a ha b hb hab
  exact h ha hb (by simpa [cheb1_eq] using hab)

/-- `T_{n+1} = 2^n · ∏_j (X - x_j)`. -/
theorem T_eq_nodal_cheb1 (n : ℕ) :
    Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) = C (2 ^ n) * Lagrange.nodal (Finset.range (n + 1)) (cheb1 n) := by
  have hroots := Chebyshev.roots_T_real (n + 1)
  have hcard : Multiset.card (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).roots
      = (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).natDegree := by
    rw [hroots, Chebyshev.natDegree_T, Int.natAbs_natCast, Finset.card_val,
      Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range (n + 1)).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup (n + 1))
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard, Chebyshev.leadingCoeff_T,
    Int.natAbs_natCast, Nat.add_sub_cancel, hroots]
  congr 1
  have hinj : Set.InjOn (fun k : ℕ => cos ((2 * k + 1) * π / (2 * ((n + 1 : ℕ) : ℝ))))
      (Finset.range (n + 1)) :=
    (Finset.range (n + 1)).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup (n + 1))
  rw [← Finset.prod_eq_multiset_prod, Finset.prod_image hinj, Lagrange.nodal]
  simp only [cheb1_eq]

theorem nodalWeight_cheb1 (n : ℕ) {j : ℕ} (hj : j ≤ n) :
    Lagrange.nodalWeight (Finset.range (n+1)) (cheb1 n) j
      = (2 ^ n / (n + 1) : ℝ) * ((-1) ^ j * Real.sin ((2 * j + 1) * π / (2 * n + 2))) := by
  set θ : ℝ := (2 * j + 1) * π / (2 * n + 2) with hθ
  have hjs : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hjs]
  -- derivative of the nodal polynomial via T_{n+1}
  have hT := congrArg derivative (T_eq_nodal_cheb1 n)
  rw [Chebyshev.T_derivative_eq_U, derivative_C_mul] at hT
  have hev := congrArg (eval (cheb1 n j)) hT
  simp only [eval_mul, eval_C, eval_intCast] at hev
  have hU : (Chebyshev.U ℝ (((n + 1 : ℕ) : ℤ) - 1)).eval (cheb1 n j) * sin θ = (-1) ^ j := by
    have : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
    rw [this, cheb1, ← hθ, Chebyshev.U_real_cos]
    have : ((n : ℤ) : ℝ) + 1 = (n + 1 : ℝ) := by push_cast; ring
    rw [this]
    have : (n + 1 : ℝ) * θ = (j : ℝ) * π + π / 2 := by
      rw [hθ]; field_simp
    rw [this, sin_add_pi_div_two, cos_nat_mul_pi]
  have hn1 : ((n + 1 : ℕ) : ℤ) = ((n : ℝ) + 1 : ℝ) := by push_cast; ring
  rw [hn1] at hev
  apply inv_eq_of_mul_eq_one_right
  have hpm : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination (-1 : ℝ) ^ j * sin θ * hev.symm + (n + 1 : ℝ) * (-1 : ℝ) ^ j * hU + (n + 1 : ℝ) * hpm

/-- (5.3) with (4.2): the barycentric formula for Chebyshev points of the first kind with
the simplified weights `wⱼ = (-1)ʲ sin((2j+1)π/(2n+2))`. -/
theorem barycentric_cheb1 (n : ℕ) (f : ℕ → ℝ) {x : ℝ}
    (hx : ∀ j ∈ Finset.range (n + 1), x ≠ cheb1 n j) :
    (Lagrange.interpolate (Finset.range (n + 1)) (cheb1 n) f).eval x =
      bary (Finset.range (n + 1)) (cheb1 n)
        (fun j => (-1) ^ j * Real.sin ((2 * j + 1) * π / (2 * n + 2))) f x :=
  barycentric_formula_of_proportional (cheb1_injOn n) f _ (by positivity)
    (fun j hj => nodalWeight_cheb1 n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hx

end Barycentric
