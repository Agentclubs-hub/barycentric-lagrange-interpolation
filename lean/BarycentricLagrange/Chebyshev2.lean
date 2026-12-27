import BarycentricLagrange.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Barycentric weights of Chebyshev points of the second kind

We prove formula (5.4) of J.-P. Berrut and L. N. Trefethen, *Barycentric Lagrange
Interpolation*, SIAM Review 46(3), 2004: for the Chebyshev points of the second kind
`x_j = cos (j π / n)`, `j = 0, …, n`, the barycentric weights are
`w_j = 2^(n-1)/n · (-1)^j δ_j`, with `δ_j = 1/2` for `j = 0, n` and `δ_j = 1` otherwise.

The proof identifies the node polynomial `ℓ` with `(X^2 - 1) T_n' / (n 2^(n-1))` and computes
`ℓ'(x_j)` using the Chebyshev differential equation.
-/

open Real Polynomial Polynomial.Chebyshev

namespace Barycentric

/-- Chebyshev points of the second kind. -/
noncomputable def cheb2 (n : ℕ) (j : ℕ) : ℝ := Real.cos (j * π / n)

/-- δ_j = 1/2 at the endpoints, 1 otherwise. -/
noncomputable def cheb2Delta (n j : ℕ) : ℝ := if j = 0 ∨ j = n then 1/2 else 1

lemma cheb2_arg_mem {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    (j * π / n : ℝ) ∈ Set.Icc 0 π := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  constructor
  · positivity
  · rw [div_le_iff₀ hn']
    nlinarith [pi_pos]

/-- The Chebyshev points of the second kind are pairwise distinct. -/
theorem cheb2_injOn {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (cheb2 n) (Finset.range (n + 1)) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have h := injOn_cos (cheb2_arg_mem hn (by omega : i ≤ n))
    (cheb2_arg_mem hn (by omega : j ≤ n)) hij
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp at h
  exact_mod_cast h

lemma derivative_T_succ (m : ℕ) :
    derivative (T ℝ ((m + 1 : ℕ) : ℤ)) = C ((m : ℝ) + 1) * U ℝ m := by
  rw [T_derivative_eq_U]
  push_cast
  simp

lemma eval_U_cheb2 {m j : ℕ} (hj : 0 < j) (hj' : j < m + 1) :
    (U ℝ m).eval (cheb2 (m + 1) j) = 0 := by
  set θ : ℝ := j * π / ((m + 1 : ℕ) : ℝ) with hθ
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsin : sin θ ≠ 0 := by
    apply (sin_pos_of_pos_of_lt_pi _ _).ne'
    · rw [hθ]; have : (0 : ℝ) < j := by exact_mod_cast hj
      positivity
    · rw [hθ, div_lt_iff₀ hm]
      have : (j : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hj'
      nlinarith [pi_pos]
  have h := U_real_cos θ m
  have h2 : (((m : ℤ) : ℝ) + 1) * θ = j * π := by
    rw [hθ]; field_simp; push_cast; ring
  rw [h2, sin_nat_mul_pi] at h
  have : cheb2 (m + 1) j = cos θ := rfl
  rw [this]
  exact (mul_eq_zero.mp h).resolve_right hsin

/-- The auxiliary polynomial `(X^2 - 1) T_{m+1}'`. -/
noncomputable def cheb2Poly (m : ℕ) : ℝ[X] := (X ^ 2 - C 1) * derivative (T ℝ ((m + 1 : ℕ) : ℤ))

lemma cheb2Poly_eq (m : ℕ) :
    cheb2Poly m =
      C (((m : ℝ) + 1) * 2 ^ m) * Lagrange.nodal (Finset.range (m + 2)) (cheb2 (m + 1)) := by
  have hc : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hc' : ((m : ℝ) + 1) * 2 ^ m ≠ 0 := by positivity
  apply Polynomial.eq_of_degree_le_of_eval_index_eq _ (cheb2_injOn (n := m + 1) (by omega))
  · rw [cheb2Poly, derivative_T_succ, degree_mul, degree_X_pow_sub_C (by norm_num),
      degree_C_mul hc, degree_U_natCast]
    simp only [Finset.card_range]
    norm_cast
    omega
  · rw [cheb2Poly, derivative_T_succ, degree_mul, degree_X_pow_sub_C (by norm_num),
      degree_C_mul hc, degree_U_natCast, degree_C_mul hc', Lagrange.degree_nodal]
    simp only [Finset.card_range]
    norm_cast
    omega
  · rw [cheb2Poly, derivative_T_succ, leadingCoeff_mul, leadingCoeff_X_pow_sub_C (by norm_num),
      leadingCoeff_mul, leadingCoeff_C, leadingCoeff_U_natCast, leadingCoeff_mul, leadingCoeff_C,
      (Lagrange.nodal_monic).leadingCoeff]
    ring
  · intro j hj
    rw [eval_mul, eval_C, Lagrange.eval_nodal_at_node hj, mul_zero]
    simp only [Finset.mem_range] at hj
    rw [cheb2Poly, eval_mul]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [cheb2]
    rcases (show j < m + 1 ∨ j = m + 1 by omega) with hjm | rfl
    · rw [derivative_T_succ, eval_mul, eval_U_cheb2 hj0 hjm]; simp
    · have : cheb2 (m + 1) (m + 1) = -1 := by
        simp only [cheb2]
        have h : ((m + 1 : ℕ) : ℝ) * π / ((m + 1 : ℕ) : ℝ) = π := by field_simp
        rw [h, cos_pi]
      rw [this]; simp

lemma derivative_cheb2Poly (m : ℕ) :
    derivative (cheb2Poly m) = X * derivative (T ℝ ((m + 1 : ℕ) : ℤ))
      + (((m + 1 : ℕ) : ℤ) : ℝ[X]) ^ 2 * T ℝ ((m + 1 : ℕ) : ℤ) := by
  have h := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) ((m + 1 : ℕ) : ℤ)
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply] at h
  rw [cheb2Poly, derivative_mul]
  simp only [derivative_sub, derivative_X_pow, derivative_one, map_one, Nat.cast_ofNat, C_ofNat]
  linear_combination -h

/-- **Berrut–Trefethen (5.4)**: barycentric weights of Chebyshev points of the second kind. -/
theorem nodalWeight_cheb2 {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ n) :
    Lagrange.nodalWeight (Finset.range (n + 1)) (cheb2 n) j
      = (2 ^ (n - 1) / n : ℝ) * ((-1) ^ j * cheb2Delta n j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hjs : j ∈ Finset.range (m + 1 + 1) := Finset.mem_range.mpr (by omega)
  have hc : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hjs]
  -- the derivative of the nodal polynomial in terms of `cheb2Poly`
  have hder : eval (cheb2 (m + 1) j) (derivative (Lagrange.nodal (Finset.range (m + 1 + 1))
      (cheb2 (m + 1)))) = eval (cheb2 (m + 1) j) (derivative (cheb2Poly m)) /
        (((m : ℝ) + 1) * 2 ^ m) := by
    rw [cheb2Poly_eq, derivative_C_mul, eval_mul, eval_C]
    field_simp
  rw [hder, derivative_cheb2Poly]
  simp only [eval_add, eval_mul, eval_X, eval_pow, eval_intCast]
  have hcast : (((m + 1 : ℕ) : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hcast' : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, hcast', Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h1 : cheb2 (m + 1) 0 = 1 := by simp [cheb2]
    rw [h1, derivative_T_eval_one, T_eval_one, hcast]
    simp only [cheb2Delta, true_or, ite_true, pow_zero]
    field_simp
    ring
  rcases (show j < m + 1 ∨ j = m + 1 by omega) with hjm | rfl
  · have hT : eval (cheb2 (m + 1) j) (T ℝ ((m + 1 : ℕ) : ℤ)) = (-1) ^ j := by
      rw [cheb2, T_real_cos]
      have : (((m + 1 : ℕ) : ℤ) : ℝ) * (j * π / ((m + 1 : ℕ) : ℝ)) = j * π := by
        push_cast; field_simp
      rw [this, cos_nat_mul_pi]
    have hD : eval (cheb2 (m + 1) j) (derivative (T ℝ ((m + 1 : ℕ) : ℤ))) = 0 := by
      rw [derivative_T_succ, eval_mul, eval_U_cheb2 hj0 hjm, mul_zero]
    have hd : cheb2Delta (m + 1) j = 1 := by
      simp only [cheb2Delta]; rw [ite_eq_right (by omega)]
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [hT, hD, hd, mul_zero, zero_add, inv_div, mul_one]
    field_simp
    exact hsq.symm
  · have h1 : cheb2 (m + 1) (m + 1) = -1 := by
      simp only [cheb2]
      have h : ((m + 1 : ℕ) : ℝ) * π / ((m + 1 : ℕ) : ℝ) = π := by field_simp
      rw [h, cos_pi]
    have hD : eval (-1) (derivative (T ℝ ((m + 1 : ℕ) : ℤ))) = ((m : ℝ) + 1) ^ 2 * (-1) ^ m := by
      rw [derivative_T_succ, eval_mul, eval_C, U_eval_neg_one, Int.cast_negOnePow_natCast]
      push_cast; ring
    have hT : eval (-1) (T ℝ ((m + 1 : ℕ) : ℤ)) = (-1) ^ (m + 1) := by
      rw [T_eval_neg_one, Int.cast_negOnePow_natCast]
    rw [h1, hD, hT]
    simp only [cheb2Delta, or_true, ite_true]
    have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [pow_succ]
    field_simp
    rw [show -(-1 : ℝ) ^ m + (-1) ^ (m + 1) = -2 * (-1) ^ m by ring,
      div_eq_iff (by simp), pow_succ]
    linear_combination (-2 : ℝ) * hsq

/-- (5.4) with (4.2): the barycentric formula for Chebyshev points of the second kind with
the simplified weights `wⱼ = (-1)ʲ δⱼ`. -/
theorem barycentric_cheb2 {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) {x : ℝ}
    (hx : ∀ j ∈ Finset.range (n + 1), x ≠ cheb2 n j) :
    (Lagrange.interpolate (Finset.range (n + 1)) (cheb2 n) f).eval x =
      bary (Finset.range (n + 1)) (cheb2 n) (fun j => (-1) ^ j * cheb2Delta n j) f x :=
  barycentric_formula_of_proportional (cheb2_injOn hn) f _
    (div_ne_zero (by positivity) (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)))
    (fun j hj => nodalWeight_cheb2 hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hx

end Barycentric
