import BarycentricLagrange.Basic

/-!
# Weights for equispaced nodes (Berrut & Trefethen 2004, eq. (5.1))

For the equispaced nodes `xⱼ = a + j h`, `j = 0, …, n`, with `h ≠ 0`,
`wⱼ = (-1)^(n-j) (n choose j) / (hⁿ n!)`. After cancelling the factor `1/(hⁿ n!)`,
which does not depend on `j`, this is `wⱼ = (-1)^(n-j) (n choose j)`, i.e. eq. (5.1) up to the
global sign `(-1)ⁿ`, which also cancels in the barycentric formula (4.2).
-/

open Polynomial Finset Lagrange

namespace Barycentric

variable {F : Type*} [Field F] [CharZero F]

/-- Equispaced nodes `xⱼ = a + j h`. -/
def equi (a h : F) (j : ℕ) : F := a + j * h

theorem equi_injOn {a h : F} (hh : h ≠ 0) (n : ℕ) : Set.InjOn (equi a h) (range (n + 1)) := by
  intro i _ j _ hij
  simp only [equi, add_right_inj, mul_eq_mul_right_iff, hh, or_false] at hij
  exact_mod_cast hij

omit [CharZero F] in
/-- `∏_{k ≠ j, k ≤ n} (j - k) = (-1)^(n-j) j! (n-j)!`. -/
theorem prod_erase_sub (n j : ℕ) (hj : j ≤ n) :
    ∏ k ∈ (range (n + 1)).erase j, ((j : F) - k) =
      (-1) ^ (n - j) * (j.factorial * (n - j).factorial) := by
  have hsplit : (range (n + 1)).erase j = range j ∪ Ico (j + 1) (n + 1) := by
    ext k; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range j) (Ico (j + 1) (n + 1)) := by
    rw [disjoint_left]; intro k hk hk'; simp only [mem_range, mem_Ico] at hk hk'; omega
  rw [hsplit, prod_union hdisj]
  have h1 : ∏ k ∈ range j, ((j : F) - k) = j.factorial := by
    rw [← prod_range_reflect, ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ∏ k ∈ Ico (j + 1) (n + 1), ((j : F) - k) = (-1) ^ (n - j) * (n - j).factorial := by
    rw [prod_Ico_eq_prod_range, show n + 1 - (j + 1) = n - j by omega,
      ← prod_range_add_one_eq_factorial, Nat.cast_prod,
      show ((-1 : F)) ^ (n - j) = ∏ _i ∈ range (n - j), (-1 : F) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    push_cast; ring
  rw [h1, h2]; ring

/-- (5.1), unnormalized: `wⱼ = (-1)^(n-j) (n choose j) / (hⁿ n!)` for equispaced nodes. -/
theorem nodalWeight_equi {a h : F} (hh : h ≠ 0) {n j : ℕ} (hj : j ≤ n) :
    nodalWeight (range (n + 1)) (equi a h) j =
      (-1) ^ (n - j) * (n.choose j : F) / (h ^ n * n.factorial) := by
  rw [weight_eq]
  have : ∀ k, equi a h j - equi a h k = ((j : F) - k) * h := fun k => by simp only [equi]; ring
  simp_rw [this, prod_mul_distrib, prod_erase_sub n j hj, prod_const,
    card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hj)), card_range]
  have hc : (n.choose j : F) * (j.factorial * (n - j).factorial) = n.factorial := by
    rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hf : (j.factorial : F) * (n - j).factorial ≠ 0 := by positivity
  have hpow : ((-1 : F) ^ (n - j)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [← hc]
  have hC : (n.choose j : F) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  field_simp
  rw [hpow, Nat.succ_sub_one, one_mul]

/-- (5.1): the equispaced weights are proportional to `(-1)ʲ (n choose j)`, with a
proportionality constant `(-1)ⁿ / (hⁿ n!)` that does not depend on `j`. -/
theorem nodalWeight_equi_eq_const_mul {a h : F} (hh : h ≠ 0) {n j : ℕ} (hj : j ≤ n) :
    nodalWeight (range (n + 1)) (equi a h) j =
      ((-1) ^ n / (h ^ n * n.factorial)) * ((-1) ^ j * (n.choose j : F)) := by
  rw [nodalWeight_equi hh hj]
  have hn : ((-1 : F) ^ n) = (-1) ^ (n - j) * (-1) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hsq : ((-1 : F) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hd : (h ^ n * n.factorial : F) ≠ 0 := by positivity
  field_simp
  rw [hn]
  linear_combination (-(-1 : F) ^ (n - j) * (n.choose j : F)) * hsq

end Barycentric
