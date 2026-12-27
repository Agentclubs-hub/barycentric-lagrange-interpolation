import BarycentricLagrange.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Interpolation in the roots of unity (Berrut & Trefethen 2004, Section 8)

For the `n`-th roots of unity `zⱼ = ζʲ` (`ζ` a primitive `n`-th root of unity),
`ℓ(z) = zⁿ - 1` and the barycentric weights are `wⱼ = zⱼ / n`, so that
`p(z) = (∑ⱼ zⱼ fⱼ / (z - zⱼ)) / (∑ⱼ zⱼ / (z - zⱼ))`.
-/

open Polynomial Finset Lagrange

namespace Barycentric

variable {F : Type*} [Field F] {ζ : F} {n : ℕ}

theorem rootsOfUnity_injOn (hζ : IsPrimitiveRoot ζ n) :
    Set.InjOn (fun j : ℕ => ζ ^ j) (range n) := fun _ hi _ hj h =>
  hζ.pow_inj (mem_range.mp hi) (mem_range.mp hj) h

/-- Section 8: `ℓ(z) = ∏ⱼ (z - zⱼ) = zⁿ - 1`. -/
theorem nodal_rootsOfUnity (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    nodal (range n) (fun j : ℕ => ζ ^ j) = X ^ n - 1 := by
  have hdeg : (X ^ n - 1 : F[X]).degree = n := by
    rw [degree_sub_eq_left_of_degree_lt] <;> simp [hn]
  refine (eq_of_degree_le_of_eval_index_eq (range n) (rootsOfUnity_injOn hζ) ?_ ?_ ?_ ?_).symm
  · rw [hdeg, card_range]
  · rw [hdeg, degree_nodal, card_range]
  · rw [nodal_monic.leadingCoeff, leadingCoeff_X_pow_sub_one hn]
  · intro j hj
    rw [eval_nodal_at_node hj, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul,
      hζ.pow_eq_one, one_pow, sub_self]

/-- Section 8: the barycentric weights of the `n`-th roots of unity are `wⱼ = zⱼ / n`. -/
theorem nodalWeight_rootsOfUnity (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) {j : ℕ}
    (hj : j < n) :
    nodalWeight (range n) (fun j : ℕ => ζ ^ j) j = ζ ^ j / n := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by simp [h])
  rw [weight_eq_inv_derivative (mem_range.mpr hj), nodal_rootsOfUnity hζ hn0]
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C,
    eval_pow, eval_X]
  have hz : (ζ ^ j) ^ (n - 1) * ζ ^ j = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn0, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hζj : ζ ^ j ≠ 0 := fun h => by simp [h] at hz
  rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hζj]
  linear_combination (n : F) * hz

/-- Section 8: the barycentric formula for the roots of unity,
`p(z) = (∑ⱼ zⱼ fⱼ / (z - zⱼ)) / (∑ⱼ zⱼ / (z - zⱼ))` for `z` not a root of unity. -/
theorem barycentric_rootsOfUnity (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (f : ℕ → F)
    {z : F} (hz : ∀ j ∈ range n, z ≠ ζ ^ j) :
    (interpolate (range n) (fun j : ℕ => ζ ^ j) f).eval z =
      bary (range n) (fun j : ℕ => ζ ^ j) (fun j => ζ ^ j) f z :=
  barycentric_formula_of_proportional (rootsOfUnity_injOn hζ) f _ (inv_ne_zero hn)
    (fun j hj => by rw [nodalWeight_rootsOfUnity hζ hn (mem_range.mp hj), div_eq_inv_mul]) hz

end Barycentric
