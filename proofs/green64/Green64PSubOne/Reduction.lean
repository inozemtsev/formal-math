module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# The `p - 1` variant of Green's Problem 64: reduction to primes `4u + 1`

If `4u + 1` is prime and `Ω u` is odd, then `p = 4u + 1` has `Ω (p - 1) = Ω u + 2`,
which is odd. So the `p - 1` variant follows once `4u + 1` is prime for unboundedly
many `u` with `Ω u` odd.

The weight of the `green_64` proof already forces `Ω u` odd (`(1 - E)/2`), so this
route keeps its parity and changes only the linear form, from `u + 2` to `4u + 1`.
Both forms have the same local factors at every prime, hence the same singular series.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace Green64PSubOne

/-- `Ω (4u) = Ω u + 2` for `u ≠ 0`. -/
theorem cardFactors_four_mul {u : ℕ} (hu : u ≠ 0) : Ω (4 * u) = Ω u + 2 := by
  rw [cardFactors_mul (by norm_num) hu, show (4 : ℕ) = 2 ^ 2 by norm_num,
    cardFactors_apply_prime_pow Nat.prime_two]
  omega

/-- A prime `4u + 1` with `Ω u` odd satisfies the `p - 1` condition. -/
theorem mem_of_four_mul_add_one {u : ℕ} (hu : Odd (Ω u)) (hp : (4 * u + 1).Prime) :
    4 * u + 1 ∈ {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))} := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  refine ⟨hp, ?_⟩
  rw [Nat.add_sub_cancel, cardFactors_four_mul hu0]
  exact hu.add_even even_two

/-- The reduction: if `4u + 1` is prime for unboundedly many `u` with `Ω u` odd,
then infinitely many primes `p` have `Ω (p - 1)` odd. -/
theorem p_sub_one_of_four_mul_add_one
    (h : ∀ M : ℕ, ∃ u : ℕ, M < u ∧ (4 * u + 1).Prime ∧ Odd (Ω u)) :
    {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨u, hMu, hp, hu⟩ := h M
  exact ⟨4 * u + 1, mem_of_four_mul_add_one hu hp, by omega⟩

end Green64PSubOne
