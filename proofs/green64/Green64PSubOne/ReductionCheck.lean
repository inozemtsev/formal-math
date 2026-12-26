import Green64PSubOne.Reduction
import Mathlib.Tactic.NormNum.Prime

open scoped ArithmeticFunction.Omega

/-! Statement and axiom checks for the `4u + 1` reduction. The conclusion is the
upstream statement `Green64.green_64.variants.p_sub_one`, written out verbatim. -/

example (h : ∀ M : ℕ, ∃ u : ℕ, M < u ∧ (4 * u + 1).Prime ∧ Odd (Ω u)) :
    {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite :=
  Green64PSubOne.p_sub_one_of_four_mul_add_one h

-- 13 = 4 * 3 + 1 is prime and Ω 3 = 1 is odd, so 13 is in the set (Ω 12 = 3).
example : 13 ∈ {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))} :=
  Green64PSubOne.mem_of_four_mul_add_one (u := 3)
    (by rw [ArithmeticFunction.cardFactors_apply_prime (by norm_num)]; decide)
    (by norm_num)

#print axioms Green64PSubOne.p_sub_one_of_four_mul_add_one
