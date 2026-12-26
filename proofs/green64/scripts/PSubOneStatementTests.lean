module

public import Green64PSubOne.PSubOne
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

open scoped ArithmeticFunction.Omega

-- The exact proposition, with the underlying Mathlib function written explicitly.
example : Set.Infinite
    {p : ℕ | Nat.Prime p ∧ Odd (ArithmeticFunction.cardFactors (p - 1))} :=
  Green64.green_64.variants.p_sub_one

-- Every bound has a witness u with 4u + 1 prime and Ω u odd.
example (M : ℕ) : ∃ u : ℕ, M < u ∧ Nat.Prime (4 * u + 1) ∧ Odd (Ω u) :=
  Green64Analytic.Parity.four_mul_add_one_witnesses_unbounded M

-- Such witnesses suffice, since Ω (4u) = Ω u + 2.
example (h : ∀ M : ℕ, ∃ u : ℕ, M < u ∧ (4 * u + 1).Prime ∧ Odd (Ω u)) :
    {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite :=
  Green64PSubOne.p_sub_one_of_four_mul_add_one h

-- 13 = 4 * 3 + 1 is prime and Ω 3 = 1 is odd, so 13 is in the set (Ω 12 = 3).
example : 13 ∈ {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))} :=
  Green64PSubOne.mem_of_four_mul_add_one (u := 3)
    (by rw [ArithmeticFunction.cardFactors_apply_prime (by norm_num)]; decide)
    (by norm_num)

-- Multiplicities matter: 7 - 1 = 2 * 3 has two prime factors, so 7 is not in the set.
example : 7 ∉ {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))} := by
  rintro ⟨-, hodd⟩
  rw [show (7 : ℕ) - 1 = 2 * 3 by norm_num,
    ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_three] at hodd
  exact (by decide : ¬ Odd 2) hodd
