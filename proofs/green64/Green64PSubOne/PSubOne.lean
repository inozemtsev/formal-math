module

public import Green64PSubOne.Reduction
public import Green64PSubOne.Port.Infinitude

@[expose] public section

/-!
# The `p - 1` variant of Green's Problem 64

For infinitely many primes `p`, the integer `p - 1` has an odd number of prime
factors counted with multiplicity. The witnesses are the primes `p = 4u + 1`
with `Ω u` odd from `Green64Analytic.Parity.four_mul_add_one_witnesses_unbounded`;
`Ω (4u) = Ω u + 2` keeps the parity (`Green64PSubOne.Reduction`).

The theorem carries the name and statement of
`Green64.green_64.variants.p_sub_one` in Google DeepMind's formal-conjectures
collection, as in the Challenge module `ChallengePSubOne`.
-/

open ArithmeticFunction

open scoped ArithmeticFunction.Omega

namespace Green64

/-- For infinitely many primes `p`, the integer `p - 1` has an odd number of
prime factors, counted with multiplicity. -/
theorem green_64.variants.p_sub_one :
    {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite :=
  Green64PSubOne.p_sub_one_of_four_mul_add_one
    Green64Analytic.Parity.four_mul_add_one_witnesses_unbounded

end Green64
