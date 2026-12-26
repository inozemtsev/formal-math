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
-/

open scoped ArithmeticFunction.Omega

namespace Green64PSubOne

/-- `Green64.green_64.variants.p_sub_one`: infinitely many primes `p` have
`Ω (p - 1)` odd. -/
theorem p_sub_one : {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite :=
  p_sub_one_of_four_mul_add_one Green64Analytic.Parity.four_mul_add_one_witnesses_unbounded

end Green64PSubOne
