module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Set.Finite.Basic

/-!
Ben Green posed this question as Problem 64 in 100 Open Problems (p. 31).
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.64

Problem 64 asks about `p - 2`; Green remarks that the version with `p - 1` is
probably more natural. The statement below is
`Green64.green_64.variants.p_sub_one` from Google DeepMind's formal-conjectures
collection (`FormalConjectures/GreensOpenProblems/64.lean`), with the same
name, opens and proposition.

`Ω n` is Mathlib's `ArithmeticFunction.cardFactors n`, the number of prime
factors of `n` counted with multiplicity. For a prime `p`, the natural-number
subtraction `p - 1` is the ordinary one.
-/

public section

open ArithmeticFunction

open scoped ArithmeticFunction.Omega

namespace Green64

/-- For infinitely many primes `p`, the integer `p - 1` has an odd number of
prime factors, counted with multiplicity. -/
theorem green_64.variants.p_sub_one :
    {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite := by
  sorry

end Green64
