import Green64PSubOne.PSubOne

open scoped ArithmeticFunction.Omega

/-! Statement and axiom checks for `Green64PSubOne.p_sub_one`. The type is the
upstream statement `Green64.green_64.variants.p_sub_one`, written out verbatim. -/

example : {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite := Green64PSubOne.p_sub_one

#print axioms Green64PSubOne.p_sub_one
#print axioms Green64Analytic.Parity.four_mul_add_one_witnesses_unbounded
