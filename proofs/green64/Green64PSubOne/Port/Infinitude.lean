module

public import Green64.Infinitude
public import Green64PSubOne.Port.PrimeExtraction

@[expose] public section

/-!
# Arbitrarily large witnesses `4u + 1`

Apply the ported prime-extraction theorem to the same fixed smooth cutoff as
`Green64.Infinitude`. Its support places `u` above `exp L`, so choosing `L`
large gives a prime `4u + 1` with `Ω u` odd above any prescribed bound.
-/

section

set_option maxHeartbeats 2200000
set_option autoImplicit false
open Filter ArithmeticFunction
open scoped BigOperators Classical Topology ContDiff ArithmeticFunction.Omega
namespace Green64Analytic.Parity
open SourceBlockSieve

/-- For every bound `M` there is `u > M` with `4u + 1` prime and `Ω u` odd. -/
theorem four_mul_add_one_witnesses_unbounded (M : ℕ) :
    ∃ u : ℕ, M < u ∧ (4 * u + 1).Prime ∧ Odd (Ω u) := by
  have hCandidates := negative_parity_prime_candidates_four
    localizingBump localizingBump_smooth
    localizingBump_support localizingBump_nonneg
    localizingBump_le_one localizingBump_interior
  have hExp : ∀ᶠ L : ℝ in atTop, (M : ℝ) < Real.exp L :=
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (M : ℝ))
  obtain ⟨L, hCandidate, hLarge⟩ := (hCandidates.and hExp).exists
  obtain ⟨u, -, -, -, hLo, -, -, hPrime, hOdd⟩ := hCandidate
  have hM : M < u := by exact_mod_cast hLarge.trans_le hLo
  exact ⟨u, hM, hPrime, hOdd⟩

end Green64Analytic.Parity

end
