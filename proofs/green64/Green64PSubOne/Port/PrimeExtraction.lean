module

public import Green64.PrimeExtraction
public import Green64PSubOne.Port.Sieve.PrimeMass

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.PrimeExtraction` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
set_option maxHeartbeats 2600000
set_option autoImplicit false
open Filter ArithmeticFunction
open scoped BigOperators Classical Topology ContDiff ArithmeticFunction.Omega
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT FrozenBins
/-- The negative candidate projector alone forces Omega(u) odd: the
twenty-slot ordinary part has even Omega and the P-parity exponent is odd.
No primality of the shifted integer is used. -/
theorem b628_parity_negative_candidate_odd_omega434_four
    {B G : Type} [Fintype B] [DecidableEq B] [Fintype G]
    (Q : B→Finset ℕ) (P : G→Finset ℕ) (u : ℕ)
    (hQ : ∀b p,p∈Q b→p.Prime)
    (hA : 0<sourceOriginalA 20 Q P u) :
    Odd (Ω u) := by
  have hPodd : Odd (sourceOriginalPParityExponent (Finset.univ.biUnion P) u) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hz : sourceOriginalA 20 Q P u=0 := by
      simp [sourceOriginalA,he.neg_one_pow]
    linarith
  have hu : u≠0 := by
    intro hz
    simp [hz,sourceOriginalPParityExponent] at hPodd
  have hc : sourceOriginalOrdinaryCoefficient 20 Q
      (sourceOriginalOrdinaryPart (Finset.univ.biUnion P) u)≠0 := by
    intro hz
    have ha0 : sourceOriginalA 20 Q P u=0 := by
      simp [sourceOriginalA,sourceOriginalA0,hz]
    linarith
  have hOmega:=b628_parity_twenty_slot_omega434 Q P u hu hQ hc
  have he : Even (Fintype.card B*20) :=
    (Nat.even_mul).2 (Or.inr (by decide))
  rw [hOmega]
  exact he.add_odd hPodd

/-- A positive prime-mass summand gives a shifted prime in the support of
the cutoff. `Ω` counts all prime factors with multiplicity. -/
theorem negative_parity_prime_candidates_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t, 0 ≤ Psi t) (hLe : ∀ t, Psi t ≤ 1)
    (hInterior : ∃ t : ℝ, 1 < t ∧ t < 2 ∧ 0 < Psi t) :
    ∀ᶠ L : ℝ in atTop, ∃ u : ℕ,
      u ∈ Finset.range (⌊2 * Real.exp L⌋₊ + 1) ∧
      0 < parityWeight (sourceOriginalLiteralDepth 20 L) L (-1) u ∧
      0 < Psi ((u : ℝ) / Real.exp L) ∧
      Real.exp L ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * Real.exp L ∧
      0 < u ∧ (4 * u + 1).Prime ∧ Odd (Ω u) := by
  filter_upwards [negative_prime_mass_eventually_pos_four
    Psi hSmooth hSupport hNonneg hLe hInterior] with L hMass
  unfold primeMassFour at hMass
  have hSome : ∃ u ∈ Finset.range (⌊2 * Real.exp L⌋₊ + 1),
      0 < (if (4 * u + 1).Prime then
        parityWeight (sourceOriginalLiteralDepth 20 L) L (-1) u *
          Psi ((u : ℝ) / Real.exp L) else 0) := by
    by_contra hh
    push Not at hh
    exact (not_lt_of_ge (Finset.sum_nonpos hh)) hMass
  obtain ⟨u, hu, hTerm⟩ := hSome
  have hp : (4 * u + 1).Prime := by
    by_contra h
    simp only [if_neg h, lt_self_iff_false] at hTerm
  have hWeight : 0 < parityWeight (sourceOriginalLiteralDepth 20 L)
      L (-1) u * Psi ((u : ℝ) / Real.exp L) := by
    simpa only [if_pos hp] using hTerm
  have hA : 0 < parityWeight (sourceOriginalLiteralDepth 20 L)
      L (-1) u := by
    by_contra hh
    have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh)
      (hNonneg ((u : ℝ) / Real.exp L))
    linarith
  have hPsi : 0 < Psi ((u : ℝ) / Real.exp L) :=
    (mul_pos_iff_of_pos_left hA).mp hWeight
  have hLoc := hSupport
    (show (u : ℝ) / Real.exp L ∈ Function.support Psi from ne_of_gt hPsi)
  have hLo : Real.exp L ≤ (u : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos L)).mp hLoc.1
  have hHi : (u : ℝ) ≤ 2 * Real.exp L :=
    (div_le_iff₀ (Real.exp_pos L)).mp hLoc.2
  have huPos : 0 < u := by exact_mod_cast (Real.exp_pos L).trans_le hLo
  have hOriginal : 0 < sourceOriginalA 20
      (sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L)
      (sourceOriginalPAllActualBands 20 L) u := by
    simpa only [parity_original_minus_parity_A_eq_original_A434] using hA
  have hOdd : Odd (Ω u) := b628_parity_negative_candidate_odd_omega434_four
    (sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L)
    (sourceOriginalPAllActualBands 20 L) u
    (source_original_Q_actual_prime 20 (sourceOriginalLiteralDepth 20 L) L) hOriginal
  exact ⟨u, hu, hA, hPsi, hLo, hHi, huPos, hp, hOdd⟩
end Green64Analytic.Parity
end
