module

public import Green64.Library.Sieve.Foundations.Part043
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part042

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part043` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 13000000
/-- The two legitimate positive Fourier-tail ghosts from zero-eta
physical pairs cost at most TWICE the original unrestricted positive
source absolute coefficient mass. The eta-active source is an actual
subset of full physical events BEFORE Fourier truncation, so the
inclusion may be used for |W| but NOT for complex signed Fourier norms.
No source e-Pfree cut, no fake #characters or #e/n multiplicities. -/
theorem parity_original_actual_true_psi_zero_eta_spectral_ghost_double_full_mass434_four
    (d : ℕ) (L U E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ)
    (hU : 0<U) (hE : 0<E) (hV : 0<V)
    (hDyad : ∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)≤2*U)
    (hZpos : ∀Z∈ZS,0<Z)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → a≤t ∧ t≤b)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (H : ℕ) (T : ℝ) (hT : 0<T) :
    let EF := parityOriginalHistoricalFullOddEEnvelope434 E
    let J := parityOriginalHistoricalFullNEnvelope434 V
    let Full := parityOriginalActualTruePsiGlobalPhysicalBall434Four
      d L U E V hL band slot delta freq rho alpha signed Y K KS ZS
      buf a b T hSmooth hSupport
    let Active := parityOriginalActualTruePsiEtaActiveGlobalPhysicalBall434Four
      d L U E V hL band slot delta freq rho alpha signed Y K KS ZS
      buf a b T hSmooth hSupport
    let FullMass := ∑k∈KS,∑Z∈ZS,
      ∑e∈EF,∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
            d L band slot delta Y e m K J k
          let W : (ℕ×ℕ) → ℂ := fun q =>
            parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
              d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
            parityOriginalHistoricalDyadicSmoothPsi434
              ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
          let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
            L hL U E (2*V) (8*(Z:ℝ)) (8*k) buf a b hSmooth hSupport
          parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
            (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)
        else 0
    let ActiveMass := ∑k∈KS,∑Z∈ZS,
      ∑e∈EF,∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
            d L E V hL band slot delta Y e m K J k
          let W : (ℕ×ℕ) → ℂ := fun q =>
            parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
              d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
            parityOriginalHistoricalDyadicSmoothPsi434
              ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
          let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
            L hL U E (2*V) (8*(Z:ℝ)) (8*k) buf a b hSmooth hSupport
          parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
            (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)
        else 0
    ‖Full-Active‖ ≤ 2*FullMass := by
  classical
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let Src := parityOriginalActualTruePsiGlobalPhysicalSource434Four
    d L E V hL band slot delta freq rho alpha signed Y K KS ZS
  let Full := parityOriginalActualTruePsiGlobalPhysicalBall434Four
    d L U E V hL band slot delta freq rho alpha signed Y K KS ZS
    buf a b T hSmooth hSupport
  let Active := parityOriginalActualTruePsiEtaActiveGlobalPhysicalBall434Four
    d L U E V hL band slot delta freq rho alpha signed Y K KS ZS
    buf a b T hSmooth hSupport
  let FullMass : ℝ := ∑k∈KS,∑Z∈ZS,
    ∑e∈EF,∑m∈K,
      if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
        let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot delta Y e m K J k
        let W : (ℕ×ℕ) → ℂ := fun q =>
          parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
          parityOriginalHistoricalDyadicSmoothPsi434
            ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
        let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
          L hL U E (2*V) (8*(Z:ℝ)) (8*k) buf a b hSmooth hSupport
        parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
          (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)
      else 0
  let ActiveMass : ℝ := ∑k∈KS,∑Z∈ZS,
    ∑e∈EF,∑m∈K,
      if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
        let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
          d L E V hL band slot delta Y e m K J k
        let W : (ℕ×ℕ) → ℂ := fun q =>
          parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
          parityOriginalHistoricalDyadicSmoothPsi434
            ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
        let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
          L hL U E (2*V) (8*(Z:ℝ)) (8*k) buf a b hSmooth hSupport
        parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
          (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)
      else 0

  have hOld := parity_original_actual_true_psi_zero_eta_spectral_ghost_two_paid434_four
    d L U E V hL band slot delta freq rho alpha signed Y K KS ZS
    hU hE hV hDyad hZpos buf a b hSmooth hSupport hOne4 H T hT
  dsimp only at hOld ⊢
  change ‖Full-Active‖≤FullMass+ActiveMass at hOld
  change ‖Full-Active‖≤2*FullMass
  have hSub : ActiveMass ≤ FullMass := by
    dsimp only [ActiveMass,FullMass]
    apply Finset.sum_le_sum
    intro k hk
    apply Finset.sum_le_sum
    intro Z hz
    apply Finset.sum_le_sum
    intro e he
    apply Finset.sum_le_sum
    intro m hm
    by_cases hkm : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K
    · simp only [hkm,ite_true]
      let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot delta Y e m K J k
      let W : (ℕ×ℕ) → ℂ := fun q =>
        parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
        parityOriginalHistoricalDyadicSmoothPsi434
          ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hL U E (2*V) (8*(Z:ℝ)) (8*k) buf a b hSmooth hSupport
      have hcell := parity_original_actual_3d_eta_filtered_moment_tail_le_full434
        S (fun q : ℕ×ℕ =>
          parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2 ≠ 0)
        W H f T hT
      simpa only [parityOriginalActualTruePsiEtaActivePhysicalEvents434Four,
        S,W,f] using hcell
    · simp [hkm]
  linarith
end Green64Analytic.Parity
end
end
