module

public import Green64.Library.Sieve.Foundations.Part041
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part040

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part041` to the shift 4u+1.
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
set_option maxHeartbeats 14000000
/-- Correct full-original source complex smooth Fourier physical
outer with ALL natural (e,m,k,m',n), the ACTUAL all-odd positive
Cauchy support, and the full ψ(z/Z) neighboring Z dyads. The
cofactor α and authentic two-endpoint B509 Q/P/H0/W1/ε signed
weights are kept INSIDE the source cell definition. -/
def parityOriginalActualTruePsiGlobalPhysicalSource434Four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ) : ℂ :=
  ∑k∈KS,∑Z∈ZS,
    ∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
      ∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          parityOriginalActualTruePsiPhysicalCell434Four
            d L E V (Z:ℝ) hL band slot δ ξ rho alpha signed
            Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k
        else 0
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 14000000
/-- The same actual h=-2 full-odd source finite sum with ONE 3D
Schwartz Fourier BALL per original signed k and every real smooth
ψ scale Z. Buffer one through log4 is necessary for SOURCE equality. -/
def parityOriginalActualTruePsiGlobalPhysicalBall434Four
    (d : ℕ) (L U E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ)
    (buf : ℝ → ℂ) (a b T : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → a≤t ∧ t≤b) : ℂ :=
  ∑k∈KS,∑Z∈ZS,
    ∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
      ∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          parityOriginalActualTruePsiPhysicalCellFourierBall434Four
            d L U E V (Z:ℝ) hL band slot δ ξ rho alpha signed
            Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k
            buf a b T hSmooth hSupport
        else 0
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 14000000
/-- Every real original source term belongs to its genuine smooth
ψ source carrier and has an actual per-cell paid 3D Fourier error.
This is an EXACT global complex-four-sum triangle after taking
SOURCE−BALL difference, with true signed k and both neighboring Z.
It does not invoke false norm monotonicity of a subset of characters
and does not add any scalar saving hypothesis. -/
theorem parity_original_actual_true_psi_global_physical_ball_error_le_mass434_four
    (d : ℕ) (L U E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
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
    ‖parityOriginalActualTruePsiGlobalPhysicalSource434Four
        d L E V hL band slot δ ξ rho alpha signed Y K KS ZS -
      parityOriginalActualTruePsiGlobalPhysicalBall434Four
        d L U E V hL band slot δ ξ rho alpha signed Y K KS ZS
        buf a b T hSmooth hSupport‖ ≤
    ∑k∈KS,∑Z∈ZS,
      ∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
        ∑m∈K,
          if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
            let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
              d L band slot δ Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k
            let W : (ℕ×ℕ) → ℂ := fun q =>
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
            let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
              L hL U E (2*V) (8*(Z:ℝ)) (8*k) buf a b hSmooth hSupport
            parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
              (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)
          else 0 := by
  classical
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let Src : ℤ → ℕ → ℕ → ℕ → ℂ := fun k Z e m =>
    if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      parityOriginalActualTruePsiPhysicalCell434Four
        d L E V (Z:ℝ) hL band slot δ ξ rho alpha signed Y e m K J k
    else 0
  let Bal : ℤ → ℕ → ℕ → ℕ → ℂ := fun k Z e m =>
    if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      parityOriginalActualTruePsiPhysicalCellFourierBall434Four
        d L U E V (Z:ℝ) hL band slot δ ξ rho alpha signed Y e m K J k
        buf a b T hSmooth hSupport
    else 0
  let Err : ℤ → ℕ → ℕ → ℕ → ℝ := fun k Z e m =>
    if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot δ Y e m K J k
      let W : (ℕ×ℕ) → ℂ := fun q =>
        parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
        parityOriginalHistoricalDyadicSmoothPsi434
          ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hL U E (2*V) (8*(Z:ℝ)) (8*k) buf a b hSmooth hSupport
      parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)
    else 0
  change ‖(∑k∈KS,∑Z∈ZS,∑e∈EF,∑m∈K,Src k Z e m) -
    (∑k∈KS,∑Z∈ZS,∑e∈EF,∑m∈K,Bal k Z e m)‖ ≤
    ∑k∈KS,∑Z∈ZS,∑e∈EF,∑m∈K,Err k Z e m
  rw [←Finset.sum_sub_distrib]
  apply norm_sum_le_of_le KS
  intro k hk
  rw [←Finset.sum_sub_distrib]
  apply norm_sum_le_of_le ZS
  intro Z hZ
  rw [←Finset.sum_sub_distrib]
  apply norm_sum_le_of_le EF
  intro e he
  rw [←Finset.sum_sub_distrib]
  apply norm_sum_le_of_le K
  intro m hm
  by_cases hK : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K
  · have heOdd : Odd e := (Finset.mem_filter.mp he).2
    have hCell := parity_original_true_psi_ungated_physical_cell_ball_error434_four
      d L U E V (Z:ℝ) hL band slot δ ξ rho alpha signed
      Y e m K J k heOdd hU hE hV (by exact_mod_cast (hZpos Z hZ))
      hm hDyad buf a b hSmooth hSupport hOne4 H T hT
    dsimp only at hCell
    simpa only [Src,Bal,Err,hK,ite_true,J] using hCell
  · simp [Src,Bal,Err,hK]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 14000000
/-- Actual TRUE original h=-2 smooth source 3D Fourier BALL with
only genuine η_eη_n-nonzero events kept BEFORE Fourier truncation.
This is source-exact but NOT automatically the B633 unrestricted
4.17 χ-correlator: a separate ghost comparison is required. -/
def parityOriginalActualTruePsiEtaActiveGlobalPhysicalBall434Four
    (d : ℕ) (L U E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ)
    (buf : ℝ → ℂ) (a b T : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → a≤t ∧ t≤b) : ℂ :=
  ∑k∈KS,∑Z∈ZS,
    ∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
      ∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          parityOriginalActualTruePsiEtaActiveFourierBall434Four
            d L U E V (Z:ℝ) hL band slot δ ξ rho alpha signed
            Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k
            buf a b T hSmooth hSupport
        else 0
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 14000000
/-- Genuine original full all-odd SOURCE complex sum minus its
ETA-ACTIVE-ONLY 3D Fourier ball has paid error supported strictly
on actual nonzero original ηeηn physical events, preserving all
signed k and both neighboring smooth ψ(Z) dyads. This removes
zero-η ghost contributions BEFORE Fourier inversion, rather than
making a false pointwise truncated-Fourier zero assertion. The
numerical global positive mass still requires a separate proof. -/
theorem parity_original_actual_true_psi_eta_active_global_physical_ball_error_le_mass434_four
    (d : ℕ) (L U E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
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
    ‖parityOriginalActualTruePsiGlobalPhysicalSource434Four
        d L E V hL band slot δ ξ rho alpha signed Y K KS ZS -
      parityOriginalActualTruePsiEtaActiveGlobalPhysicalBall434Four
        d L U E V hL band slot δ ξ rho alpha signed Y K KS ZS
        buf a b T hSmooth hSupport‖ ≤
    ∑k∈KS,∑Z∈ZS,
      ∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
        ∑m∈K,
          if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
            let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
              d L E V hL band slot δ Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k
            let W : (ℕ×ℕ) → ℂ := fun q =>
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
            let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
              L hL U E (2*V) (8*(Z:ℝ)) (8*k) buf a b hSmooth hSupport
            parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
              (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)
          else 0 := by
  classical
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let Src : ℤ → ℕ → ℕ → ℕ → ℂ := fun k Z e m =>
    if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      parityOriginalActualTruePsiPhysicalCell434Four
        d L E V (Z:ℝ) hL band slot δ ξ rho alpha signed Y e m K J k
    else 0
  let Bal : ℤ → ℕ → ℕ → ℕ → ℂ := fun k Z e m =>
    if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      parityOriginalActualTruePsiEtaActiveFourierBall434Four
        d L U E V (Z:ℝ) hL band slot δ ξ rho alpha signed Y e m K J k
        buf a b T hSmooth hSupport
    else 0
  let Err : ℤ → ℕ → ℕ → ℕ → ℝ := fun k Z e m =>
    if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
        d L E V hL band slot δ Y e m K J k
      let W : (ℕ×ℕ) → ℂ := fun q =>
        parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
        parityOriginalHistoricalDyadicSmoothPsi434
          ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hL U E (2*V) (8*(Z:ℝ)) (8*k) buf a b hSmooth hSupport
      parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)
    else 0
  change ‖(∑k∈KS,∑Z∈ZS,∑e∈EF,∑m∈K,Src k Z e m) -
    (∑k∈KS,∑Z∈ZS,∑e∈EF,∑m∈K,Bal k Z e m)‖ ≤
    ∑k∈KS,∑Z∈ZS,∑e∈EF,∑m∈K,Err k Z e m
  rw [←Finset.sum_sub_distrib]
  apply norm_sum_le_of_le KS
  intro k hk
  rw [←Finset.sum_sub_distrib]
  apply norm_sum_le_of_le ZS
  intro Z hZ
  rw [←Finset.sum_sub_distrib]
  apply norm_sum_le_of_le EF
  intro e he
  rw [←Finset.sum_sub_distrib]
  apply norm_sum_le_of_le K
  intro m hm
  by_cases hK : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K
  · have heOdd : Odd e := (Finset.mem_filter.mp he).2
    have hCell := parity_original_actual_true_psi_eta_active_cell_ball_error434_four
      d L U E V (Z:ℝ) hL band slot δ ξ rho alpha signed
      Y e m K J k heOdd hU hE hV (by exact_mod_cast (hZpos Z hZ))
      hm hDyad buf a b hSmooth hSupport hOne4 H T hT
    dsimp only at hCell
    simpa only [Src,Bal,Err,hK,ite_true,J] using hCell
  · simp [Src,Bal,Err,hK]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 12000000
/-- The ACTUAL original h=-2 B509 physical offdiagonal absolute
coefficient mass with only nonzero source η_eη_n physical events,
fully summed over all odd e,m and signed k in a proven |k|≤N window,
is controlled by (2N+1) times the REAL original unweighted positive
Cauchy diagonal. No e,m,n multiplicity, no χ cardinal loss, and no
invalid signed-subsum norm comparison. This is the genuine SOURCE
positive mass required by the correctly filtered 3D Fourier tail. -/
theorem parity_original_true_psi_eta_active_k_mass_le_diagonal434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (N : ℕ)
    (hKS : ∀k∈KS,k.natAbs≤N) :
    (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
      ∑m∈K,∑k∈KS,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑q∈parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
            d L E V hL band slot δ Y e m K
              (parityOriginalHistoricalFullNEnvelope434 V) k,
            ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
              d L band slot δ ξ rho alpha signed Y e q.2 m q.1‖
        else 0) ≤
      ((2*N+1:ℕ):ℝ) *
        parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
          d L band slot δ ξ rho K
          (parityOriginalHistoricalFullOddEEnvelope434 E)
          (parityOriginalHistoricalFullNEnvelope434 V) alpha signed Y := by
  classical
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let Sk (e m : ℕ) : Finset ℤ :=
    parityOriginalHistoricalNonzeroKSupport434Four e m K
  let Bk (e m : ℕ) : Finset ℤ :=
    (parityOriginalHistoricalKSupport434Four e m K).filter (fun k=>k.natAbs≤N)
  let S (e m : ℕ) (k : ℤ) : Finset (ℕ×ℕ) :=
    parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k
  let W (e m : ℕ) (q : ℕ×ℕ) : ℝ :=
    ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1‖
  let mass (e m : ℕ) (k : ℤ) : ℝ :=
    ∑q∈parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
      d L E V hL band slot δ Y e m K J k, W e m q
  let raw (e m : ℕ) (k : ℤ) : ℝ := ∑q∈S e m k,W e m q
  have hRawPos (e m : ℕ) (k : ℤ) : 0≤ raw e m k :=
    Finset.sum_nonneg (fun q hq => norm_nonneg _)
  have hMassLe (e m : ℕ) (k : ℤ) : mass e m k≤ raw e m k := by
    dsimp [mass,raw,S,parityOriginalActualTruePsiEtaActivePhysicalEvents434Four]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro q hq hnot
      exact norm_nonneg _
  have hK (e m : ℕ) :
      (∑k∈KS,if k∈Sk e m then mass e m k else 0) ≤
      ∑k∈Bk e m,raw e m k := by
    have hSub : (KS.filter (fun k => k∈Sk e m))⊆Bk e m := by
      intro k hk
      obtain ⟨hIn,hSk⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hSk).1,hKS k hIn⟩
    calc
      _ ≤ ∑k∈KS,if k∈Sk e m then raw e m k else 0 := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hkk : k∈Sk e m
        · simp only [hkk,ite_true]
          exact hMassLe e m k
        · simp only [hkk,ite_false,le_refl]
      _ = ∑k∈KS.filter (fun k => k∈Sk e m),raw e m k := by
        rw [Finset.sum_filter]
      _ ≤ ∑k∈Bk e m,raw e m k :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub
          (fun k hk hnot => hRawPos e m k)
  have hE (e : ℕ) (he : e∈EF) :
      (∑m∈K,∑k∈KS,if k∈Sk e m then mass e m k else 0) ≤
      ((2*N+1:ℕ):ℝ)*
        (∑n∈J,∑m∈K,
          ‖alpha m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
            d L band slot δ ξ rho signed Y e n m‖^2) := by
    calc
      _ ≤ ∑m∈K,∑k∈Bk e m,raw e m k :=
        Finset.sum_le_sum (fun m hm=>hK e m)
      _ ≤ ((2*N+1:ℕ):ℝ)*
        (∑n∈J,∑m∈K,
          ‖alpha m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
            d L band slot δ ξ rho signed Y e n m‖^2) := by
        exact parity_original_historical_ungated_bounded_k_physical_mass_le_diagonal434_four
          d L band slot δ ξ rho alpha signed Y e K J N
          (Finset.mem_filter.mp he).2
  unfold parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
  change (∑e∈EF,∑m∈K,∑k∈KS,if k∈Sk e m then mass e m k else 0) ≤
    ((2*N+1:ℕ):ℝ)*
      (∑e∈EF,∑n∈J,∑m∈K,
        ‖alpha m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m‖^2)
  calc
    _ ≤ ∑e∈EF,((2*N+1:ℕ):ℝ)*
      (∑n∈J,∑m∈K,
        ‖alpha m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m‖^2) :=
      Finset.sum_le_sum hE
    _ = _ := by rw [Finset.mul_sum]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 12000000
/-- The entire ACTUAL original h=-2 full odd-e B509 physical
η-ACTIVE positive coefficient mass over all true signed k and all
smooth ψ neighboring Z contributes at most TWO per physical z.
Coupled to native bounded-quotient k-degree, this is <=
  2(2N+1) × ONE real positive original Cauchy diagonal.
No #Z/#e/#m or character-count loss and no false restricted
complex-norm monotonicity. The statement explicitly requires the
real small k bound and powers-of-two source smooth Z carrier. -/
theorem parity_original_true_psi_eta_active_dyad_k_mass_le_diagonal434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ) (N : ℕ)
    (hKS : ∀k∈KS,k.natAbs≤N)
    (hPower : ∀Z∈ZS,∃j : ℕ,Z=(2:ℕ)^j) :
    (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
      ∑m∈K,∑k∈KS,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑Z∈ZS,
            let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
              d L E V hL band slot δ Y e m K
                (parityOriginalHistoricalFullNEnvelope434 V) k
            let W : (ℕ×ℕ) → ℂ := fun q =>
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
            parityOriginal3DPhysicalFiniteCoefficientMass434 S W
        else 0) ≤
      2*((2*N+1:ℕ):ℝ) *
        parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
          d L band slot δ ξ rho K
          (parityOriginalHistoricalFullOddEEnvelope434 E)
          (parityOriginalHistoricalFullNEnvelope434 V) alpha signed Y := by
  classical
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let Sk (e m : ℕ) := parityOriginalHistoricalNonzeroKSupport434Four e m K
  let S (e m : ℕ) (k : ℤ) :=
    parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
      d L E V hL band slot δ Y e m K J k
  let W (e m : ℕ) (q : ℕ×ℕ) : ℂ :=
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1
  let mass (e m : ℕ) (k : ℤ) :=
    parityOriginal3DPhysicalFiniteCoefficientMass434 (S e m k) (W e m)
  let massZ (e m : ℕ) (k : ℤ) (Z : ℕ) :=
    parityOriginal3DPhysicalFiniteCoefficientMass434 (S e m k)
      (fun q => W e m q*parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ)))
  have hOne (e m : ℕ) (k : ℤ) :
      (∑Z∈ZS,massZ e m k Z) ≤ 2*mass e m k := by
    dsimp only [massZ,mass]
    unfold parityOriginal3DPhysicalFiniteCoefficientMass434
    exact parity_original_true_psi_finite_physical_weighted_mass_le_two434
      (S e m k) (W e m)
      (fun q => parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2) ZS hPower
  have hMass := parity_original_true_psi_eta_active_k_mass_le_diagonal434_four
    d L E V hL band slot δ ξ rho alpha signed Y K KS N hKS
  have hTwo :
      (∑e∈EF,∑m∈K,∑k∈KS,
        if k∈Sk e m then ∑Z∈ZS,massZ e m k Z else 0) ≤
      2*(∑e∈EF,∑m∈K,∑k∈KS,
        if k∈Sk e m then mass e m k else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    by_cases hkk : k∈Sk e m
    · simp only [hkk,ite_true]
      exact hOne e m k
    · simp [hkk]
  dsimp only [massZ,mass,Sk,S,W] at hTwo
  change (∑e∈EF,∑m∈K,∑k∈KS,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑Z∈ZS,
            parityOriginal3DPhysicalFiniteCoefficientMass434
              (parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
                d L E V hL band slot δ Y e m K J k)
              (fun q => parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
               parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ)))
        else 0) ≤ 2*((2*N+1:ℕ):ℝ)*
          parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
            d L band slot δ ξ rho K EF J alpha signed Y
  calc
    _ ≤ 2*(∑e∈EF,∑m∈K,∑k∈KS,
      if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
        ∑q∈parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
          d L E V hL band slot δ Y e m K J k,
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho alpha signed Y e q.2 m q.1‖
      else 0) := by
        simpa only [parityOriginal3DPhysicalFiniteCoefficientMass434] using hTwo
    _ ≤ 2*((2*N+1:ℕ):ℝ)*
      parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
        d L band slot δ ξ rho K EF J alpha signed Y := by
        have hh := mul_le_mul_of_nonneg_left hMass (by norm_num : (0:ℝ)≤2)
        simpa only [mul_assoc] using hh
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 14000000
/-- The ACTUAL true source h=-2 B509 FULL (k,Z,e,m) 3D Fourier
truncation positive coefficient mass on η-ACTIVE physical pairs,
with smooth ψ(z/Z) and literal original H0/W1/ε/fine α, costs at
most 2×(2N+1) times original ungated positive Cauchy diagonal.
No #Z/#e/#m exponent and no arbitrary large-k events survive,
because the physical signed k set is explicitly short and only
η≠0 events are retained before truncation. This is the right
positive mass to multiply by a single real Schwartz H-moment. -/
theorem parity_original_actual_true_psi_eta_global_kZ_mass_le_diagonal434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ) (N : ℕ)
    (hKS : ∀k∈KS,k.natAbs≤N)
    (hPower : ∀Z∈ZS,∃j : ℕ,Z=(2:ℕ)^j) :
    (∑k∈KS,∑Z∈ZS,
      ∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
        ∑m∈K,
          if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
            let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
              d L E V hL band slot δ Y e m K
                (parityOriginalHistoricalFullNEnvelope434 V) k
            let W : (ℕ×ℕ) → ℂ := fun q =>
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
            parityOriginal3DPhysicalFiniteCoefficientMass434 S W
          else 0) ≤
      2*((2*N+1:ℕ):ℝ) *
        parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
          d L band slot δ ξ rho K
          (parityOriginalHistoricalFullOddEEnvelope434 E)
          (parityOriginalHistoricalFullNEnvelope434 V) alpha signed Y := by
  classical
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let mass : ℤ → ℕ → ℕ → ℕ → ℝ := fun k Z e m =>
    if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
        d L E V hL band slot δ Y e m K J k
      let W : (ℕ×ℕ) → ℂ := fun q =>
        parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
        parityOriginalHistoricalDyadicSmoothPsi434
          ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
      parityOriginal3DPhysicalFiniteCoefficientMass434 S W
    else 0
  have hPerm := parity_original_true_psi_finite_four_outer_comm434
    KS ZS EF K mass
  have hIte (e m : ℕ) (k : ℤ) :
      (∑Z∈ZS,mass k Z e m) =
      (if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
        ∑Z∈ZS,
          let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
            d L E V hL band slot δ Y e m K J k
          let W : (ℕ×ℕ) → ℂ := fun q =>
            parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
              d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
            parityOriginalHistoricalDyadicSmoothPsi434
              ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
          parityOriginal3DPhysicalFiniteCoefficientMass434 S W
      else 0) := by
    by_cases hk : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K
    · simp only [mass,hk,ite_true]
    · simp [mass,hk]
  have hBound := parity_original_true_psi_eta_active_dyad_k_mass_le_diagonal434_four
    d L E V hL band slot δ ξ rho alpha signed Y K KS ZS N hKS hPower
  change (∑k∈KS,∑Z∈ZS,∑e∈EF,∑m∈K,mass k Z e m) ≤ _
  calc
    _ = ∑e∈EF,∑m∈K,∑k∈KS,∑Z∈ZS,mass k Z e m := hPerm
    _ = ∑e∈EF,∑m∈K,∑k∈KS,
        (if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑Z∈ZS,
            let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
              d L E V hL band slot δ Y e m K J k
            let W : (ℕ×ℕ) → ℂ := fun q =>
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
            parityOriginal3DPhysicalFiniteCoefficientMass434 S W
        else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          apply Finset.sum_congr rfl
          intro m hm
          apply Finset.sum_congr rfl
          intro k hk
          exact hIte e m k
    _ ≤ _ := hBound
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 12000000
/-- The ACTUAL original h=-2 B509 physical offdiagonal absolute
coefficient mass over the entire ORIGINAL full-odd physical event source,
fully summed over all odd e,m and signed k in a proven |k|≤N window,
is controlled by (2N+1) times the REAL original unweighted positive
Cauchy diagonal. No e,m,n multiplicity, no χ cardinal loss, and no
invalid signed-subsum norm comparison. This is the genuine SOURCE positive mass for even zero-eta ghost terms. No complex signed subset inequality is used. -/
theorem parity_original_true_psi_full_k_mass_le_diagonal434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (N : ℕ)
    (hKS : ∀k∈KS,k.natAbs≤N) :
    (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
      ∑m∈K,∑k∈KS,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
            d L band slot δ Y e m K
              (parityOriginalHistoricalFullNEnvelope434 V) k,
            ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
              d L band slot δ ξ rho alpha signed Y e q.2 m q.1‖
        else 0) ≤
      ((2*N+1:ℕ):ℝ) *
        parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
          d L band slot δ ξ rho K
          (parityOriginalHistoricalFullOddEEnvelope434 E)
          (parityOriginalHistoricalFullNEnvelope434 V) alpha signed Y := by
  classical
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let Sk (e m : ℕ) : Finset ℤ :=
    parityOriginalHistoricalNonzeroKSupport434Four e m K
  let Bk (e m : ℕ) : Finset ℤ :=
    (parityOriginalHistoricalKSupport434Four e m K).filter (fun k=>k.natAbs≤N)
  let S (e m : ℕ) (k : ℤ) : Finset (ℕ×ℕ) :=
    parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k
  let W (e m : ℕ) (q : ℕ×ℕ) : ℝ :=
    ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1‖
  let mass (e m : ℕ) (k : ℤ) : ℝ :=
    ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k, W e m q
  let raw (e m : ℕ) (k : ℤ) : ℝ := ∑q∈S e m k,W e m q
  have hRawPos (e m : ℕ) (k : ℤ) : 0≤ raw e m k :=
    Finset.sum_nonneg (fun q hq => norm_nonneg _)
  have hMassLe (e m : ℕ) (k : ℤ) : mass e m k≤ raw e m k := by
    change raw e m k ≤ raw e m k
    exact le_refl _
  have hK (e m : ℕ) :
      (∑k∈KS,if k∈Sk e m then mass e m k else 0) ≤
      ∑k∈Bk e m,raw e m k := by
    have hSub : (KS.filter (fun k => k∈Sk e m))⊆Bk e m := by
      intro k hk
      obtain ⟨hIn,hSk⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hSk).1,hKS k hIn⟩
    calc
      _ ≤ ∑k∈KS,if k∈Sk e m then raw e m k else 0 := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hkk : k∈Sk e m
        · simp only [hkk,ite_true]
          exact hMassLe e m k
        · simp only [hkk,ite_false,le_refl]
      _ = ∑k∈KS.filter (fun k => k∈Sk e m),raw e m k := by
        rw [Finset.sum_filter]
      _ ≤ ∑k∈Bk e m,raw e m k :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub
          (fun k hk hnot => hRawPos e m k)
  have hE (e : ℕ) (he : e∈EF) :
      (∑m∈K,∑k∈KS,if k∈Sk e m then mass e m k else 0) ≤
      ((2*N+1:ℕ):ℝ)*
        (∑n∈J,∑m∈K,
          ‖alpha m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
            d L band slot δ ξ rho signed Y e n m‖^2) := by
    calc
      _ ≤ ∑m∈K,∑k∈Bk e m,raw e m k :=
        Finset.sum_le_sum (fun m hm=>hK e m)
      _ ≤ ((2*N+1:ℕ):ℝ)*
        (∑n∈J,∑m∈K,
          ‖alpha m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
            d L band slot δ ξ rho signed Y e n m‖^2) := by
        exact parity_original_historical_ungated_bounded_k_physical_mass_le_diagonal434_four
          d L band slot δ ξ rho alpha signed Y e K J N
          (Finset.mem_filter.mp he).2
  unfold parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
  change (∑e∈EF,∑m∈K,∑k∈KS,if k∈Sk e m then mass e m k else 0) ≤
    ((2*N+1:ℕ):ℝ)*
      (∑e∈EF,∑n∈J,∑m∈K,
        ‖alpha m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m‖^2)
  calc
    _ ≤ ∑e∈EF,((2*N+1:ℕ):ℝ)*
      (∑n∈J,∑m∈K,
        ‖alpha m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m‖^2) :=
      Finset.sum_le_sum hE
    _ = _ := by rw [Finset.mul_sum]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 12000000
/-- The entire ACTUAL original h=-2 full odd-e B509 physical
FULL original positive coefficient mass (including zero-η events) over all true signed k and all
smooth ψ neighboring Z contributes at most TWO per physical z.
Coupled to native bounded-quotient k-degree, this is <=
  2(2N+1) × ONE real positive original Cauchy diagonal.
No #Z/#e/#m or character-count loss and no false restricted
complex-norm monotonicity. The statement explicitly requires the
real small k bound and powers-of-two source smooth Z carrier. -/
theorem parity_original_true_psi_full_dyad_k_mass_le_diagonal434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ) (N : ℕ)
    (hKS : ∀k∈KS,k.natAbs≤N)
    (hPower : ∀Z∈ZS,∃j : ℕ,Z=(2:ℕ)^j) :
    (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
      ∑m∈K,∑k∈KS,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑Z∈ZS,
            let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
              d L band slot δ Y e m K
                (parityOriginalHistoricalFullNEnvelope434 V) k
            let W : (ℕ×ℕ) → ℂ := fun q =>
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
            parityOriginal3DPhysicalFiniteCoefficientMass434 S W
        else 0) ≤
      2*((2*N+1:ℕ):ℝ) *
        parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
          d L band slot δ ξ rho K
          (parityOriginalHistoricalFullOddEEnvelope434 E)
          (parityOriginalHistoricalFullNEnvelope434 V) alpha signed Y := by
  classical
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let Sk (e m : ℕ) := parityOriginalHistoricalNonzeroKSupport434Four e m K
  let S (e m : ℕ) (k : ℤ) :=
    parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k
  let W (e m : ℕ) (q : ℕ×ℕ) : ℂ :=
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1
  let mass (e m : ℕ) (k : ℤ) :=
    parityOriginal3DPhysicalFiniteCoefficientMass434 (S e m k) (W e m)
  let massZ (e m : ℕ) (k : ℤ) (Z : ℕ) :=
    parityOriginal3DPhysicalFiniteCoefficientMass434 (S e m k)
      (fun q => W e m q*parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ)))
  have hOne (e m : ℕ) (k : ℤ) :
      (∑Z∈ZS,massZ e m k Z) ≤ 2*mass e m k := by
    dsimp only [massZ,mass]
    unfold parityOriginal3DPhysicalFiniteCoefficientMass434
    exact parity_original_true_psi_finite_physical_weighted_mass_le_two434
      (S e m k) (W e m)
      (fun q => parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2) ZS hPower
  have hMass := parity_original_true_psi_full_k_mass_le_diagonal434_four
    d L E V hL band slot δ ξ rho alpha signed Y K KS N hKS
  have hTwo :
      (∑e∈EF,∑m∈K,∑k∈KS,
        if k∈Sk e m then ∑Z∈ZS,massZ e m k Z else 0) ≤
      2*(∑e∈EF,∑m∈K,∑k∈KS,
        if k∈Sk e m then mass e m k else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    by_cases hkk : k∈Sk e m
    · simp only [hkk,ite_true]
      exact hOne e m k
    · simp [hkk]
  dsimp only [massZ,mass,Sk,S,W] at hTwo
  change (∑e∈EF,∑m∈K,∑k∈KS,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑Z∈ZS,
            parityOriginal3DPhysicalFiniteCoefficientMass434
              (parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
                d L band slot δ Y e m K J k)
              (fun q => parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
               parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ)))
        else 0) ≤ 2*((2*N+1:ℕ):ℝ)*
          parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
            d L band slot δ ξ rho K EF J alpha signed Y
  calc
    _ ≤ 2*(∑e∈EF,∑m∈K,∑k∈KS,
      if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
        ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot δ Y e m K J k,
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho alpha signed Y e q.2 m q.1‖
      else 0) := by
        simpa only [parityOriginal3DPhysicalFiniteCoefficientMass434] using hTwo
    _ ≤ 2*((2*N+1:ℕ):ℝ)*
      parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
        d L band slot δ ξ rho K EF J alpha signed Y := by
        have hh := mul_le_mul_of_nonneg_left hMass (by norm_num : (0:ℝ)≤2)
        simpa only [mul_assoc] using hh
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 14000000
/-- The ACTUAL true source h=-2 B509 FULL (k,Z,e,m) 3D Fourier
truncation positive coefficient mass on FULL original physical pairs (including zero-η),
with smooth ψ(z/Z) and literal original H0/W1/ε/fine α, costs at
most 2×(2N+1) times original ungated positive Cauchy diagonal.
No #Z/#e/#m exponent and no arbitrary large-k events survive,
because the physical signed k set is explicitly short and only
the full true original source physical carrier is retained before truncation. This is the right
positive mass to multiply by a single real Schwartz H-moment. -/
theorem parity_original_actual_true_psi_full_global_kZ_mass_le_diagonal434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ) (N : ℕ)
    (hKS : ∀k∈KS,k.natAbs≤N)
    (hPower : ∀Z∈ZS,∃j : ℕ,Z=(2:ℕ)^j) :
    (∑k∈KS,∑Z∈ZS,
      ∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
        ∑m∈K,
          if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
            let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
              d L band slot δ Y e m K
                (parityOriginalHistoricalFullNEnvelope434 V) k
            let W : (ℕ×ℕ) → ℂ := fun q =>
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
            parityOriginal3DPhysicalFiniteCoefficientMass434 S W
          else 0) ≤
      2*((2*N+1:ℕ):ℝ) *
        parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
          d L band slot δ ξ rho K
          (parityOriginalHistoricalFullOddEEnvelope434 E)
          (parityOriginalHistoricalFullNEnvelope434 V) alpha signed Y := by
  classical
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let mass : ℤ → ℕ → ℕ → ℕ → ℝ := fun k Z e m =>
    if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot δ Y e m K J k
      let W : (ℕ×ℕ) → ℂ := fun q =>
        parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
        parityOriginalHistoricalDyadicSmoothPsi434
          ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
      parityOriginal3DPhysicalFiniteCoefficientMass434 S W
    else 0
  have hPerm := parity_original_true_psi_finite_four_outer_comm434
    KS ZS EF K mass
  have hIte (e m : ℕ) (k : ℤ) :
      (∑Z∈ZS,mass k Z e m) =
      (if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
        ∑Z∈ZS,
          let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
            d L band slot δ Y e m K J k
          let W : (ℕ×ℕ) → ℂ := fun q =>
            parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
              d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
            parityOriginalHistoricalDyadicSmoothPsi434
              ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
          parityOriginal3DPhysicalFiniteCoefficientMass434 S W
      else 0) := by
    by_cases hk : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K
    · simp only [mass,hk,ite_true]
    · simp [mass,hk]
  have hBound := parity_original_true_psi_full_dyad_k_mass_le_diagonal434_four
    d L E V hL band slot δ ξ rho alpha signed Y K KS ZS N hKS hPower
  change (∑k∈KS,∑Z∈ZS,∑e∈EF,∑m∈K,mass k Z e m) ≤ _
  calc
    _ = ∑e∈EF,∑m∈K,∑k∈KS,∑Z∈ZS,mass k Z e m := hPerm
    _ = ∑e∈EF,∑m∈K,∑k∈KS,
        (if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑Z∈ZS,
            let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
              d L band slot δ Y e m K J k
            let W : (ℕ×ℕ) → ℂ := fun q =>
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(Z:ℝ))
            parityOriginal3DPhysicalFiniteCoefficientMass434 S W
        else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          apply Finset.sum_congr rfl
          intro m hm
          apply Finset.sum_congr rfl
          intro k hk
          exact hIte e m k
    _ ≤ _ := hBound
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 5000000
/-- The actual positive source Fourier ghost MASS of the complete
post-Cauchy Parity(4.10) original all-odd physical k×Z envelope.
This is an exact abbreviation of the already source-audited positive
sum: the true h=-2 H0/W1/epsilon atom, original smooth ψ(z/Z),
actual genuine 3D Parity(4.14) Schwartz finite moment and natural
(e,m,m',n,z) multiplicities. No η mask or roughness gate is added.
The new compact definition prevents repeated elaboration of the
entire dependent source sum in downstream quantitative algebra. -/
def parityOriginalActualTruePsiGlobalPositiveGhostMass434Four
    (d : ℕ) (L U E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → a≤t ∧ t≤b)
    (H : ℕ) (T : ℝ) : ℝ :=
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  ∑k∈KS,∑Z∈ZS,∑e∈EF,∑m∈K,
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
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 8500000
/-- Exact ORIGINAL ungated Cauchy k-fibre from (m',z,n) to its
natural physical (m',n) events. All e,n,m,m',z multiplicities,
source H0/P/Q and signed epsilon remain literal; `z` is a canonical
function of (e,m,m',n), not an independent multiplicity. -/
theorem parity_original_ungated_cauchy_k_physical_event_exact434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) (w : ℕ → ℕ → ℝ) :
    (∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
      ∑z∈parityOriginalHistoricalUngatedPhysicalValidZSupport434Four
        d L band slot delta Y e m mp J,
        ∑n∈(parityOriginalHistoricalCanonicalZNFibre434Four e m mp J z).filter
          (parityOriginalHistoricalUngatedPhysicalValidN434Four d L band slot delta Y e m mp),
          ((w e n:ℝ):ℂ)*
          parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot delta freq rho alpha signed Y e n m mp) =
    ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot delta Y e m K J k,
      ((w e q.2:ℝ):ℂ)*
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot delta freq rho alpha signed Y e q.2 m q.1 := by
  classical
  let F : ℕ → ℕ → ℂ := fun mp n =>
    ((w e n:ℝ):ℂ)*
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot delta freq rho alpha signed Y e n m mp
  have hMP (mp : ℕ) :
      (∑z∈parityOriginalHistoricalUngatedPhysicalValidZSupport434Four
        d L band slot delta Y e m mp J,
        ∑n∈(parityOriginalHistoricalCanonicalZNFibre434Four e m mp J z).filter
          (parityOriginalHistoricalUngatedPhysicalValidN434Four d L band slot delta Y e m mp),
          F mp n) =
      ∑n∈J.filter (parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot delta Y e m mp),F mp n := by
    have hZ := parity_original_historical_ungated_weighted_z_source_filter_exact434_four
      d L band slot delta freq rho alpha signed Y e m mp
      (fun n => ((w e n:ℝ):ℂ)) J
    have hN := parity_original_historical_ungated_weighted_N_source_filter_exact434_four
      d L band slot delta freq rho alpha signed Y e m mp
      (fun n => ((w e n:ℝ):ℂ)) J
    have hFibre := parity_original_historical_n_sum_eq_canonical_z_fibres434_four
      e m mp J (F mp)
    exact hZ.symm.trans (hFibre.symm.trans hN)
  calc
    _ = ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
        ∑n∈J.filter (parityOriginalHistoricalUngatedPhysicalValidN434Four
          d L band slot delta Y e m mp),F mp n := by
      apply Finset.sum_congr rfl
      intro mp hmp
      exact hMP mp
    _ = ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
       d L band slot delta Y e m K J k,F q.1 q.2 := by
      unfold parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      simp only [Finset.sum_filter]
      exact (Finset.sum_product
        (parityOriginalHistoricalKPrimeFibre434Four e m K k) J
        (fun q : ℕ×ℕ => if parityOriginalHistoricalUngatedPhysicalValidN434Four
          d L band slot delta Y e m q.1 q.2 then F q.1 q.2 else 0)).symm
    _ = _ := rfl
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 8500000
/-- The EXACT original natural full-odd post-Cauchy offdiagonal with
eta_e(e/E) eta_n(n/V) is the complete original k/(m',n) physical
source, before adding the true C-infinity psi partition or truncating
Fourier. No P-free-e mask survives positive Cauchy enlargement. -/
theorem parity_original_ungated_cauchy_od_eq_full_odd_physical_events434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K EF J : Finset ℕ) (alpha : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ)
    (hOdd : ∀e∈EF,Odd e) :
    parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
      d L band slot delta freq rho K EF J alpha signed Y w =
    ∑e∈EF,∑m∈K,
      ∑k∈parityOriginalHistoricalNonzeroKSupport434Four e m K,
        ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot delta Y e m K J k,
          ((w e q.2:ℝ):ℂ)*
          parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot delta freq rho alpha signed Y e q.2 m q.1 := by
  classical
  rw [parity_original_historical_ungated_weighted_full_odd_offdiag_k_z_exact434_four
    d L band slot delta freq rho K EF J alpha signed Y w hOdd]
  unfold parityOriginalHistoricalUngatedWeightedExtendedPhysicalKZ434Four
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro k hk
  exact parity_original_ungated_cauchy_k_physical_event_exact434_four
    d L band slot delta freq rho alpha signed Y e m K J k w
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 12000000
/-- The TRUE ORIGINAL unfiltered C∞ ψ physical Fourier BALL and the
η-ACTIVE-BEFORE-TRUNCATION Fourier BALL differ by at most TWO explicit
positive source coefficient-mass × genuine Schwartz Fourier tails.

This is a correct spectral ghost payment: physical η_e(e/E)η_n(n/V)
may vanish although the truncated complex Fourier inversion still
has a nonzero contribution. We do NOT infer norm monotonicity of
complex subsums, pointwise χ-vanishing, or source P-free-e.

The original natural full-odd e,n,m,m',z source, physical H0/W1,
actual signed ε, full k support, and all genuine C∞ dyadic ψ pieces
are preserved. This theorem quantifies every source input and
holds before invoking the specialized Parity(4.17) correlation saving. -/
theorem parity_original_actual_true_psi_zero_eta_spectral_ghost_two_paid434_four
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
    ‖Full-Active‖ ≤ FullMass+ActiveMass := by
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
  have hFull := parity_original_actual_true_psi_global_physical_ball_error_le_mass434_four
    d L U E V hL band slot delta freq rho alpha signed Y K KS ZS
    hU hE hV hDyad hZpos buf a b hSmooth hSupport hOne4 H T hT
  have hActive := parity_original_actual_true_psi_eta_active_global_physical_ball_error_le_mass434_four
    d L U E V hL band slot delta freq rho alpha signed Y K KS ZS
    hU hE hV hDyad hZpos buf a b hSmooth hSupport hOne4 H T hT
  dsimp only at hFull hActive ⊢
  change ‖Src-Full‖≤FullMass at hFull
  change ‖Src-Active‖≤ActiveMass at hActive
  change ‖Full-Active‖≤FullMass+ActiveMass
  have hAlgebra : Full-Active=(Src-Active)-(Src-Full) := by ring
  rw [hAlgebra]
  calc
    ‖(Src-Active)-(Src-Full)‖ ≤ ‖Src-Active‖+‖Src-Full‖ := norm_sub_le _ _
    _ ≤ ActiveMass+FullMass := add_le_add hActive hFull
    _ = FullMass+ActiveMass := add_comm _ _
end Green64Analytic.Parity
end
end
