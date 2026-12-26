module

public import Green64.Library.Sieve.Foundations.Part008
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part007

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part008` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Actual original source estimate with precision fixed before both fine parameters. -/
theorem parity_eventually_B633_actual_literal_raw_harmonic_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck Cpsi : ℝ) (Kpsi : ℕ → ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck)
    (hCpsi : 0 ≤ Cpsi) (hKpsi : ∀ j, 0 ≤ Kpsi j) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma : ℝ),
          |rho| ≤ L^Cfreq → |xi1| ≤ L^Cfreq → |xi2| ≤ L^Cfreq →
          |xi3| ≤ L^Cfreq → |sigma| ≤ L^Cfreq →
        ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine → (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (tw : Bool) (psi : ℝ → ℂ), ContDiff ℝ ∞ psi →
          (∀ t : ℝ, psi t ≠ 0 → (1/64 : ℝ) ≤ t ∧ t ≤ 64) →
          sourceLogDerivativeBudget Cpsi Kpsi L (fun u => psi (Real.exp u)) →
        let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
          (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
          (2*(8*k).natAbs) chi 0 0
        let Ecore := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
        let Gcore := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
        ‖(Z : ℂ)*parityRawHarmonicPhysicalAggregate434 L hFamily J (-xi3) Z k
          (b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L))
          1 (parityDyadicLimit434 L) Ecore Gcore (-(rho+xi3)) (-rho) tw 0
          (fun t => (t : ℂ)*psi t) (fun _ _ => 1)‖ ≤ Z*L^(-target) := by
  let KH : ℕ → ℝ := sourceNormalizedLogDerivativeConstants 64 Kpsi
  have hKH : ∀ j, 0 ≤ KH j :=
    source_normalized_log_derivative_constants_nonneg 64 Kpsi (by norm_num) hKpsi
  obtain ⟨m,D,HH,Cq,Cxi,J,hmJ,hm,hD,hHH,hH⟩ :=
    parity_eventually_actual_harmonic_physical_saving434
      (target+2) Cfreq Ck Cpsi Kpsi (by linarith) hCk hCpsi hKpsi
  obtain ⟨B,S,hSB,hMain⟩ :=
    parity_eventually_B633_actual_rank_main_saving_common_precision434_four jQ m
      (target+2) Cpsi (Cpsi+1) Cfreq CZ Ck (Cq : ℝ) (Cxi : ℝ) KH
      hCpsi hKH (by linarith) hCZ hCk
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hMain := hMain beta gamma hbeta hgamma
  have hSpos : 0 < S := by
    nlinarith [show (0 : ℝ) ≤ (B : ℝ) from Nat.cast_nonneg B]
  have hRest := parity_eventually_actual_harmonic_outer_Z_rank_error434
    J S beta gamma CZ Ck (Cq : ℝ) (Cxi : ℝ) Cpsi (KH 0) (target+2)
    hSpos hbeta hgamma hCZ (hKH 0)
  filter_upwards [hH S beta gamma CZ hSpos hbeta hgamma hCZ,hMain,hRest,
    eventually_ge_atTop (3 : ℝ)] with L hHL hML hRL hL3
  dsimp only at hHL
  obtain ⟨hL1,hQp,hQc,hh,hh2,hxi,hxic,hFamily0,hHsave⟩ := hHL
  refine ⟨hFamily0,hML.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
    chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
    prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  dsimp only
  let Q : ℕ := Nat.ceil (4*L^(D+1))
  let h : ℝ := Real.log 2/((Nat.ceil (4*L^HH) : ℕ) : ℝ)
  let xi : ℝ := L^(-(Cxi : ℝ))
  let psiH : ℝ → ℂ := fun t => (t : ℂ)*psi t
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let Ecore := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let Gcore := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let positions := b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L)
  let H := parityHarmonicPhysical434 L hFamily J m hmJ Q h xi (-xi3) Z Ck k
    (parityDyadicDepth434 L) Ecore Gcore (-(rho+xi3)) (-rho) tw 0 psiH
  let R := parityActualHarmonicRawPositiveFibreSum434 L hFamily J m hmJ Q h xi (-xi3) Z k
    positions 1 (parityDyadicLimit434 L) Ecore Gcore (-(rho+xi3)) (-rho) tw 0 psiH
  let Main := parityActualWeightedRankMainFamily434 L hFamily J m hmJ Q h xi
    rho xi3 Ck Z k Ecore Gcore tw psiH
  have hLp : 0 < L := by linarith
  have hZ : 0 < Z :=
    (mul_pos (Real.exp_pos L) (Real.rpow_pos_of_pos hLp (-CZ))).trans_le hZlo
  have hh1 : h ≤ 1 := by change h+h ≤ 1 at hh2;change 0 < h at hh;nlinarith
  have hQbound : (Q : ℝ) ≤ L^(Cq : ℝ) := by
    simpa only [Real.rpow_natCast] using hQc
  have hXibound : xi⁻¹ ≤ L^(Cxi : ℝ) := by
    simpa only [Real.rpow_natCast] using hxic
  have hkReal : |(k : ℝ)| ≤ L^Ck := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hkBound
  have hSmoothH : ContDiff ℝ ∞ psiH := Complex.ofRealCLM.contDiff.mul hSmooth
  have hSupportH : ∀ t : ℝ, psiH t ≠ 0 → (1/64 : ℝ) ≤ t ∧ t ≤ 64 := by
    intro t ht
    apply hSupport t
    intro hz
    exact ht (by simp only [psiH,hz,mul_zero])
  have hRegH : sourceLogDerivativeBudget Cpsi KH L (fun u => psiH (Real.exp u)) :=
    source_actual_normalized_log_derivative_budget 64 Cpsi L Kpsi psi
      (by norm_num) hCpsi hKpsi hL1.le hSmooth hSupport hReg
  have hPsiH : ∀ t : ℝ, ‖psiH t‖ ≤ KH 0*L^Cpsi := by
    intro t
    by_cases ht : psiH t = 0
    · rw [ht,norm_zero]
      exact mul_nonneg (hKH 0) (Real.rpow_nonneg hLp.le _)
    · have htp : 0 < t := by linarith [(hSupportH t ht).1]
      simpa only [iteratedDeriv_zero,Nat.cast_zero,zero_add,mul_one,Real.exp_log htp]
        using hRegH 0 (Real.log t)
  have hHsmall : ‖(Z : ℂ)*H‖ ≤ Z*L^(-(target+2)) :=
    hHsave hFamily psi hSmooth hSupport hReg xi3 hxi3 k hk hkBound
      prime lFine uFine hFineLow 20 (sourceOriginalLiteralDepth 20 L) (by norm_num)
      band slot delta freq (Finset.Icc a b) (2*(8*k).natAbs) chi 0 0
      xi1 xi2 rho sigma tw Z hZlo hZhi
  have hMsmall : ‖(Z : ℂ)*Main‖ ≤ Z*L^(-(target+2)) :=
    (hML.2.2 hFamily Z hZlo hZhi J m hmJ (le_refl m) h xi hh hh1 hxi
      band hband slot delta freq k hk hkBound chi rho xi1 xi2 xi3 sigma
      prime lFine uFine a b hFineLow hl hu hub Q hQbound hXibound tw
      hrho hxi1 hxi2 hxi3 hsigma psiH hSmoothH hSupportH hRegH).2
  have hError : ‖(Z : ℂ)*(H-R-Main)‖ ≤ Z*L^(-(target+2)) :=
    hRL.2.2 prime lFine uFine hFineLow 20 (sourceOriginalLiteralDepth 20 L)
      (by norm_num) band slot delta freq (Finset.Icc a b) (2*(8*k).natAbs) chi 0 0
      xi1 xi2 rho sigma hFamily m hmJ Q h xi xi3 Z k hh hxi hZlo hZhi
      hkReal hQbound hXibound tw psiH hSupportH hPsiH
  have hRawSmall : ‖(Z : ℂ)*R‖ ≤ Z*L^(-target) := by
    have hPower : L^2*L^(-(target+2)) = L^(-target) := by
      calc
        _ = L^((2 : ℕ) : ℝ)*L^(-(target+2)) := by rw [Real.rpow_natCast]
        _ = L^(((2 : ℕ) : ℝ)+(-(target+2))) := (Real.rpow_add hLp _ _).symm
        _ = L^(-target) := by congr 1 <;> norm_num <;> ring
    calc
      _ = ‖(Z : ℂ)*H-(Z : ℂ)*Main-(Z : ℂ)*(H-R-Main)‖ := by congr 1;ring
      _ ≤ ‖(Z : ℂ)*H-(Z : ℂ)*Main‖+‖(Z : ℂ)*(H-R-Main)‖ := norm_sub_le _ _
      _ ≤ (‖(Z : ℂ)*H‖+‖(Z : ℂ)*Main‖)+‖(Z : ℂ)*(H-R-Main)‖ :=
        add_le_add (norm_sub_le _ _) (le_refl _)
      _ ≤ (Z*L^(-(target+2))+Z*L^(-(target+2)))+Z*L^(-(target+2)) :=
        add_le_add (add_le_add hHsmall hMsmall) hError
      _ = Z*(3*L^(-(target+2))) := by ring
      _ ≤ Z*(L^2*L^(-(target+2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by nlinarith : (3 : ℝ) ≤ L^2)
            (Real.rpow_nonneg hLp.le _)) hZ.le
      _ = Z*L^(-target) := by rw [hPower]
  have hRawEq : R =
      parityRawHarmonicPhysicalAggregate434 L hFamily J (-xi3) Z k
        positions 1 (parityDyadicLimit434 L) Ecore Gcore (-(rho+xi3)) (-rho) tw 0
        psiH (fun _ _ => 1) := by
    simpa only [R,parityActualEndpointWeightedRawPositiveFibreSum434,
      parityActualHarmonicRawPositiveFibreSum434,one_mul] using
      parity_raw_endpoint_weight_physical_aggregate434 L hL1 hFamily J m hmJ Q h xi (-xi3) Z k
        positions 1 (parityDyadicLimit434 L) Ecore Gcore (-(rho+xi3)) (-rho) tw 0
        psiH (fun _ _ => 1)
  rw [hRawEq] at hRawSmall
  exact hRawSmall
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Actual original source estimate with precision fixed before both fine parameters. -/
theorem parity_eventually_actual_capped_physical_B521_source_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck Cpsi : ℝ) (Kpsi : ℕ → ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck)
    (hCpsi : 0 ≤ Cpsi) (hKpsi : ∀ j, 0 ≤ Kpsi j) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma : ℝ),
          |rho| ≤ L^Cfreq → |xi1| ≤ L^Cfreq → |xi2| ≤ L^Cfreq →
          |xi3| ≤ L^Cfreq → |sigma| ≤ L^Cfreq →
        ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine → (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (tw : Bool) (psi : ℝ → ℂ), ContDiff ℝ ∞ psi →
          (∀ t : ℝ, psi t ≠ 0 → (1/64 : ℝ) ≤ t ∧ t ≤ 64) →
          sourceLogDerivativeBudget Cpsi Kpsi L (fun u => psi (Real.exp u)) →
        let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
          (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
          (2*(8*k).natAbs) chi 0 0
        let Ecore := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
        let Gcore := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
        let positions := b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L)
        let N := parityPositiveNaturalPositions434 positions
        let physical := parityRawHarmonicPhysicalAggregate434 L hFamily J (-xi3) Z k
          positions 1 (parityDyadicLimit434 L) Ecore Gcore (-(rho+xi3)) (-rho) tw 0
          (fun t => (t : ℂ)*psi t) (parityOriginalPhysicalPairPcap434 L)
        let original := sourceNativeGatedChannel N (sourceOriginalPAllActualBands 20 L)
          (sourceActualSortedPPartSupport 20 L ⌊Real.exp (L/44)⌋₊)
          Ecore Gcore k (rho+xi3) (-rho)
          (fun n => if ((n : ℤ)+2*k).toNat∈N then
            (Z : ℂ)⁻¹*psi ((n : ℝ)/Z) else 0) tw tw
        ‖(Z : ℂ)*(physical-original)‖ ≤ Z*L^(-target) ∧
        ‖(Z : ℂ)*original‖ ≤ Z*L^(-target) := by
  let KH : ℕ → ℝ := sourceNormalizedLogDerivativeConstants 64 Kpsi
  have hKH : ∀ j, 0 ≤ KH j :=
    source_normalized_log_derivative_constants_nonneg 64 Kpsi (by norm_num) hKpsi
  obtain ⟨J,B,S,hSB,hRaw⟩ :=
    parity_eventually_B633_actual_literal_raw_harmonic_saving_common_precision434_four jQ (target+1)
      Cfreq CZ Ck Cpsi Kpsi (by linarith) hCZ hCk
      hCpsi hKpsi
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hRaw := hRaw beta gamma hbeta hgamma
  have hSpos : 0 < S := by
    nlinarith [show (0 : ℝ) ≤ (B : ℝ) from Nat.cast_nonneg B]
  have hTail := parity_eventually_actual_literal_raw_cap_outer_Z_saving434
    J S beta gamma CZ Ck Cpsi (KH 0) (target+1)
    hSpos hbeta hgamma hCZ (hKH 0)
  have hRest := parity_eventually_actual_physical_raw_stripping434
    J S beta gamma CZ Ck Cpsi (KH 0) (target+1)
    hSpos hbeta hgamma hCZ (hKH 0)
  have hQuot := parity_eventually_actual_normalized_raw_quotient_cap_loss434
    S beta gamma CZ Ck Cpsi (target+1) Kpsi
    hSpos hbeta hgamma hCZ hCpsi hKpsi
  filter_upwards [hRaw,hTail,hRest,hQuot,eventually_ge_atTop (3 : ℝ)]
    with L hRawL hTailL hRestL hQuotL hL3
  refine ⟨hRawL.1,hRawL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
    chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
    prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  dsimp only
  let psiH : ℝ → ℂ := fun t => (t : ℂ)*psi t
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let E := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let G := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let positions := b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L)
  let N := parityPositiveNaturalPositions434 positions
  let P := parityRawHarmonicPhysicalAggregate434 L hFamily J (-xi3) Z k
    positions 1 (parityDyadicLimit434 L) E G (-(rho+xi3)) (-rho) tw 0 psiH (fun _ _ => 1)
  let Pc := parityRawHarmonicPhysicalAggregate434 L hFamily J (-xi3) Z k
    positions 1 (parityDyadicLimit434 L) E G (-(rho+xi3)) (-rho) tw 0 psiH
    (parityOriginalPhysicalPairPcap434 L)
  let T := parityRawHarmonicPhysicalAggregate434 L hFamily J (-xi3) Z k
    positions 1 (parityDyadicLimit434 L) E G (-(rho+xi3)) (-rho) tw 0 psiH
    (fun n np => 1-parityOriginalPhysicalPairPcap434 L n np)
  let U := parityRawStrippedHarmonic434 L hFamily rho xi3 Z k N E G tw psiH (fun _ _ => 1)
  let C := parityRawStrippedHarmonic434 L hFamily rho xi3 Z k N E G tw psiH
    (parityOriginalPhysicalPairPcap434 L)
  let Src := sourceNativeGatedChannel N (sourceOriginalPAllActualBands 20 L)
    (sourceActualSortedPPartSupport 20 L ⌊Real.exp (L/44)⌋₊)
    E G k (rho+xi3) (-rho)
    (fun n => if ((n : ℤ)+2*k).toNat∈N then
      (Z : ℂ)⁻¹*psi ((n : ℝ)/Z) else 0) tw tw
  have hLp : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hZ : 0 < Z := (mul_pos (Real.exp_pos L)
    (Real.rpow_pos_of_pos hLp (-CZ))).trans_le hZlo
  have hSupportH : ∀ t : ℝ, psiH t ≠ 0 → (1/64 : ℝ) ≤ t ∧ t ≤ 64 := by
    intro t ht
    apply hSupport t
    intro hz
    exact ht (by simp only [psiH,hz,mul_zero])
  have hRegH : sourceLogDerivativeBudget Cpsi KH L
      (fun u => psiH (Real.exp u)) :=
    source_actual_normalized_log_derivative_budget 64 Cpsi L Kpsi psi
      (by norm_num) hCpsi hKpsi hL1.le hSmooth hSupport hReg
  have hSup : ∀ t : ℝ, ‖psiH t‖ ≤ KH 0 * L^Cpsi :=
    parity_original_log_budget_sup434 L Cpsi KH psiH hLp (hKH 0) hSupportH hRegH
  have hkReal : |(k : ℝ)| ≤ L^Ck := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hkBound
  have hNpos : ∀ n ∈ N, 0 < n := by
    intro n hn
    exact ((parity_positive_natural_positions_mem434 _ n).mp hn).1
  have hRawSmall : ‖(Z : ℂ)*P‖ ≤ Z*L^(-(target+1)) :=
    hRawL.2.2 hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
      chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
      prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  have hTailSmall : ‖(Z : ℂ)*T‖ ≤ Z*L^(-(target+1)) := by
    have hTmp := hTailL.2.2 prime lFine uFine hFineLow
      20 (sourceOriginalLiteralDepth 20 L) (by norm_num) band slot delta freq
      (Finset.Icc a b) (2*(8*k).natAbs) chi 0 0
      xi1 xi2 rho sigma hFamily 0 (Nat.zero_le J) 1 1 1 xi3
      Z k hZlo hZhi hkReal 1 (parityDyadicLimit434 L) tw psiH
      (fun t ht => (hSupportH t ht)) hSup positions
    rw [parity_raw_endpoint_weight_physical_aggregate434 L hL1 hFamily
      J 0 (Nat.zero_le J) 1 1 1 (-xi3) Z k positions
      1 (parityDyadicLimit434 L) E G (-(rho+xi3)) (-rho) tw 0 psiH
      (fun n np => 1-parityOriginalPhysicalPairPcap434 L n np)] at hTmp
    exact hTmp
  have hRestPair := hRestL.2.2 prime lFine uFine hFineLow
      20 (sourceOriginalLiteralDepth 20 L) (by norm_num) band slot delta freq
      (Finset.Icc a b) (2*(8*k).natAbs) chi 0 0
      xi1 xi2 rho sigma hFamily xi3 Z k hZlo hZhi hkBound tw psiH
      (fun t ht => Set.mem_Icc.mpr (hSupportH t ht)) hSup
  have hRestSmall : ‖(Z : ℂ)*(P-U)‖ ≤ Z*L^(-(target+1)) := hRestPair.2
  have hQuotPair := hQuotL.2.2 prime lFine uFine hFineLow
      20 (sourceOriginalLiteralDepth 20 L) (by norm_num) band slot delta freq
      (Finset.Icc a b) (2*(8*k).natAbs) chi 0 0
      xi1 xi2 rho sigma hFamily xi3 Z k hZlo hZhi hkReal
      tw psi hSmooth hSupport hReg positions
  have hQuotSmall : ‖(Z : ℂ)*(U-C)‖ ≤ Z*L^(-(target+1)) := hQuotPair.2
  have hPhysicalCap : Pc=P-T :=
    parity_raw_physical_pcap_difference434 L hFamily J (-xi3) Z k positions
      1 (parityDyadicLimit434 L) E G (-(rho+xi3)) (-rho) tw 0 psiH
  have hTailDiff : ‖(Z : ℂ)*(Pc-P)‖ ≤ Z*L^(-(target+1)) := by
    have heq : Pc-P = -T := by rw [hPhysicalCap]; ring
    rw [heq,mul_neg,norm_neg]
    exact hTailSmall
  have hSource : C=Src :=
    parity_raw_stripped_original_B521_normalized434
      L hL1 hFamily rho xi3 Z hZ k hk N hNpos E G tw psi hSupport
  have hPower : L*L^(-(target+1)) = L^(-target) := by
    calc
      _ = L^(1+(-(target+1))) := by
        simpa only [Real.rpow_one] using (Real.rpow_add hLp (1 : ℝ) (-(target+1))).symm
      _ = L^(-target) := by congr 1; ring
  have hBudget : 3*(Z*L^(-(target+1))) ≤ Z*L^(-target) := by
    calc
      _ = Z*(3*L^(-(target+1))) := by ring
      _ ≤ Z*(L*L^(-(target+1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hL3 (Real.rpow_nonneg hLp.le _)) hZ.le
      _ = Z*L^(-target) := by rw [hPower]
  have hBridge : ‖(Z : ℂ)*(Pc-C)‖ ≤ Z*L^(-target) := by
    have heq : Pc-C = (Pc-P)+(P-U)+(U-C) := by ring
    rw [heq,mul_add,mul_add]
    have hTrip := (norm_add_le ((Z : ℂ)*(Pc-P)+(Z : ℂ)*(P-U)) ((Z : ℂ)*(U-C)))
    have hDuo := (norm_add_le ((Z : ℂ)*(Pc-P)) ((Z : ℂ)*(P-U)))
    have hBound : ‖(Z : ℂ)*(Pc-P)+(Z : ℂ)*(P-U)+(Z : ℂ)*(U-C)‖ ≤
        3*(Z*L^(-(target+1))) := by
      calc
        _ ≤ ‖(Z : ℂ)*(Pc-P)+(Z : ℂ)*(P-U)‖+‖(Z : ℂ)*(U-C)‖ := hTrip
        _ ≤ (‖(Z : ℂ)*(Pc-P)‖+‖(Z : ℂ)*(P-U)‖)+‖(Z : ℂ)*(U-C)‖ :=
          add_le_add_left hDuo _
        _ ≤ 3*(Z*L^(-(target+1))) := by linarith
    exact hBound.trans hBudget
  have hSourceSmall : ‖(Z : ℂ)*C‖ ≤ Z*L^(-target) := by
    have heq : C = P-(P-U)-(U-C) := by ring
    rw [heq,mul_sub,mul_sub]
    have hTrip := norm_sub_le ((Z : ℂ)*P-(Z : ℂ)*(P-U)) ((Z : ℂ)*(U-C))
    have hDuo := norm_sub_le ((Z : ℂ)*P) ((Z : ℂ)*(P-U))
    have hBound : ‖(Z : ℂ)*P-(Z : ℂ)*(P-U)-(Z : ℂ)*(U-C)‖ ≤
        3*(Z*L^(-(target+1))) := by
      calc
        _ ≤ ‖(Z : ℂ)*P-(Z : ℂ)*(P-U)‖+‖(Z : ℂ)*(U-C)‖ := hTrip
        _ ≤ (‖(Z : ℂ)*P‖+‖(Z : ℂ)*(P-U)‖)+‖(Z : ℂ)*(U-C)‖ :=
          add_le_add_left hDuo _
        _ ≤ 3*(Z*L^(-(target+1))) := by linarith
    exact hBound.trans hBudget
  change ‖(Z : ℂ)*(Pc-Src)‖ ≤ Z*L^(-target) ∧
    ‖(Z : ℂ)*Src‖ ≤ Z*L^(-target)
  rw [←hSource]
  exact ⟨hBridge,hSourceSmall⟩
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Actual original source estimate with precision fixed before both fine parameters. -/
theorem parity_eventually_actual_capped_physical_B521_full_interval_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck Cpsi : ℝ) (Kpsi : ℕ → ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck)
    (hCpsi : 0 ≤ Cpsi) (hKpsi : ∀ j, 0 ≤ Kpsi j) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma : ℝ),
          |rho| ≤ L^Cfreq → |xi1| ≤ L^Cfreq → |xi2| ≤ L^Cfreq →
          |xi3| ≤ L^Cfreq → |sigma| ≤ L^Cfreq →
        ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine → (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (tw : Bool) (psi : ℝ → ℂ), ContDiff ℝ ∞ psi →
          (∀ t : ℝ, psi t ≠ 0 → (1/64 : ℝ) ≤ t ∧ t ≤ 64) →
          sourceLogDerivativeBudget Cpsi Kpsi L (fun u => psi (Real.exp u)) →
        let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
          (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
          (2*(8*k).natAbs) chi 0 0
        let Ecore := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
        let Gcore := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
        let positions := b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L)
        let physical := parityRawHarmonicPhysicalAggregate434 L hFamily J (-xi3) Z k
          positions 1 (parityDyadicLimit434 L) Ecore Gcore (-(rho+xi3)) (-rho) tw 0
          (fun t => (t : ℂ)*psi t) (parityOriginalPhysicalPairPcap434 L)
        let original := sourceNativeGatedChannel (Finset.Icc 1 ⌊64*Z⌋₊)
          (sourceOriginalPAllActualBands 20 L)
          (sourceActualSortedPPartSupport 20 L ⌊Real.exp (L/44)⌋₊)
          Ecore Gcore k (rho+xi3) (-rho)
          (fun n => psi ((n : ℝ)/Z)) tw tw
        ‖(Z : ℂ)*physical-original‖ ≤ Z*L^(-target) ∧
        ‖original‖ ≤ Z*L^(-target) := by
  obtain ⟨J,B,S,hSB,hBridge⟩ :=
    parity_eventually_actual_capped_physical_B521_source_saving_common_precision434_four jQ target
      Cfreq CZ Ck Cpsi Kpsi hTarget hCZ hCk hCpsi hKpsi
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hBridge := hBridge beta gamma hbeta hgamma
  have hNorm := parity_eventually_raw_original_B521_outer_Z434 CZ Ck hCZ
  filter_upwards [hBridge,hNorm] with L hBridgeL hNormL
  refine ⟨hBridgeL.1,hBridgeL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
    chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
    prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  dsimp only
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let E := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let G := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let positions := b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L)
  let N := parityPositiveNaturalPositions434 positions
  let P := parityRawHarmonicPhysicalAggregate434 L hFamily J (-xi3) Z k
    positions 1 (parityDyadicLimit434 L) E G (-(rho+xi3)) (-rho) tw 0
    (fun t => (t : ℂ)*psi t) (parityOriginalPhysicalPairPcap434 L)
  let SrcN := sourceNativeGatedChannel N (sourceOriginalPAllActualBands 20 L)
    (sourceActualSortedPPartSupport 20 L ⌊Real.exp (L/44)⌋₊)
    E G k (rho+xi3) (-rho)
    (fun n => if ((n : ℤ)+2*k).toNat∈N then
      (Z : ℂ)⁻¹*psi ((n : ℝ)/Z) else 0) tw tw
  let SrcFull := sourceNativeGatedChannel (Finset.Icc 1 ⌊64*Z⌋₊)
    (sourceOriginalPAllActualBands 20 L)
    (sourceActualSortedPPartSupport 20 L ⌊Real.exp (L/44)⌋₊)
    E G k (rho+xi3) (-rho) (fun n => psi ((n : ℝ)/Z)) tw tw
  have hL1 : 1 < L := hNormL.1
  have hLp : 0 < L := by linarith
  have hZ : 0 < Z := (mul_pos (Real.exp_pos L)
    (Real.rpow_pos_of_pos hLp (-CZ))).trans_le hZlo
  have hNpos : ∀ n ∈ N, 0 < n := by
    intro n hn
    exact ((parity_positive_natural_positions_mem434 _ n).mp hn).1
  have hStripped :
    parityRawStrippedHarmonic434 L hFamily rho xi3 Z k N E G tw
      (fun t => (t : ℂ)*psi t) (parityOriginalPhysicalPairPcap434 L) = SrcN :=
    parity_raw_stripped_original_B521_normalized434
      L hL1 hFamily rho xi3 Z hZ k hk N hNpos E G tw psi hSupport
  have hOldNorm := hNormL.2 hFamily J rho xi3 Z hZlo hZhi k hk hkBound E G tw psi hSupport
  have hSrcEq : (Z : ℂ)*SrcN = SrcFull := by
    rw [←hStripped]
    exact hOldNorm
  have hPair := hBridgeL.2.2 hFamily Z hZlo hZhi band hband slot delta freq
    k hk hkBound chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
    prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  change ‖(Z : ℂ)*(P-SrcN)‖ ≤ Z*L^(-target) ∧
    ‖(Z : ℂ)*SrcN‖ ≤ Z*L^(-target) at hPair
  change ‖(Z : ℂ)*P-SrcFull‖ ≤ Z*L^(-target) ∧
    ‖SrcFull‖ ≤ Z*L^(-target)
  constructor
  · calc
      _ = ‖(Z : ℂ)*(P-SrcN)‖ := by rw [←hSrcEq]; congr 1; ring
      _ ≤ Z*L^(-target) := hPair.1
  · rw [←hSrcEq]
    exact hPair.2
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Actual original source estimate with precision fixed before both fine parameters. -/
theorem parity_eventually_B633_original_ungated_eq417_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck Cpsi : ℝ) (Kpsi : ℕ → ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck)
    (hCpsi : 0 ≤ Cpsi) (hKpsi : ∀ j, 0 ≤ Kpsi j) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma : ℝ),
          |rho| ≤ L^Cfreq → |xi1| ≤ L^Cfreq → |xi2| ≤ L^Cfreq →
          |xi3| ≤ L^Cfreq → |sigma| ≤ L^Cfreq →
        ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine → (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (tw : Bool) (psi : ℝ → ℂ), ContDiff ℝ ∞ psi →
          (∀ t : ℝ, psi t ≠ 0 → (1/64 : ℝ) ≤ t ∧ t ≤ 64) →
          sourceLogDerivativeBudget Cpsi Kpsi L (fun u => psi (Real.exp u)) →
        let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
          (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
          (2*(8*k).natAbs) chi 0 0
        let Ecore := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
        let Gcore := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
        let positions := b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L)
        let original := parityOriginalEq417Ungated434 L rho xi3 Z k
          (Finset.Icc 1 ⌊64*Z⌋₊) Ecore Gcore tw psi
        ‖original‖ ≤ Z*L^(-target) := by
  obtain ⟨J,B,S,hSB,hCapped⟩ :=
    parity_eventually_actual_capped_physical_B521_full_interval_saving_common_precision434_four
      jQ (target+1) Cfreq CZ Ck Cpsi Kpsi
      (by linarith) hCZ hCk hCpsi hKpsi
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hCapped := hCapped beta gamma hbeta hgamma
  have hSpos : 0 < S := by
    nlinarith [show (0 : ℝ) ≤ (B : ℝ) from Nat.cast_nonneg B]
  have hQuot := parity_eventually_actual_normalized_raw_quotient_cap_loss434
    S beta gamma CZ Ck Cpsi (target+1) Kpsi
    hSpos hbeta hgamma hCZ hCpsi hKpsi
  have hSource := parity_eventually_raw_original_B521_outer_Z434 CZ Ck hCZ
  have hUngated := parity_eventually_raw_original_ungated_eq417434 CZ Ck hCZ
  filter_upwards [hCapped,hQuot,hSource,hUngated,eventually_ge_atTop (2 : ℝ)]
    with L hCappedL hQuotL hSourceL hUngatedL hL2
  refine ⟨hCappedL.1,hCappedL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
    chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
    prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  dsimp only
  let psiH : ℝ → ℂ := fun t => (t : ℂ)*psi t
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let E := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let G := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let positions := b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L)
  let N := parityPositiveNaturalPositions434 positions
  let U := parityRawStrippedHarmonic434 L hFamily rho xi3 Z k N E G tw psiH (fun _ _ => 1)
  let C := parityRawStrippedHarmonic434 L hFamily rho xi3 Z k N E G tw psiH
    (parityOriginalPhysicalPairPcap434 L)
  let SrcC := sourceNativeGatedChannel (Finset.Icc 1 ⌊64*Z⌋₊)
    (sourceOriginalPAllActualBands 20 L)
    (sourceActualSortedPPartSupport 20 L ⌊Real.exp (L/44)⌋₊)
    E G k (rho+xi3) (-rho) (fun n => psi ((n : ℝ)/Z)) tw tw
  let SrcU := parityOriginalEq417Ungated434 L rho xi3 Z k
    (Finset.Icc 1 ⌊64*Z⌋₊) E G tw psi
  have hLp : 0 < L := by linarith
  have hZ : 0 < Z := (mul_pos (Real.exp_pos L)
    (Real.rpow_pos_of_pos hLp (-CZ))).trans_le hZlo
  have hkReal : |(k : ℝ)| ≤ L^Ck := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hkBound
  have hCappedSmall : ‖SrcC‖ ≤ Z*L^(-(target+1)) :=
    (hCappedL.2.2 hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
      chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
      prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg).2
  have hQuotPair := hQuotL.2.2 prime lFine uFine hFineLow
    20 (sourceOriginalLiteralDepth 20 L) (by norm_num) band slot delta freq
    (Finset.Icc a b) (2*(8*k).natAbs) chi 0 0
    xi1 xi2 rho sigma hFamily xi3 Z k hZlo hZhi hkReal
    tw psi hSmooth hSupport hReg positions
  have hQuotSmall : ‖(Z : ℂ)*(U-C)‖ ≤ Z*L^(-(target+1)) := hQuotPair.2
  have hCappedEq : (Z : ℂ)*C = SrcC :=
    hSourceL.2 hFamily J rho xi3 Z hZlo hZhi k hk hkBound E G tw psi hSupport
  have hUngatedEq : (Z : ℂ)*U = SrcU :=
    hUngatedL.2 hFamily J rho xi3 Z hZlo hZhi k hk hkBound E G tw psi hSupport
  have hCappedZ : ‖(Z : ℂ)*C‖ ≤ Z*L^(-(target+1)) := by
    rw [hCappedEq]
    exact hCappedSmall
  have hPower : L*L^(-(target+1)) = L^(-target) := by
    calc
      _ = L^(1+(-(target+1))) := by
        simpa only [Real.rpow_one] using (Real.rpow_add hLp (1 : ℝ) (-(target+1))).symm
      _ = L^(-target) := by congr 1; ring
  change ‖SrcU‖ ≤ Z*L^(-target)
  rw [←hUngatedEq]
  have hSplit : U = C+(U-C) := by ring
  rw [hSplit,mul_add]
  calc
    _ ≤ ‖(Z : ℂ)*C‖+‖(Z : ℂ)*(U-C)‖ := norm_add_le _ _
    _ ≤ Z*L^(-(target+1))+Z*L^(-(target+1)) := add_le_add hCappedZ hQuotSmall
    _ = Z*(2*L^(-(target+1))) := by ring
    _ ≤ Z*(L*L^(-(target+1))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hL2 (Real.rpow_nonneg hLp.le _)) hZ.le
    _ = Z*L^(-target) := by rw [hPower]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Actual original source estimate with precision fixed before both fine parameters. -/
theorem parity_eventually_B633_original_Parity417_direct_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck Cpsi : ℝ) (Kpsi : ℕ → ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck)
    (hCpsi : 0 ≤ Cpsi) (hKpsi : ∀ j, 0 ≤ Kpsi j) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma : ℝ),
          |rho| ≤ L^Cfreq → |xi1| ≤ L^Cfreq → |xi2| ≤ L^Cfreq →
          |xi3| ≤ L^Cfreq → |sigma| ≤ L^Cfreq →
        ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine → (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (tw : Bool) (psi : ℝ → ℂ), ContDiff ℝ ∞ psi →
          (∀ t : ℝ, psi t ≠ 0 → (1/64 : ℝ) ≤ t ∧ t ≤ 64) →
          sourceLogDerivativeBudget Cpsi Kpsi L (fun u => psi (Real.exp u)) →
        let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
          (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
          (2*(8*k).natAbs) chi 0 0
        let Fparity := b633ParityFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
        let Gcore := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
        let original := parityOriginalEq417WithFirstCore434 L rho xi3 Z k
          (Finset.Icc 1 ⌊64*Z⌋₊) Fparity Gcore tw psi
        ‖original‖ ≤ Z*L^(-target) := by
  obtain ⟨J,B,S,hSB,hOld⟩ :=
    parity_eventually_B633_original_ungated_eq417_saving_common_precision434_four jQ target
      Cfreq CZ Ck Cpsi Kpsi hTarget hCZ hCk hCpsi hKpsi
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hOld := hOld beta gamma hbeta hgamma
  filter_upwards [hOld] with L hOldL
  refine ⟨hOldL.1,hOldL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
    chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
    prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  dsimp only
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let E := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let Fparity := b633ParityFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let G := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let SrcE := parityOriginalEq417Ungated434 L rho xi3 Z k
    (Finset.Icc 1 ⌊64*Z⌋₊) E G tw psi
  let SrcF := parityOriginalEq417WithFirstCore434 L rho xi3 Z k
    (Finset.Icc 1 ⌊64*Z⌋₊) Fparity G tw psi
  have hBound : ‖SrcE‖ ≤ Z*L^(-target) :=
    hOldL.2.2 hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
      chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
      prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  have hIdentity : SrcE = SrcF :=
    parity_original_eq417_literal_first_core434 L rho xi3 Z xi2 sigma k
      (Finset.Icc 1 ⌊64*Z⌋₊) F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi
      G tw psi
  change ‖SrcF‖ ≤ Z*L^(-target)
  rw [←hIdentity]
  exact hBound
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Actual original source estimate with precision fixed before both fine parameters. -/
theorem parity_eventually_actual_original_Parity417_physical_cofactor_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck Cpsi : ℝ) (Kpsi : ℕ → ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck)
    (hCpsi : 0 ≤ Cpsi) (hKpsi : ∀ j, 0 ≤ Kpsi j) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma : ℝ),
          |rho| ≤ L^Cfreq → |xi1| ≤ L^Cfreq → |xi2| ≤ L^Cfreq →
          |xi3| ≤ L^Cfreq → |sigma| ≤ L^Cfreq →
        ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine → (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (tw : Bool) (psi : ℝ → ℂ), ContDiff ℝ ∞ psi →
          (∀ t : ℝ, psi t ≠ 0 → (1/64 : ℝ) ≤ t ∧ t ≤ 64) →
          sourceLogDerivativeBudget Cpsi Kpsi L (fun u => psi (Real.exp u)) →
        let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
          (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
          (2*(8*k).natAbs) chi 0 0
        let original := parityOriginalEq417PhysicalCofactors434 L rho xi1 xi2 xi3 sigma Z k
          (Finset.Icc 1 ⌊64*Z⌋₊) F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi tw psi
        ‖original‖ ≤ Z*L^(-target) := by
  obtain ⟨J,B,S,hSB,hDirect⟩ :=
    parity_eventually_B633_original_Parity417_direct_saving_common_precision434_four jQ target
      Cfreq CZ Ck Cpsi Kpsi hTarget hCZ hCk hCpsi hKpsi
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hDirect := hDirect beta gamma hbeta hgamma
  have hSpos : 0 < S := by
    nlinarith [show (0 : ℝ) ≤ (B : ℝ) from Nat.cast_nonneg B]
  have hRough := parity_actual_fine_K_restricted_rough434 S beta gamma
    hSpos hbeta hgamma
  filter_upwards [hDirect,hRough,eventually_ge_atTop (1 : ℝ)]
    with L hDirectL hRoughL hL
  refine ⟨hDirectL.1,hDirectL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
    chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
    prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  dsimp only
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let First := b633ParityFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let Second := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let N := Finset.Icc 1 ⌊64*Z⌋₊
  let SumPhysical := parityOriginalEq417PhysicalCofactors434 L rho xi1 xi2 xi3 sigma Z k N
    F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi tw psi
  let SumDirect := parityOriginalEq417WithFirstCore434 L rho xi3 Z k N First Second tw psi
  have hFullGroup := parity_original_actual_full_P_prime_rough_cap434 L hL
  have hp : ∀ g p, p ∈ sourceOriginalPAllActualBands 20 L g → p.Prime :=
    fun g p h => (hFullGroup g p h).1
  have hW : ∀ g p, p ∈ sourceOriginalPAllActualBands 20 L g →
      (p:ℝ) ≤ Real.exp (Real.sqrt L) :=
    fun g p h => (hFullGroup g p h).2
  have hRough' : ∀ m, F.alpha m ≠ 0 →
      sourceD20Rough (Real.exp (Real.sqrt L)) m := by
    intro m hm
    exact hRoughL prime lFine uFine hl hFineLow (Finset.Icc a b) m hm
  have hN : ∀ z∈N,0<z := by
    intro z hz
    exact (Finset.mem_Icc.mp hz).1
  have hEq : SumPhysical = SumDirect :=
    parity_original_eq417_physical_cofactors_exact434 L rho xi1 xi2 xi3 sigma Z k N hN
      F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi tw psi
      (Real.exp (Real.sqrt L)) hp hW hRough'
  have hSaving : ‖SumDirect‖ ≤ Z*L^(-target) :=
    hDirectL.2.2 hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
      chi rho xi1 xi2 xi3 sigma hrho hxi1 hxi2 hxi3 hsigma
      prime lFine uFine a b hFineLow hl hu hub tw psi hSmooth hSupport hReg
  change ‖SumPhysical‖ ≤ Z*L^(-target)
  rw [hEq]
  exact hSaving
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
/-- At every actual logarithmic signed shift k and sufficiently large L,
the genuine W=exp(sqrt L) roughness forces the original cofactor m to be
a unit modulo Q=2|k|. No source unit hypothesis is assumed. -/
theorem parity_eventually_actual_rough_shift_unit434_four (Ck : ℝ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      ∀ (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
      ∀ (m : ℕ), sourceD20Rough (Real.exp (Real.sqrt L)) m →
        IsUnit (m : ZMod (2*k.natAbs)) := by
  filter_upwards [b638_eventually_poly_exp434 2 Ck (1/2) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hPoly hL
  refine ⟨hL,?_⟩
  intro k hk hkBound m hm
  have hq : 0 < 2*k.natAbs := by
    have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    omega
  have hPoly' : 2*L^Ck ≤ Real.exp (Real.sqrt L) := by
    simpa only [Real.sqrt_eq_rpow] using hPoly
  have hqW : ((2*k.natAbs : ℕ) : ℝ) ≤ Real.exp (Real.sqrt L) := by
    calc
      _ = 2*(k.natAbs : ℝ) := by push_cast; ring
      _ ≤ 2*L^Ck := mul_le_mul_of_nonneg_left hkBound (by norm_num)
      _ ≤ Real.exp (Real.sqrt L) := hPoly'
  exact parity_actual_rough_modulus_unit434 _ m _ hm hq hqW
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
/-- On the ACTUAL original b629 K-restricted prime/proxy coefficient,
the true Parity (2.5) modulus Q=2|k| unit property follows automatically
for every nonzero α(m), not supplied as an extra hypothesis. Holds for
all signed logarithmic k and every retained K interval and prime toggle. -/
theorem parity_eventually_actual_fine_alpha_shift_unit434_four
    (S beta gamma Ck : ℝ)
    (hS : 0 < S) (hbeta : 0 < beta) (hgamma : 0 < gamma) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      ∀ (prime : Bool) (l u : ℕ), 2 ≤ l →
        Real.exp (beta*L) ≤ (l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k ≠ 0 →
        (k.natAbs : ℝ) ≤ L^Ck →
      ∀ (m : ℕ),
        restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u) m ≠ 0 →
        IsUnit (m : ZMod (2*k.natAbs)) := by
  filter_upwards [parity_actual_fine_K_restricted_rough434 S beta gamma hS hbeta hgamma,
    parity_eventually_actual_rough_shift_unit434_four Ck] with L hRough hUnit
  refine ⟨hUnit.1,?_⟩
  intro prime l u hl hlow K k hk hkBound m hm
  exact hUnit.2 k hk hkBound m (hRough prime l u hl hlow K m hm)
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
/-- Every actual long-prime/fine proxy coefficient is odd and a unit
modulo 2|k| whenever nonzero, uniformly for every original operator
interval K and signed logarithmic k. This derives BOTH Parity (2.5) gates. -/
theorem parity_eventually_actual_fine_alpha_odd_and_unit434_four
    (S beta gamma Ck : ℝ)
    (hS : 0 < S) (hbeta : 0 < beta) (hgamma : 0 < gamma) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      ∀ (prime : Bool) (l u : ℕ), 2 ≤ l →
        Real.exp (beta*L) ≤ (l : ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k ≠ 0 →
        (k.natAbs : ℝ) ≤ L^Ck →
      ∀ (m : ℕ),
        restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u) m ≠ 0 →
        Odd m ∧ IsUnit (m : ZMod (2*k.natAbs)) := by
  filter_upwards [parity_actual_fine_K_restricted_rough434 S beta gamma hS hbeta hgamma,
    parity_eventually_actual_fine_alpha_shift_unit434_four S beta gamma Ck hS hbeta hgamma]
    with L hRough hUnit
  refine ⟨hUnit.1,?_⟩
  intro prime l u hl hlow K k hk hkBound m hm
  have hR : sourceD20Rough (Real.exp (Real.sqrt L)) m :=
    hRough prime l u hl hlow K m hm
  exact ⟨parity_original_rough_cofactor_odd434 _ m
    (parity_rough_cutoff_at_least_two434 L hUnit.1) hR,
    hUnit.2 prime l u hl hlow K k hk hkBound m hm⟩
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000
/-- GENUINE actual b629 alpha support discharges all original odd/unit
hypotheses for the h=-2 Parity (2.3)-(2.7) finite-cofactor Fourier mask.
The amplitudes and pair index set remain arbitrary and the exact source
character mask is used. This does NOT assume a character-sum estimate. -/
theorem parity_eventually_actual_fine_integer_pair_mask_fourier434_four
    (S beta gamma Ck : ℝ)
    (hS : 0 < S) (hbeta : 0 < beta) (hgamma : 0 < gamma) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      ∀ (prime : Bool) (l u : ℕ), 2 ≤ l →
        Real.exp (beta*L) ≤ (l : ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k ≠ 0 →
        (k.natAbs : ℝ) ≤ L^Ck →
      ∀ {I : Type} [DecidableEq I] (T : Finset I)
        (m mp : I → ℕ),
        (∀ i ∈ T,
          restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u) (m i) ≠ 0 ∧
          restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u) (mp i) ≠ 0) →
      ∀ (A : I → ℂ),
      (∑ i ∈ T, A i *
        (if k ∣ ((mp i : ℕ) : ℤ)-((m i : ℕ) : ℤ) ∧
          Odd ((((mp i : ℕ) : ℤ)-((m i : ℕ) : ℤ))/k)
          then (1 : ℂ) else 0)) =
      ∑ chi : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs chi *
        (∑ i ∈ T, A i * chi ((mp i : ℕ) : ZMod (2*k.natAbs)) *
          star (chi ((m i : ℕ) : ZMod (2*k.natAbs)))) := by
  filter_upwards [parity_eventually_actual_fine_alpha_odd_and_unit434_four
    S beta gamma Ck hS hbeta hgamma] with L hInput
  refine ⟨hInput.1,?_⟩
  intro prime l u hl hlow K k hk hkBound I instI T m mp hNonzero A
  have hmOdd : ∀ i ∈ T, Odd ((m i : ℕ) : ℤ) := by
    intro i hi
    have h := (hInput.2 prime l u hl hlow K k hk hkBound (m i) (hNonzero i hi).1).1
    exact_mod_cast h
  have hmpOdd : ∀ i ∈ T, Odd ((mp i : ℕ) : ℤ) := by
    intro i hi
    have h := (hInput.2 prime l u hl hlow K k hk hkBound (mp i) (hNonzero i hi).2).1
    exact_mod_cast h
  have hmUnit : ∀ i ∈ T,
      IsUnit (((m i : ℕ) : ℤ) : ZMod (2*k.natAbs)) := by
    intro i hi
    have h := (hInput.2 prime l u hl hlow K k hk hkBound (m i) (hNonzero i hi).1).2
    simpa using h
  simpa only [Int.cast_natCast] using
    (parity_signed_k_finite_integer_pair_fourier_expansion434_four k hk T
      (fun i => ((m i : ℕ) : ℤ)) (fun i => ((mp i : ℕ) : ℤ))
      hmOdd hmpOdd hmUnit A)
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
/-- In the original h=-2 source with odd e and two odd rough cofactors,
any derived integer Cauchy shift k must be even. This is a genuine unit
compatibility condition, not a parity approximation to the ratio mask. -/
theorem parity_original_shift_even_of_odd_bilinear434_four
    (e m mp : ℕ) (he : Odd e) (hm : Odd m) (hp : Odd mp)
    (k : ℤ) (hshift : (mp : ℤ)-(m : ℤ)=(e : ℤ)*k) : Even k := by
  have heI : Odd (e : ℤ) := by exact_mod_cast he
  have hmI : Odd (m : ℤ) := by exact_mod_cast hm
  have hpI : Odd (mp : ℤ) := by exact_mod_cast hp
  have hdiff : Even ((mp : ℤ)-(m : ℤ)) := hpI.sub_odd hmI
  have hprod : Even ((e : ℤ)*k) := by rw [←hshift]; exact hdiff
  by_contra hn
  have hkOdd : Odd k := Int.not_even_iff_odd.mp hn
  have hOddProd : Odd ((e : ℤ)*k) := heI.mul hkOdd
  rcases hprod with ⟨a,ha⟩
  rcases hOddProd with ⟨b,hb⟩
  omega
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
/-- Literal odd e = (mp-m)/k, NOT a substituted odd-quotient gate.
This is the original Parity (2.2) shift equation for signed k. -/
theorem parity_original_shift_quotient_eq_e434_four
    (e m mp : ℕ) (k : ℤ) (hk : k ≠ 0)
    (hshift : (mp : ℤ)-(m : ℤ)=(e : ℤ)*k) :
    (((mp : ℤ)-(m : ℤ))/k)=(e : ℤ) := by
  rw [hshift]
  rw [mul_comm]
  exact Int.mul_ediv_cancel_left (e : ℤ) hk
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
/-- On the exact original Parity h=-2 Cauchy pair with m'-m=e*k and
original odd e,m,m', the entire original character Fourier projector
is IDENTICALLY ONE. The m-unit condition is derived from actual W-rough
support plus q=2|k|<=W; no mask cancellation or assumed E theorem. -/
theorem parity_original_bilinear_shift_mask_fourier_one434_four
    (e m mp : ℕ) (he : Odd e) (hm : Odd m) (hp : Odd mp)
    (k : ℤ) (hk : k ≠ 0)
    (hshift : (mp : ℤ)-(m : ℤ)=(e : ℤ)*k)
    (W : ℝ) (hrough : sourceD20Rough W m)
    (hq : ((2*k.natAbs : ℕ) : ℝ) ≤ W) :
    Even k ∧
      (∑ chi : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs chi *
        chi (mp : ZMod (2*k.natAbs)) * star (chi (m : ZMod (2*k.natAbs))))=1 := by
  have hEven := parity_original_shift_even_of_odd_bilinear434_four e m mp he hm hp k hshift
  have hunit : IsUnit (m : ZMod (2*k.natAbs)) :=
    parity_actual_rough_modulus_unit434 W m _ hrough
      (by have hpos := Int.natAbs_pos.mpr hk; omega) hq
  have heI : Odd (e : ℤ) := by exact_mod_cast he
  have hmI : Odd (m : ℤ) := by exact_mod_cast hm
  have hpI : Odd (mp : ℤ) := by exact_mod_cast hp
  have hdiv : k ∣ (mp : ℤ)-(m : ℤ) := by
    refine ⟨(e : ℤ),?_⟩
    rw [hshift]
    ring
  have hquot : Odd (((mp : ℤ)-(m : ℤ))/k) := by
    rw [parity_original_shift_quotient_eq_e434_four e m mp k hk hshift]
    exact heI
  have hunitI : IsUnit ((m : ℤ) : ZMod (2*k.natAbs)) := by
    simpa only [Int.cast_natCast] using hunit
  have hFour := parity_signed_k_original_integer_fourier_expansion434_four
    k hk (m : ℤ) (mp : ℤ) hmI hpI hunitI
  have hOne : (if k ∣ (mp : ℤ)-(m : ℤ) ∧
      Odd (((mp : ℤ)-(m : ℤ))/k) then (1 : ℂ) else 0)=1 := by
    simp [hdiv,hquot]
  have heq := hFour.symm.trans hOne
  refine ⟨hEven,?_⟩
  simpa only [Int.cast_natCast] using heq
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
/-- FULL FORWARD SOURCE BRIDGE: the two original positive Cauchy bilinear
equations with odd e and distinct odd rough m,m' DERIVE an actual signed
nonzero k, both original shifts, determinant, and the exact full Parity(2.6)
character projector value 1, whenever roughness makes Q=2|k| admissible.
No integrality, parity of k, unit modulus or Fourier gate is assumed. -/
theorem parity_original_bilinear_forward_fourier_mask_one434_four
    (e m mp n v vp : ℕ)
    (he : Odd e) (hv : Odd v) (hvp : Odd vp) (hm : Odd m) (hp : Odd mp)
    (h1 : m*n=4*(e*v)+1) (h2 : mp*n=4*(e*vp)+1)
    (hmneq : m ≠ mp) :
    ∃ k : ℤ, k ≠ 0 ∧
      ((mp : ℤ)-(m : ℤ))=(e : ℤ)*(8*k) ∧
      ((vp : ℤ)-(v : ℤ))=2*k*(n : ℤ) ∧
      ((m : ℤ)*(vp : ℤ)-(mp : ℤ)*(v : ℤ))=2*k ∧
      ∀ (W : ℝ), sourceD20Rough W m →
        ((2*(8*k).natAbs : ℕ) : ℝ) ≤ W →
        Even (8*k) ∧
          (∑ chi : DirichletCharacter ℂ (2*(8*k).natAbs),
            parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
            chi (mp : ZMod (2*(8*k).natAbs)) *
            star (chi (m : ZMod (2*(8*k).natAbs))))=1 := by
  obtain ⟨k,hk,hshift,hv',hdet⟩ :=
    parity_shift_two_original_forward_bilinear434_four e m mp n v vp he hv hvp h1 h2 hmneq
  refine ⟨k,hk,hshift,hv',hdet,?_⟩
  intro W hrough hq
  exact parity_original_bilinear_shift_mask_fourier_one434_four
    e m mp he hm hp (8*k) (mul_ne_zero (by norm_num) hk) hshift W hrough hq
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
/-- Native actual b629 Cauchy input: two nonzero fine coefficients and the
original odd-e bilinear equations produce a genuine nonzero signed k and
both determinant identities. If the derived k lies in the original
polynomial shift range, the full original Parity Fourier mask (2.6) is one
and k is even. Oddness, roughness and m-unit are DERIVED from actual
fine alpha; no extra SOURCE gate or E4.1 bound is assumed here. -/
theorem parity_eventually_actual_fine_bilinear_fourier_mask_one434_four
    (S beta gamma Ck : ℝ)
    (hS : 0 < S) (hbeta : 0 < beta) (hgamma : 0 < gamma) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      ∀ (prime : Bool) (l u : ℕ), 2 ≤ l →
        Real.exp (beta*L) ≤ (l : ℝ) →
      ∀ (K : Finset ℕ) (m mp n e v vp : ℕ),
        restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u) m ≠ 0 →
        restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u) mp ≠ 0 →
        Odd e → Odd v → Odd vp → m*n=4*(e*v)+1 → mp*n=4*(e*vp)+1 → m ≠ mp →
      ∃ k : ℤ, k ≠ 0 ∧
        ((mp : ℤ)-(m : ℤ))=(e : ℤ)*(8*k) ∧
        ((vp : ℤ)-(v : ℤ))=2*k*(n : ℤ) ∧
        ((m : ℤ)*(vp : ℤ)-(mp : ℤ)*(v : ℤ))=2*k ∧
        ((k.natAbs : ℝ) ≤ L^Ck →
          Even (8*k) ∧
          (∑ chi : DirichletCharacter ℂ (2*(8*k).natAbs),
            parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
            chi (mp : ZMod (2*(8*k).natAbs)) *
            star (chi (m : ZMod (2*(8*k).natAbs))))=1) := by
  filter_upwards [parity_actual_fine_K_restricted_rough434 S beta gamma hS hbeta hgamma,
    b638_eventually_poly_exp434 16 Ck (1/2) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hRough hPoly hL
  refine ⟨hL,?_⟩
  intro prime l u hl hlow K m mp n e v vp hm hmp he hv hvp h1 h2 hmneq
  have hRoughM := hRough prime l u hl hlow K m hm
  have hRoughMp := hRough prime l u hl hlow K mp hmp
  have hW : (2 : ℝ) ≤ Real.exp (Real.sqrt L) :=
    parity_rough_cutoff_at_least_two434 L hL
  have hmOdd : Odd m := parity_original_rough_cofactor_odd434 _ m hW hRoughM
  have hmpOdd : Odd mp := parity_original_rough_cofactor_odd434 _ mp hW hRoughMp
  obtain ⟨k,hk,hshift,hv',hdet,hMask⟩ :=
    parity_original_bilinear_forward_fourier_mask_one434_four
      e m mp n v vp he hv hvp hmOdd hmpOdd h1 h2 hmneq
  refine ⟨k,hk,hshift,hv',hdet,?_⟩
  intro hkBound
  have hPoly' : 16*L^Ck ≤ Real.exp (Real.sqrt L) := by
    simpa only [Real.sqrt_eq_rpow] using hPoly
  have h8 : (8*k).natAbs = 8*k.natAbs := by rw [Int.natAbs_mul]; rfl
  have hq : ((2*(8*k).natAbs : ℕ) : ℝ) ≤ Real.exp (Real.sqrt L) := by
    rw [h8]
    calc
      _ = 16*(k.natAbs : ℝ) := by push_cast; ring
      _ ≤ 16*L^Ck := mul_le_mul_of_nonneg_left hkBound (by norm_num)
      _ ≤ Real.exp (Real.sqrt L) := hPoly'
  exact hMask (Real.exp (Real.sqrt L)) hRoughM hq
end Green64Analytic.Parity
end
end
