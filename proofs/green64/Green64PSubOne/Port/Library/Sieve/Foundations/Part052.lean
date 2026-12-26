module

public import Green64.Library.Sieve.Foundations.Part052
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part051

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part052` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Common precision for the original source expression; all local source hypotheses are retained. -/
theorem parity_eventually_original_signed_b629_every_quarter_cut_anylog_common_precision434_four
    (jQ : ℕ) (goal target C0 beta betaP bstar K0 A R : ℝ)
    (hbetaP : 0<betaP)
    (hbstar : 2*betaP≤bstar)
    (hBeta : beta≤2*bstar)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : goal+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (gamma : ℝ), 0 < gamma →
      ∀ᶠ L : ℝ in atTop, (3:ℝ)^16≤L ∧ 128≤L ∧ 24≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hL : 128≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (a b c e Y : ℕ)
          (ha : Real.exp (2*bstar*L)≤(a:ℝ))
          (hc : Real.exp (2*bstar*L)≤(c:ℝ))
          (hab : b≤2*a) (hExpB : (b:ℝ)≤Real.exp (2*L))
          (scale : ℕ×ℕ),
          scale ∈ (parityOriginalActualTypeIIDyadicPairScales434
              (parityOriginalTypeIIPhysicalPairs434Four
                (Finset.Icc a b) (Finset.Icc c e) Y)).filter
              (parityOriginalTypeIIQuarterProductGate434Four L) →
          ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
          ∀ (slot : Fin 20) (prime : Bool)
            (betaCoeff : ℕ → ℂ) (signed : Bool),
            (∀n∈Finset.Icc (max c scale.2) (min e (2*scale.2-1)),
              ‖betaCoeff n‖≤1) →
          let d := sourceOriginalLiteralDepth 20 L
          let K := Finset.Icc (max a scale.1) (min b (2*scale.1-1))
          let Jcut := Finset.Icc (max c scale.2) (min e (2*scale.2-1))
          let alpha := restrictSequence K
            (b629ActualFineAlpha434 prime L S gamma (max a scale.1) (min b (2*scale.1-1)))
          let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 1
          let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 0
          let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
          let Csource := 1+54*(2+Cphys+24*C1)
          let M_H := ∫s : ℝ, ‖s‖^H *
            ‖(𝓕 (parityOriginalLogCutoff434
              (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
          ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
              d L Psi K Jcut alpha betaCoeff signed 0 ⌊2*Real.exp L⌋₊‖ ≤
            (4+Csource*(∫s : ℝ,
                ‖(𝓕 (parityOriginalLogCutoff434
                  (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
             20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal) := by
  have hSigned := parity_eventually_original_signed_quarter_b629_fine_one_slot_Psi_Mellin_source_anylog_common_precision434_four
    jQ goal target C0 betaP K0 9 A R
    hbetaP hBand hC0 hTarget hK0Target hPrecision hK0
    (by norm_num) hA hR buf hSmooth hSupport hOne4 hCube
    Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  have hGates := parity_eventually_original_actual_quarter_cut_all_numeric_gates434_four
    beta betaP bstar K0 hbetaP hbstar hBeta hK0
  obtain ⟨H,J,B,S,hBS,hSignedL⟩ := hSigned
  refine ⟨H,J,B,S,hBS,?_⟩
  intro gamma hgamma
  have hSignedL := hSignedL beta gamma hbeta hgamma
  filter_upwards [hSignedL,hGates] with L hSignedNow hGateNow
  rcases hSignedNow with ⟨hBig,h128,h24,hFam,hReserved,hRest⟩
  refine ⟨hBig,h128,(by norm_num at h24 ⊢; linarith),hFam,hReserved,?_⟩
  intro hL hFamily a b c e Y ha hc hab hExpB scale hs
    band hBandSlot slot prime betaCoeff signed hBetaCoeff
  have hG := hGateNow a b c e Y ha hc hab hExpB scale hs
  rcases hG with ⟨hUpos,hVpos,hUVlower,hUVupper,hEone,hEupper,hVone,
    hFineLower,hFine2,hFineWidth,hFineExp,hKcut,hJcut⟩
  have hBound := hRest hL hFamily (scale.1:ℝ) (scale.2:ℝ)
    ((scale.1:ℝ)*L^(-K0)) hUpos hVpos hUVlower hUVupper
    rfl hEone hEupper hVone band hBandSlot slot
    (max a scale.1) (min b (2*scale.1-1))
    (Finset.Icc (max c scale.2) (min e (2*scale.2-1)))
    prime betaCoeff signed hFineLower hFine2 hFineWidth hFineExp
    hKcut hJcut hBetaCoeff
  dsimp only at hBound ⊢
  convert hBound using 1 <;> ring
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Common precision for the original source expression; all local source hypotheses are retained. -/
theorem parity_eventually_original_signed_quarter_actual_cut_sum_paid_common_precision434_four
    (jQ : ℕ) (goal target C0 beta betaP bstar K0 A R : ℝ)
    (hbetaP : 0<betaP)
    (hbstar : 2*betaP≤bstar)
    (hBeta : beta≤2*bstar)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : goal+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (gamma : ℝ), 0 < gamma →
      ∀ᶠ L : ℝ in atTop, (3:ℝ)^16≤L ∧ 128≤L ∧ 24≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hL : 128≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (a b c e Y : ℕ)
          (ha : Real.exp (2*bstar*L)≤(a:ℝ))
          (hc : Real.exp (2*bstar*L)≤(c:ℝ))
          (hab : b≤2*a) (hExpB : (b:ℝ)≤Real.exp (2*L))
          (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
          ∀ (slot : Fin 20) (prime : Bool)
            (betaCoeff : ℕ → ℂ) (signed : Bool),
            (∀n∈Finset.Icc c e,‖betaCoeff n‖≤1) →
          let d := sourceOriginalLiteralDepth 20 L
          let T := (parityOriginalActualTypeIIDyadicPairScales434
              (parityOriginalTypeIIPhysicalPairs434Four
                (Finset.Icc a b) (Finset.Icc c e) Y)).filter
              (parityOriginalTypeIIQuarterProductGate434Four L)
          let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 1
          let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 0
          let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
          let Csource := 1+54*(2+Cphys+24*C1)
          let M_H := ∫s : ℝ, ‖s‖^H *
            ‖(𝓕 (parityOriginalLogCutoff434
              (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
          let Bound := (4+Csource*(∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
                20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
          ‖∑ scale ∈ T,
             parityOriginalShiftTwoSignedBilinearMellinSource434Four d L Psi
               (Finset.Icc (max a scale.1) (min b (2*scale.1-1)))
               (Finset.Icc (max c scale.2) (min e (2*scale.2-1)))
               (restrictSequence
                 (Finset.Icc (max a scale.1) (min b (2*scale.1-1)))
                 (b629ActualFineAlpha434 prime L S gamma
                   (max a scale.1) (min b (2*scale.1-1))))
               betaCoeff signed 0 ⌊2*Real.exp L⌋₊‖ ≤
            (T.card:ℝ)*Bound := by
  obtain ⟨H,J,B,S,hBS,hEvery⟩ :=
    parity_eventually_original_signed_b629_every_quarter_cut_anylog_common_precision434_four
      jQ goal target C0 beta betaP bstar K0 A R
      hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
      hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
      Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  refine ⟨H,J,B,S,hBS,?_⟩
  intro gamma hgamma
  have hEvery := hEvery gamma hgamma
  filter_upwards [hEvery] with L hEveryNow
  rcases hEveryNow with ⟨hBig,h128,h24,hFam,hRes,hRest⟩
  refine ⟨hBig,h128,h24,hFam,hRes,?_⟩
  intro hL hFam0 a b c e Y ha hc hab hExpB band hBandNow
    slot prime betaCoeff signed hBetaWhole
  classical
  let T := (parityOriginalActualTypeIIDyadicPairScales434
      (parityOriginalTypeIIPhysicalPairs434Four
        (Finset.Icc a b) (Finset.Icc c e) Y)).filter
      (parityOriginalTypeIIQuarterProductGate434Four L)
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+54*(2+Cphys+24*C1)
  let M_H := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let Bound := (4+Csource*(∫s : ℝ,
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
       20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
  have hEach (scale : ℕ×ℕ) (hs : scale∈T) :
      ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
        (sourceOriginalLiteralDepth 20 L) L Psi
        (Finset.Icc (max a scale.1) (min b (2*scale.1-1)))
        (Finset.Icc (max c scale.2) (min e (2*scale.2-1)))
        (restrictSequence
          (Finset.Icc (max a scale.1) (min b (2*scale.1-1)))
          (b629ActualFineAlpha434 prime L S gamma
            (max a scale.1) (min b (2*scale.1-1))))
        betaCoeff signed 0 ⌊2*Real.exp L⌋₊‖ ≤ Bound := by
    have hBetaCut : ∀n∈Finset.Icc (max c scale.2) (min e (2*scale.2-1)),
        ‖betaCoeff n‖≤1 := by
      intro n hn
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
      have hJn : n∈Finset.Icc c e := Finset.mem_Icc.mpr
        ⟨(le_max_left _ _).trans hlo,hhi.trans (min_le_left _ _)⟩
      exact hBetaWhole n hJn
    have h := hRest hL hFam0 a b c e Y ha hc hab hExpB scale
      hs band hBandNow slot prime betaCoeff signed hBetaCut
    simpa only [Bound,C1,Cmoment,Cphys,Csource,M_H,T] using h
  dsimp only
  calc
    _ ≤ ∑ scale ∈ T,
        ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
          (sourceOriginalLiteralDepth 20 L) L Psi
          (Finset.Icc (max a scale.1) (min b (2*scale.1-1)))
          (Finset.Icc (max c scale.2) (min e (2*scale.2-1)))
          (restrictSequence
            (Finset.Icc (max a scale.1) (min b (2*scale.1-1)))
            (b629ActualFineAlpha434 prime L S gamma
              (max a scale.1) (min b (2*scale.1-1))))
          betaCoeff signed 0 ⌊2*Real.exp L⌋₊‖ := norm_sum_le _ _
    _ ≤ ∑ scale ∈ T, Bound := by
      apply Finset.sum_le_sum
      intro scale hs
      exact hEach scale hs
    _ = (T.card:ℝ)*Bound := by simp
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Common precision for the original source expression; all local source hypotheses are retained. -/
theorem parity_eventually_original_signed_fullcell_quarter_b629_anylog_common_precision434_four
    (jQ : ℕ) (goal target C0 beta betaP bstar K0 A R : ℝ)
    (hbetaP : 0<betaP)
    (hbstar : 2*betaP≤bstar)
    (hBeta : beta≤2*bstar)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : goal+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (gamma : ℝ), 0 < gamma →
      ∀ᶠ L : ℝ in atTop, (3:ℝ)^16≤L ∧ 128≤L ∧ 24≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hL : 128≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (a b c e Y : ℕ)
          (ha : Real.exp (2*bstar*L)≤(a:ℝ))
          (hc : Real.exp (2*bstar*L)≤(c:ℝ))
          (hab : b≤2*a) (hExpB : (b:ℝ)≤Real.exp (2*L))
          (hY : Y=⌊2*Real.exp L⌋₊)
          (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
          ∀ (slot : Fin 20) (prime : Bool)
            (betaCoeff : ℕ → ℂ) (signed : Bool),
            (∀n∈Finset.Icc c e,‖betaCoeff n‖≤1) →
          let d := sourceOriginalLiteralDepth 20 L
          let T := (parityOriginalActualTypeIIDyadicPairScales434
              (parityOriginalTypeIIPhysicalPairs434Four
                (Finset.Icc a b) (Finset.Icc c e) Y)).filter
              (parityOriginalTypeIIQuarterProductGate434Four L)
          let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 1
          let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 0
          let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
          let Csource := 1+54*(2+Cphys+24*C1)
          let M_H := ∫s : ℝ, ‖s‖^H *
            ‖(𝓕 (parityOriginalLogCutoff434
              (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
          let Bound := (4+Csource*(∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
                20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
          ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four d L Psi
             (Finset.Icc a b) (Finset.Icc c e)
             (parityOriginalActualFullDyadProxyDifference434 prime L S gamma a b)
             betaCoeff signed 0 Y‖ ≤
            (((Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1):ℕ):ℝ)*Bound := by
  have hPaid := parity_eventually_original_signed_quarter_actual_cut_sum_paid_common_precision434_four
    jQ goal target C0 beta betaP bstar K0 A R
    hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
    hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
    Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  obtain ⟨H,J,B,S,hBS,hPaidL⟩ := hPaid
  refine ⟨H,J,B,S,hBS,?_⟩
  intro gamma hgamma
  have hPaidL := hPaidL gamma hgamma
  filter_upwards [hPaidL] with L hLnow
  rcases hLnow with ⟨hBig,h128,h24,hFam,hReserved,hRest⟩
  refine ⟨hBig,h128,h24,hFam,hReserved,?_⟩
  intro hL hFamily a b c e Y ha hc hab hExpB hY band hBandNow
    slot prime betaCoeff signed hBetaWhole
  subst Y
  let Y : ℕ := ⌊2*Real.exp L⌋₊
  classical
  let T := (parityOriginalActualTypeIIDyadicPairScales434
      (parityOriginalTypeIIPhysicalPairs434Four
        (Finset.Icc a b) (Finset.Icc c e) Y)).filter
      (parityOriginalTypeIIQuarterProductGate434Four L)
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+54*(2+Cphys+24*C1)
  let M_H := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let Bound := (4+Csource*(∫s : ℝ,
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
       20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
  have hSum := hRest hL hFamily a b c e Y ha hc hab hExpB
    band hBandNow slot prime betaCoeff signed hBetaWhole
  have haPos : 0<a := by
    have hr : (0:ℝ)<(a:ℝ) := (Real.exp_pos _).trans_le ha
    exact_mod_cast hr
  have hcPos : 0<c := by
    have hr : (0:ℝ)<(c:ℝ) := (Real.exp_pos _).trans_le hc
    exact_mod_cast hr
  have hExact := parity_original_signed_fullcell_eq_quarter_b629_cut_sources434_four
    (sourceOriginalLiteralDepth 20 L) L Psi (by linarith : 0≤L)
    hPsiSet a b c e Y haPos hcPos prime S gamma betaCoeff signed 0
  have hCard := parity_original_actual_quarter_Icc_dyadic_card_le_log_sq434_four
    a b c e Y L
  have hCmoment : 0≤Cmoment :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 0 hR
  have hC1 : 0≤C1 :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 1 hR
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hCsource : 0≤Csource := by dsimp [Csource,Cphys]; positivity
  have hM0 : 0≤(∫s : ℝ,
      ‖(𝓕 (parityOriginalLogCutoff434
        (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) :=
    integral_nonneg (fun s => norm_nonneg _)
  have hMH : 0≤M_H := by
    dsimp [M_H]
    apply integral_nonneg
    intro s
    exact mul_nonneg (by positivity) (norm_nonneg _)
  have hBoundNonneg : 0≤Bound := by
    dsimp [Bound]
    have hp : 0≤(2*Real.pi)^H := pow_nonneg (by positivity) _
    positivity
  have hCardReal : (T.card:ℝ) ≤
      (((Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1):ℕ):ℝ) := by
    exact_mod_cast hCard
  change ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
    (sourceOriginalLiteralDepth 20 L) L Psi (Finset.Icc a b) (Finset.Icc c e)
    (parityOriginalActualFullDyadProxyDifference434 prime L S gamma a b)
    betaCoeff signed 0 Y‖ ≤ _
  rw [hExact]
  calc
    _ ≤ (T.card:ℝ)*Bound := by
      simpa only [T,Bound,C1,Cmoment,Cphys,Csource,M_H] using hSum
    _ ≤ (((Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1):ℕ):ℝ)*Bound :=
      mul_le_mul_of_nonneg_right hCardReal hBoundNonneg
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Common precision for the original source expression; all local source hypotheses are retained. -/
theorem parity_eventually_original_signed_fullcell_quarter_b629_no_log_loss_common_precision434_four
    (jQ : ℕ) (goal target C0 beta betaP bstar K0 A R : ℝ)
    (hbetaP : 0<betaP)
    (hbstar : 2*betaP≤bstar)
    (hBeta : beta≤2*bstar)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : (goal+2)+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (gamma : ℝ), 0 < gamma →
      ∀ᶠ L : ℝ in atTop, (3:ℝ)^16≤L ∧ 128≤L ∧ 24≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hL : 128≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (a b c e Y : ℕ)
          (ha : Real.exp (2*bstar*L)≤(a:ℝ))
          (hc : Real.exp (2*bstar*L)≤(c:ℝ))
          (hab : b≤2*a) (hExpB : (b:ℝ)≤Real.exp (2*L))
          (hY : Y=⌊2*Real.exp L⌋₊)
          (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
          ∀ (slot : Fin 20) (prime : Bool)
            (betaCoeff : ℕ → ℂ) (signed : Bool),
            (∀n∈Finset.Icc c e,‖betaCoeff n‖≤1) →
          let d := sourceOriginalLiteralDepth 20 L
          let T := (parityOriginalActualTypeIIDyadicPairScales434
              (parityOriginalTypeIIPhysicalPairs434Four
                (Finset.Icc a b) (Finset.Icc c e) Y)).filter
              (parityOriginalTypeIIQuarterProductGate434Four L)
          let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 1
          let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 0
          let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
          let Csource := 1+54*(2+Cphys+24*C1)
          let M_H := ∫s : ℝ, ‖s‖^H *
            ‖(𝓕 (parityOriginalLogCutoff434
              (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
          let Bound := (4+Csource*(∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
                20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
          ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four d L Psi
             (Finset.Icc a b) (Finset.Icc c e)
             (parityOriginalActualFullDyadProxyDifference434 prime L S gamma a b)
             betaCoeff signed 0 Y‖ ≤
            (1+2/Real.log 2)^2*Bound := by
  have hPrev := parity_eventually_original_signed_fullcell_quarter_b629_anylog_common_precision434_four
    jQ (goal+2) target C0 beta betaP bstar K0 A R
    hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
    hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
    Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  obtain ⟨H,J,B,S,hBS,hPrevL⟩ := hPrev
  refine ⟨H,J,B,S,hBS,?_⟩
  intro gamma hgamma
  have hPrevL := hPrevL gamma hgamma
  filter_upwards [hPrevL] with L hLnow
  rcases hLnow with ⟨hBig,h128,h24,hFam,hReserved,hRest⟩
  refine ⟨hBig,h128,h24,hFam,hReserved,?_⟩
  intro hL hFamily a b c e Y ha hc hab hExpB hY band hBandNow
    slot prime betaCoeff signed hBetaWhole
  classical
  have hBound := hRest hL hFamily a b c e Y ha hc hab hExpB hY
    band hBandNow slot prime betaCoeff signed hBetaWhole
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+54*(2+Cphys+24*C1)
  let M_H := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let Coef := 4+Csource*(∫s : ℝ,
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
       20*(2*Real.pi)^H*M_H
  have hCmoment : 0≤Cmoment :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 0 hR
  have hC1 : 0≤C1 :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 1 hR
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hCsource : 0≤Csource := by dsimp [Csource,Cphys]; positivity
  have hM0 : 0≤(∫s : ℝ,
      ‖(𝓕 (parityOriginalLogCutoff434
        (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) :=
    integral_nonneg (fun s => norm_nonneg _)
  have hMH : 0≤M_H := by
    dsimp [M_H]
    apply integral_nonneg
    intro s
    exact mul_nonneg (by positivity) (norm_nonneg _)
  have hCoef : 0≤Coef*Real.exp L := by
    dsimp [Coef]
    positivity
  have hPower := parity_original_actual_quarter_log_sq_power_absorption434_four
    L goal (by linarith : 8≤L)
  rw [hY] at hBound ⊢
  change ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
    (sourceOriginalLiteralDepth 20 L) L Psi (Finset.Icc a b) (Finset.Icc c e)
    (parityOriginalActualFullDyadProxyDifference434 prime L S gamma a b)
    betaCoeff signed 0 ⌊2*Real.exp L⌋₊‖ ≤ _
  calc
    _ ≤ (((Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1)*
        (Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1):ℕ):ℝ)*
        (Coef*Real.exp L*L^(-(goal+2))) := by
      simpa only [Coef,C1,Cmoment,Cphys,Csource,M_H,mul_assoc] using hBound
    _ = (Coef*Real.exp L)*
      ((((Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1)*
        (Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1):ℕ):ℝ)*
        L^(-(goal+2))) := by ring
    _ ≤ (Coef*Real.exp L)*((1+2/Real.log 2)^2*L^(-goal)) :=
      mul_le_mul_of_nonneg_left hPower hCoef
    _ = (1+2/Real.log 2)^2*(Coef*Real.exp L*L^(-goal)) := by ring
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
/-- One precision choice works for every fixed positive fine exponent in the actual parity source. -/
theorem parity_eventually_original_both_parity_first_fullcell_proxy_common_precision434_four
    (jQ : ℕ) (goal target C0 beta betaP bstar K0 A R : ℝ)
    (hbetaP : 0<betaP)
    (hbstar : 2*betaP≤bstar)
    (hBeta : beta≤2*bstar)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : (goal+2)+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ gamma : ℝ, 0 < gamma →
      ∀ᶠ L : ℝ in atTop, (3:ℝ)^16≤L ∧ 128≤L ∧ 24≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (a b c e Y : ℕ)
          (ha : Real.exp (2*bstar*L)≤(a:ℝ))
          (hc : Real.exp (2*bstar*L)≤(c:ℝ))
          (hab : b≤2*a) (hExpB : (b:ℝ)≤Real.exp (2*L))
          (hY : Y=⌊2*Real.exp L⌋₊)
          (prime : Bool) (betaCoeff : ℕ → ℂ) (rho : ℝ),
            rho=1 ∨ rho=(-1) →
            (∀n∈Finset.Icc c e,‖betaCoeff n‖≤1) →
          let d := sourceOriginalLiteralDepth 20 L
          let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 1
          let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 0
          let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
          let Csource := 1+54*(2+Cphys+24*C1)
          let M_H := ∫s : ℝ, ‖s‖^H *
            ‖(𝓕 (parityOriginalLogCutoff434
              (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
          let Bound := (4+Csource*(∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
                20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
          ‖parityOriginalParityBilinearSource434Four d L rho Psi
             (Finset.Icc a b) (Finset.Icc c e)
             (parityOriginalActualFullCellSharpTest434 prime L gamma a b) betaCoeff Y -
            parityOriginalParityBilinearSource434Four d L rho Psi
             (Finset.Icc a b) (Finset.Icc c e)
             (parityOriginalActualFullCellProxyBeta434 prime L S gamma a b) betaCoeff Y‖ ≤
            (1+2/Real.log 2)^2*Bound := by
  obtain ⟨H,J,B,S,hBS,hSource⟩ :=
    parity_eventually_original_signed_fullcell_quarter_b629_no_log_loss_common_precision434_four
      jQ goal target C0 beta betaP bstar K0 A R
      hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
      hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
      Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  refine ⟨H,J,B,S,hBS,?_⟩
  intro gamma hgamma
  have hSource := hSource gamma hgamma
  filter_upwards [hSource] with L hSourceL
  rcases hSourceL with ⟨hBig,h128,h24,hFamily,hReserved,hRest⟩
  refine ⟨hBig,h128,h24,hFamily,hReserved,?_⟩
  intro a b c e Y ha hc hab hExpB hY prime betaCoeff rho hSigns hBetaWhole
  let band : Fin (sourceOriginalLiteralDepth 20 L+1) :=
    ⟨jQ,Nat.lt_succ_of_le hReserved⟩
  have hFalse := hRest h128 hFamily a b c e Y ha hc hab hExpB hY
    band rfl (0:Fin 20) prime betaCoeff false hBetaWhole
  have hTrue := hRest h128 hFamily a b c e Y ha hc hab hExpB hY
    band rfl (0:Fin 20) prime betaCoeff true hBetaWhole
  have hDelta :
      (fun m => parityOriginalActualFullCellSharpTest434 prime L gamma a b m -
        parityOriginalActualFullCellProxyBeta434 prime L S gamma a b m) =
      parityOriginalActualFullDyadProxyDifference434 prime L S gamma a b := by
    funext m
    have h := parity_original_actual_fullcell_proxy_plus_delta_eq_test434
      prime L S gamma a b m
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h.symm)
  dsimp only at hFalse hTrue
  rw [←hDelta] at hFalse hTrue
  rw [←parity_original_signed_first_proxy_difference434_four
    (sourceOriginalLiteralDepth 20 L) L Psi (Finset.Icc a b) (Finset.Icc c e)
    (parityOriginalActualFullCellSharpTest434 prime L gamma a b)
    (parityOriginalActualFullCellProxyBeta434 prime L S gamma a b)
    betaCoeff false 0 Y] at hFalse
  rw [←parity_original_signed_first_proxy_difference434_four
    (sourceOriginalLiteralDepth 20 L) L Psi (Finset.Icc a b) (Finset.Icc c e)
    (parityOriginalActualFullCellSharpTest434 prime L gamma a b)
    (parityOriginalActualFullCellProxyBeta434 prime L S gamma a b)
    betaCoeff true 0 Y] at hTrue
  have hLpos : 0<L := by linarith
  have hRho : |rho|≤1 := by
    rcases hSigns with rfl | rfl <;> norm_num
  exact parity_original_parity_replacement_norm_le434_four
    (sourceOriginalLiteralDepth 20 L) L rho hLpos hRho
    Psi (Finset.Icc a b) (Finset.Icc c e)
    (parityOriginalActualFullCellSharpTest434 prime L gamma a b) betaCoeff
    (parityOriginalActualFullCellProxyBeta434 prime L S gamma a b) betaCoeff
    Y _ hFalse hTrue
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
/-- The two actual parity-source replacements use different fine exponents and the same H,J,B,S. -/
theorem parity_eventually_original_both_parity_mixed_joint_proxy_steps_common_precision434_four
    (jQ : ℕ) (goal target C0 beta betaP bstar K0 A R : ℝ)
    (hbetaP : 0<betaP) (hbstar : 2*betaP≤bstar)
    (hBeta : beta≤2*bstar)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : (goal+2)+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (gammaM gammaN : ℝ), 0 < gammaM → 0 < gammaN →
      ∀ᶠ L : ℝ in atTop, (3:ℝ)^16≤L ∧ 128≤L ∧ 24≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (a b c e Y : ℕ)
          (ha : Real.exp (2*bstar*L)≤(a:ℝ))
          (hc : Real.exp (2*bstar*L)≤(c:ℝ))
          (hab : b≤2*a) (hExpB : (b:ℝ)≤Real.exp (2*L))
          (hce : e≤2*c) (hExpE : (e:ℝ)≤Real.exp (2*L))
          (hY : Y=⌊2*Real.exp L⌋₊)
          (prime secondPrime : Bool) (rho : ℝ), rho=1 ∨ rho=(-1) →
          let d := sourceOriginalLiteralDepth 20 L
          let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 1
          let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 0
          let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
          let Csource := 1+54*(2+Cphys+24*C1)
          let M_H := ∫s : ℝ, ‖s‖^H *
            ‖(𝓕 (parityOriginalLogCutoff434
              (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
          let Bound := (4+Csource*(∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
                20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
          let sharpSharp := parityOriginalParityBilinearSource434Four d L rho Psi
            (Finset.Icc a b) (Finset.Icc c e)
            (parityOriginalActualFullCellSharpTest434 prime L gammaM a b)
            (parityOriginalActualFullCellSharpTest434 secondPrime L gammaN c e) Y
          let proxySharp := parityOriginalParityBilinearSource434Four d L rho Psi
            (Finset.Icc a b) (Finset.Icc c e)
            (parityOriginalActualFullCellProxyBeta434 prime L S gammaM a b)
            (parityOriginalActualFullCellSharpTest434 secondPrime L gammaN c e) Y
          let proxyProxy := parityOriginalParityBilinearSource434Four d L rho Psi
            (Finset.Icc a b) (Finset.Icc c e)
            (parityOriginalActualFullCellProxyBeta434 prime L S gammaM a b)
            (parityOriginalActualFullCellProxyBeta434 secondPrime L S gammaN c e) Y
          let C := (1+2/Real.log 2)^2*Bound
          ‖sharpSharp-proxySharp‖ ≤ C ∧
          ‖proxySharp-proxyProxy‖ ≤ 2*C ∧
          ‖sharpSharp-proxySharp‖+‖proxySharp-proxyProxy‖ ≤ 3*C ∧
          ‖sharpSharp-proxyProxy‖ ≤ 3*C := by
  obtain ⟨H,J,B,S,hBS,hSource⟩ :=
    parity_eventually_original_both_parity_first_fullcell_proxy_common_precision434_four
      jQ goal target C0 beta betaP bstar K0 A R
      hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
      hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
      Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  refine ⟨H,J,B,S,hBS,?_⟩
  intro gammaM gammaN hgammaM hgammaN
  have hSourceM := hSource gammaM hgammaM
  have hSourceN := hSource gammaN hgammaN
  have hS : 0 < S := by
    have hB : (0:ℝ) ≤ (B:ℝ) := Nat.cast_nonneg _
    linarith
  have hbpos : 0 < bstar := by linarith
  have hProxy := parity_eventually_original_actual_fullcell_second_proxy_beta_uniform434
    S bstar gammaM hS hbpos hgammaM
  filter_upwards [hSourceM,hSourceN,hProxy] with L hSourceML hSourceNL hProxyL
  rcases hSourceML with ⟨hBig,h128,h24,hFamily,hReserved,hRestM⟩
  rcases hSourceNL with ⟨_,_,_,_,_,hRestN⟩
  refine ⟨hBig,h128,h24,hFamily,hReserved,?_⟩
  intro a b c e Y ha hc hab hExpB hce hExpE hY prime secondPrime rho hSigns
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let N := Finset.Icc c e
  let sharpM := parityOriginalActualFullCellSharpTest434 prime L gammaM a b
  let sharpN := parityOriginalActualFullCellSharpTest434 secondPrime L gammaN c e
  let proxyM := parityOriginalActualFullCellProxyBeta434 prime L S gammaM a b
  let proxyN := parityOriginalActualFullCellProxyBeta434 secondPrime L S gammaN c e
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 0
  let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+54*(2+Cphys+24*C1)
  let M_H := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let Bound := (4+Csource*(∫s : ℝ,
      ‖(𝓕 (parityOriginalLogCutoff434
        (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
        20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
  let C := (1+2/Real.log 2)^2*Bound
  let s0 := parityOriginalParityBilinearSource434Four d L rho Psi K N sharpM sharpN Y
  let s1 := parityOriginalParityBilinearSource434Four d L rho Psi K N proxyM sharpN Y
  let s2 := parityOriginalParityBilinearSource434Four d L rho Psi K N proxyM proxyN Y
  change ‖s0-s1‖ ≤ C ∧ ‖s1-s2‖ ≤ 2*C ∧
    ‖s0-s1‖+‖s1-s2‖ ≤ 3*C ∧ ‖s0-s2‖ ≤ 3*C
  have hSharpN : ∀n∈N,‖sharpN n‖≤1 := by
    intro n hn
    exact parity_original_actual_fullcell_sharp_test_norm_le_one434
      secondPrime L gammaN c e n
  have hFirst : ‖s0-s1‖ ≤ C := by
    simpa only [s0,s1,d,K,N,sharpM,sharpN,proxyM,C,Bound,C1,Cmoment,Cphys,Csource,M_H]
      using hRestM a b c e Y ha hc hab hExpB hY prime sharpN rho hSigns hSharpN
  have hMlow : Real.exp (bstar*L) ≤ (a:ℝ) := by
    calc
      _ ≤ Real.exp (2*bstar*L) := by
        apply Real.exp_le_exp.mpr
        nlinarith [h128,hbpos]
      _ ≤ (a:ℝ) := ha
  have hProxyNorm : ∀m∈K,‖proxyM m/(2:ℂ)‖≤1 := by
    intro m hm
    exact (hProxyL prime a b hMlow m).2
  have hSwapped :
      ‖parityOriginalParityBilinearSource434Four d L rho Psi N K
          sharpN (fun m => proxyM m/(2:ℂ)) Y -
        parityOriginalParityBilinearSource434Four d L rho Psi N K
          proxyN (fun m => proxyM m/(2:ℂ)) Y‖ ≤ C := by
    simpa only [d,K,N,sharpN,proxyN,proxyM,C,Bound,C1,Cmoment,Cphys,Csource,M_H]
      using hRestN c e a b Y hc ha hce hExpE hY secondPrime
        (fun m => proxyM m/(2:ℂ)) rho hSigns hProxyNorm
  have hLpos : 0 < L := by linarith
  have hSecond : ‖s1-s2‖ ≤ 2*C :=
    parity_original_parity_second_difference_half_norm_paid434_four
      d L rho hLpos Psi K N proxyM sharpN proxyN Y C hSwapped
  have hSum : ‖s0-s1‖+‖s1-s2‖ ≤ 3*C := by linarith
  refine ⟨hFirst,hSecond,hSum,?_⟩
  calc
    ‖s0-s2‖ = ‖(s0-s1)+(s1-s2)‖ := by congr 1 <;> ring
    _ ≤ ‖s0-s1‖+‖s1-s2‖ := norm_add_le _ _
    _ ≤ 3*C := hSum
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
/-- A fixed finite collection of bin pairs has a common eventual threshold and the same source parameters. -/
theorem parity_eventually_original_both_parity_finite_bins_joint_proxy_steps_common_precision434_four
    {ι : Type*} [Fintype ι]
    (jQ : ℕ) (goal target C0 beta betaP bstar K0 A R : ℝ)
    (hbetaP : 0<betaP) (hbstar : 2*betaP≤bstar)
    (hBeta : beta≤2*bstar)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : (goal+2)+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (gammaM gammaN : ι → ℝ), (∀ i, 0 < gammaM i) → (∀ i, 0 < gammaN i) →
      ∀ᶠ L : ℝ in atTop, ∀ i : ι, (3:ℝ)^16≤L ∧ 128≤L ∧ 24≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (a b c e Y : ℕ)
          (ha : Real.exp (2*bstar*L)≤(a:ℝ))
          (hc : Real.exp (2*bstar*L)≤(c:ℝ))
          (hab : b≤2*a) (hExpB : (b:ℝ)≤Real.exp (2*L))
          (hce : e≤2*c) (hExpE : (e:ℝ)≤Real.exp (2*L))
          (hY : Y=⌊2*Real.exp L⌋₊)
          (prime secondPrime : Bool) (rho : ℝ), rho=1 ∨ rho=(-1) →
          let d := sourceOriginalLiteralDepth 20 L
          let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 1
          let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 0
          let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
          let Csource := 1+54*(2+Cphys+24*C1)
          let M_H := ∫s : ℝ, ‖s‖^H *
            ‖(𝓕 (parityOriginalLogCutoff434
              (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
          let Bound := (4+Csource*(∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
                20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
          let sharpSharp := parityOriginalParityBilinearSource434Four d L rho Psi
            (Finset.Icc a b) (Finset.Icc c e)
            (parityOriginalActualFullCellSharpTest434 prime L (gammaM i) a b)
            (parityOriginalActualFullCellSharpTest434 secondPrime L (gammaN i) c e) Y
          let proxySharp := parityOriginalParityBilinearSource434Four d L rho Psi
            (Finset.Icc a b) (Finset.Icc c e)
            (parityOriginalActualFullCellProxyBeta434 prime L S (gammaM i) a b)
            (parityOriginalActualFullCellSharpTest434 secondPrime L (gammaN i) c e) Y
          let proxyProxy := parityOriginalParityBilinearSource434Four d L rho Psi
            (Finset.Icc a b) (Finset.Icc c e)
            (parityOriginalActualFullCellProxyBeta434 prime L S (gammaM i) a b)
            (parityOriginalActualFullCellProxyBeta434 secondPrime L S (gammaN i) c e) Y
          let C := (1+2/Real.log 2)^2*Bound
          ‖sharpSharp-proxySharp‖ ≤ C ∧
          ‖proxySharp-proxyProxy‖ ≤ 2*C ∧
          ‖sharpSharp-proxySharp‖+‖proxySharp-proxyProxy‖ ≤ 3*C ∧
          ‖sharpSharp-proxyProxy‖ ≤ 3*C := by
  obtain ⟨H,J,B,S,hBS,hSource⟩ :=
    parity_eventually_original_both_parity_mixed_joint_proxy_steps_common_precision434_four
      jQ goal target C0 beta betaP bstar K0 A R
      hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
      hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
      Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  refine ⟨H,J,B,S,hBS,?_⟩
  intro gammaM gammaN hgammaM hgammaN
  exact Filter.eventually_all.mpr (fun i =>
    hSource (gammaM i) (gammaN i) (hgammaM i) (hgammaN i))
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 4000000
/-- The genuine compact Psi support implies the original containing bound for u+2. -/
theorem parity_original_Psi_active_shifted_le_five434_four
    (L : ℝ) (hL : 0≤L) (Psi : ℝ → ℝ)
    (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (u : ℕ) (hNonzero : Psi ((u:ℝ)/Real.exp L)≠0) :
    ((4*u+1:ℕ):ℝ)≤9*Real.exp L := by
  have hs := hPsi hNonzero
  have hu : (u:ℝ)≤2*Real.exp L :=
    (div_le_iff₀ (Real.exp_pos L)).mp hs.2
  have hx : 1≤Real.exp L := Real.one_le_exp_iff.mpr hL
  push_cast
  nlinarith
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 4000000
/-- Cube and slack thresholds for the 4u+1 shift, whose Psi-active
values satisfy 4u+1 <= 9 exp L. -/
theorem parity_eventually_original_balanced_cube_and_slack434_four
    (kappa : ℝ) (hkappa : 0<kappa) (hkappaSmall : kappa<(1/50:ℝ)) :
    ∀ᶠ L : ℝ in atTop, 0≤L ∧
      (9:ℝ)≤Real.exp (kappa*L) ∧
      9*Real.exp L < (Real.exp (((1/2:ℝ)-kappa)*L))^3 := by
  have hGap : 0<(1/2:ℝ)-3*kappa := by linarith
  filter_upwards [eventually_ge_atTop
    (max 0 (max (Real.log 9/kappa) (Real.log 10/((1/2:ℝ)-3*kappa))))] with L hL
  have hL0 : 0≤L := (le_max_left _ _).trans hL
  have h9 : (9:ℝ)≤Real.exp (kappa*L) := by
    have hh : Real.log 9/kappa≤L :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    have hh' := (div_le_iff₀ hkappa).mp hh
    have hh'' := Real.exp_le_exp.mpr hh'
    simpa [Real.exp_log (by norm_num : (0:ℝ)<9),mul_comm] using hh''
  have h10 : (10:ℝ)≤Real.exp (((1/2:ℝ)-3*kappa)*L) := by
    have hh : Real.log 10/((1/2:ℝ)-3*kappa)≤L :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    have hh' := (div_le_iff₀ hGap).mp hh
    have hh'' := Real.exp_le_exp.mpr hh'
    simpa [Real.exp_log (by norm_num : (0:ℝ)<10),mul_comm] using hh''
  refine ⟨hL0,h9,?_⟩
  have hid : (Real.exp (((1/2:ℝ)-kappa)*L))^3 =
      Real.exp L * Real.exp (((1/2:ℝ)-3*kappa)*L) := by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    ring
  rw [hid]
  nlinarith [Real.exp_pos L]

/-- Balanced factor geometry for a product at most 9 exp L. -/
theorem parity_original_two_factors_mem_balanced434_four
    (L kappa : ℝ) (hL : 0≤L) (hkappa : 0≤kappa)
    (hNine : (9:ℝ)≤Real.exp (kappa*L))
    (m n : ℕ) (hM : Real.exp (((1/2:ℝ)-kappa)*L)<(m:ℝ))
    (hN : Real.exp (((1/2:ℝ)-kappa)*L)<(n:ℝ))
    (hProduct : (m:ℝ)*(n:ℝ)≤9*Real.exp L) :
    balancedFactor L kappa m ∧
      balancedFactor L kappa n := by
  have hLower : Real.exp (((1/2:ℝ)-2*kappa)*L)≤
      Real.exp (((1/2:ℝ)-kappa)*L) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  have hpos := Real.exp_pos (((1/2:ℝ)-kappa)*L)
  have hMid : Real.exp (((1/2:ℝ)+kappa)*L)*
      Real.exp (((1/2:ℝ)-kappa)*L)=Real.exp L := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hUp : 9*Real.exp (((1/2:ℝ)+kappa)*L)≤
      Real.exp (((1/2:ℝ)+2*kappa)*L) := by
    have hh := mul_le_mul_of_nonneg_left hNine
      (Real.exp_pos (((1/2:ℝ)+kappa)*L)).le
    have hid : Real.exp (((1/2:ℝ)+kappa)*L)*Real.exp (kappa*L)=
        Real.exp (((1/2:ℝ)+2*kappa)*L) := by
      rw [←Real.exp_add]
      congr 1
      ring
    rw [hid] at hh
    nlinarith
  have hm0 : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hmUp : (m:ℝ)≤9*Real.exp (((1/2:ℝ)+kappa)*L) := by
    nlinarith [mul_le_mul_of_nonneg_left hN.le hm0]
  have hnUp : (n:ℝ)≤9*Real.exp (((1/2:ℝ)+kappa)*L) := by
    nlinarith [mul_le_mul_of_nonneg_right hM.le hn0]
  exact ⟨⟨hLower.trans hM.le,hmUp.trans hUp⟩,
    ⟨hLower.trans hN.le,hnUp.trans hUp⟩⟩

/-- Original Psi-active balanced composites are covered by ordered prime pairs.
The chosen pair can be diagonal; no squarefree reduction is made. -/
theorem parity_eventually_original_balanced_composite_prime_pair434_four
    (kappa : ℝ) (hkappa : 0<kappa) (hkappaSmall : kappa<(1/50:ℝ))
    (Psi : ℝ → ℝ) (hPsi : Function.support Psi ⊆ Set.Icc 1 2) :
    ∀ᶠ L : ℝ in atTop, ∀ u : ℕ,
      Psi ((u:ℝ)/Real.exp L)≠0 → ¬(4*u+1).Prime →
      Real.exp (((1/2:ℝ)-kappa)*L)<((4*u+1).minFac:ℝ) →
      ∃ m n : ℕ, m.Prime ∧ n.Prime ∧ m*n=4*u+1 ∧
        balancedFactor L kappa m ∧
        balancedFactor L kappa n := by
  filter_upwards [parity_eventually_original_balanced_cube_and_slack434_four
    kappa hkappa hkappaSmall] with L hL
  intro u hNonzero hComp hLeast
  have hUpper := parity_original_Psi_active_shifted_le_five434_four L hL.1 Psi hPsi u hNonzero
  have hu1 : 0<u := by
    have hs := hPsi hNonzero
    have h1 : Real.exp L ≤ (u:ℝ) := by
      simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos L)).mp hs.1
    have h2 : (0:ℝ) < (u:ℝ) := lt_of_lt_of_le (Real.exp_pos L) h1
    exact_mod_cast h2
  have hCube : 4*u+1 < (4*u+1).minFac^3 := by
    have hh : (Real.exp (((1/2:ℝ)-kappa)*L))^3 < ((4*u+1).minFac:ℝ)^3 := by
      gcongr
    have hReal := hUpper.trans_lt (hL.2.2.trans hh)
    exact_mod_cast hReal
  obtain ⟨hm,hp,hprod⟩ := parity_original_composite_below_minfac_cube_two_primes434
    (4*u+1) (by omega) hComp hCube
  have hpm := Nat.minFac_le_div (by omega : 0<4*u+1) hComp
  have hLeastM : Real.exp (((1/2:ℝ)-kappa)*L)<
      ((4*u+1)/(4*u+1).minFac:ℕ) := hLeast.trans_le (by exact_mod_cast hpm)
  have hProd : (((4*u+1)/(4*u+1).minFac:ℕ):ℝ)*((4*u+1).minFac:ℝ)≤9*Real.exp L := by
    exact_mod_cast hprod.symm ▸ hUpper
  have hBalanced := parity_original_two_factors_mem_balanced434_four
    L kappa hL.1 hkappa.le hL.2.1 _ _ hLeastM hLeast hProd
  exact ⟨_,_,hm,hp,hprod,hBalanced.1,hBalanced.2⟩
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
/-- Actual arbitrary full source rectangles: every physical quarter-dyadic cut is
reconstructed with unchanged full-cell proxies, and its count is explicitly paid.
One parameter choice precedes every fixed finite exponent family. No saving premise
or aggregate-source equality is assumed. -/
theorem parity_eventually_original_both_parity_full_rectangles_proxy_steps434_four
    {ι : Type*} [Fintype ι]
    (jQ : ℕ) (goal target C0 beta betaP bstar K0 A R : ℝ)
    (hbetaP : 0<betaP) (hbstar : 2*betaP≤bstar)
    (hBeta : beta≤2*bstar)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : (goal+2)+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (gammaM gammaN : ι → ℝ), (∀ i, 0 < gammaM i) → (∀ i, 0 < gammaN i) →
      ∀ᶠ L : ℝ in atTop, ∀ i : ι, (3:ℝ)^16≤L ∧ 128≤L ∧ 24≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (a b c e Y : ℕ)
          (ha : Real.exp (2*bstar*L)≤(a:ℝ))
          (hc : Real.exp (2*bstar*L)≤(c:ℝ))
          (hExpB : (b:ℝ)≤Real.exp (2*L))
          (hExpE : (e:ℝ)≤Real.exp (2*L))
          (hY : Y=⌊2*Real.exp L⌋₊)
          (prime secondPrime : Bool) (rho : ℝ), rho=1 ∨ rho=(-1) →
          let d := sourceOriginalLiteralDepth 20 L
          let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 1
          let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
            A R buf hSmooth hSupport 0
          let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
          let Csource := 1+54*(2+Cphys+24*C1)
          let M_H := ∫s : ℝ, ‖s‖^H *
            ‖(𝓕 (parityOriginalLogCutoff434
              (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
          let Bound := (4+Csource*(∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
                20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
          let sharpSharp := parityOriginalParityBilinearSource434Four d L rho Psi
            (Finset.Icc a b) (Finset.Icc c e)
            (parityOriginalActualFullCellSharpTest434 prime L (gammaM i) a b)
            (parityOriginalActualFullCellSharpTest434 secondPrime L (gammaN i) c e) Y
          let proxySharp := parityOriginalParityBilinearSource434Four d L rho Psi
            (Finset.Icc a b) (Finset.Icc c e)
            (parityOriginalActualFullCellProxyBeta434 prime L S (gammaM i) a b)
            (parityOriginalActualFullCellSharpTest434 secondPrime L (gammaN i) c e) Y
          let proxyProxy := parityOriginalParityBilinearSource434Four d L rho Psi
            (Finset.Icc a b) (Finset.Icc c e)
            (parityOriginalActualFullCellProxyBeta434 prime L S (gammaM i) a b)
            (parityOriginalActualFullCellProxyBeta434 secondPrime L S (gammaN i) c e) Y
          let C := (((Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1):ℕ):ℝ)*
            ((1+2/Real.log 2)^2*Bound)
          ‖sharpSharp-proxySharp‖ ≤ C ∧
          ‖proxySharp-proxyProxy‖ ≤ 2*C ∧
          ‖sharpSharp-proxySharp‖+‖proxySharp-proxyProxy‖ ≤ 3*C ∧
          ‖sharpSharp-proxyProxy‖ ≤ 3*C := by
  obtain ⟨H,J,B,S,hBS,hSource⟩ :=
    parity_eventually_original_both_parity_finite_bins_joint_proxy_steps_common_precision434_four
      (ι := ι) jQ goal target C0 beta betaP bstar K0 A R
      hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
      hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
      Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  refine ⟨H,J,B,S,hBS,?_⟩
  intro gammaM gammaN hgammaM hgammaN
  filter_upwards [hSource gammaM gammaN hgammaM hgammaN] with L hAll
  intro i
  rcases hAll i with ⟨hBig,h128,h24,hFamily,hReserved,hRest⟩
  refine ⟨hBig,h128,h24,hFamily,hReserved,?_⟩
  intro a b c e Y ha hc hExpB hExpE hY prime secondPrime rho hSigns
  let d := sourceOriginalLiteralDepth 20 L
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 0
  let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+54*(2+Cphys+24*C1)
  let M_H := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let Bound := (4+Csource*(∫s : ℝ,
      ‖(𝓕 (parityOriginalLogCutoff434
        (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
        20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
  let C := (1+2/Real.log 2)^2*Bound
  let D : ℝ := (((Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1):ℕ):ℝ)
  let src := fun pm pn a' b' c' e' =>
    parityOriginalFullCellPairStage434Four pm pn prime secondPrime
      d L rho Psi S (gammaM i) (gammaN i) a' b' c' e' Y
  change ‖src false false a b c e-src true false a b c e‖ ≤ D*C ∧
    ‖src true false a b c e-src true true a b c e‖ ≤ 2*(D*C) ∧
    ‖src false false a b c e-src true false a b c e‖+
      ‖src true false a b c e-src true true a b c e‖ ≤ 3*(D*C) ∧
    ‖src false false a b c e-src true true a b c e‖ ≤ 3*(D*C)
  have hL : 0<L := by linarith
  have ha0 : 0<a := by exact_mod_cast (Real.exp_pos _).trans_le ha
  have hc0 : 0<c := by exact_mod_cast (Real.exp_pos _).trans_le hc
  have hLocal : ∀ scale : ℕ×ℕ,
      ‖src false false (max a scale.1) (min b (2*scale.1-1))
          (max c scale.2) (min e (2*scale.2-1)) -
        src true false (max a scale.1) (min b (2*scale.1-1))
          (max c scale.2) (min e (2*scale.2-1))‖ ≤ C ∧
      ‖src true false (max a scale.1) (min b (2*scale.1-1))
          (max c scale.2) (min e (2*scale.2-1)) -
        src true true (max a scale.1) (min b (2*scale.1-1))
          (max c scale.2) (min e (2*scale.2-1))‖ ≤ 2*C := by
    intro scale
    have hma : Real.exp (2*bstar*L)≤((max a scale.1:ℕ):ℝ) :=
      ha.trans (by exact_mod_cast le_max_left a scale.1)
    have hmc : Real.exp (2*bstar*L)≤((max c scale.2:ℕ):ℝ) :=
      hc.trans (by exact_mod_cast le_max_left c scale.2)
    have hba : min b (2*scale.1-1)≤2*max a scale.1 := by
      have h1 := min_le_right b (2*scale.1-1)
      have h2 := le_max_right a scale.1
      omega
    have hec : min e (2*scale.2-1)≤2*max c scale.2 := by
      have h1 := min_le_right e (2*scale.2-1)
      have h2 := le_max_right c scale.2
      omega
    have hbE : ((min b (2*scale.1-1):ℕ):ℝ)≤Real.exp (2*L) :=
      (by exact_mod_cast min_le_left b (2*scale.1-1) : ((min b (2*scale.1-1):ℕ):ℝ)≤(b:ℝ)).trans hExpB
    have heE : ((min e (2*scale.2-1):ℕ):ℝ)≤Real.exp (2*L) :=
      (by exact_mod_cast min_le_left e (2*scale.2-1) : ((min e (2*scale.2-1):ℕ):ℝ)≤(e:ℝ)).trans hExpE
    have h := hRest (max a scale.1) (min b (2*scale.1-1))
      (max c scale.2) (min e (2*scale.2-1)) Y hma hmc hba hbE hec heE hY
      prime secondPrime rho hSigns
    simpa only [src,parityOriginalFullCellPairStage434Four,parityOriginalFullCellCoefficient434,
      Bool.false_eq_true,ite_false,ite_true,d,C,Bound,C1,Cmoment,Cphys,Csource,M_H]
      using And.intro h.1 h.2.1
  have hC : 0≤C := (norm_nonneg _).trans (hLocal (0,0)).1
  have hCard : ((parityOriginalSourceRectangleDyads434Four L a b c e Y).card:ℝ)≤D := by
    dsimp only [D]
    exact_mod_cast parity_original_source_rectangle_dyads_card434_four L a b c e Y
  have hFirstCard := parity_original_fullcell_pair_difference_sum_bound434_four
    false false true false prime secondPrime d L rho hL Psi hPsiSet
    S (gammaM i) (gammaN i) a b c e Y ha0 hc0 C (fun scale _ => (hLocal scale).1)
  have hSecondCard := parity_original_fullcell_pair_difference_sum_bound434_four
    true false true true prime secondPrime d L rho hL Psi hPsiSet
    S (gammaM i) (gammaN i) a b c e Y ha0 hc0 (2*C) (fun scale _ => (hLocal scale).2)
  have hFirst : ‖src false false a b c e-src true false a b c e‖≤D*C :=
    hFirstCard.trans (mul_le_mul_of_nonneg_right hCard hC)
  have hSecond : ‖src true false a b c e-src true true a b c e‖≤2*(D*C) := by
    have hh := hSecondCard.trans (mul_le_mul_of_nonneg_right hCard (by positivity : 0≤2*C))
    nlinarith [hh]
  have hSum : ‖src false false a b c e-src true false a b c e‖+
      ‖src true false a b c e-src true true a b c e‖ ≤ 3*(D*C) := by linarith
  refine ⟨hFirst,hSecond,hSum,?_⟩
  calc
    _ = ‖(src false false a b c e-src true false a b c e)+
        (src true false a b c e-src true true a b c e)‖ := by congr 1 <;> ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := hSum
end Green64Analytic.Parity
end
end
