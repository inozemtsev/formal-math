module

public import Green64.Library.Sieve.Foundations.Part050
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part049

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part050` to the shift 4u+1.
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
theorem parity_eventually_original_actual_quarter_fine_postCauchy_OD_anylog_common_precision434_four
    (jQ : ℕ) (Agoal C0 K0 Cbox A R : ℝ)
    (hAgoal : 0≤Agoal)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 128≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (rho U E V : ℝ) (signed : Bool),
          0<U → 0<V → Real.exp L≤4*U*V → U*V≤Cbox*Real.exp L →
          E=U*L^(-K0) → |rho|≤L^C0 →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L)≤(lFine:ℝ) → 2≤lFine →
          uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let Ybox := Nat.ceil (6*U*V)
        let EF := parityOriginalHistoricalFullOddEEnvelope434 E
        let Jn := parityOriginalHistoricalFullNEnvelope434 V
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
        ‖parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
          d L band slot delta freq rho K EF Jn alpha signed Ybox
          (parityOriginalHistoricalDyadicEtaWeight434 L E V hLw)‖ ≤
          (Cphys+24*C1)*Real.exp L*L^(-Agoal) := by
  let P : ℕ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower
  let X : ℝ := 5*(K0+90)*((P:ℝ)+2)
  let CW : ℝ := parityOriginalW1PolylogExponent434
  let Dghost : ℝ := Agoal+K0+200
  let Dmain : ℝ := K0+315+Dghost
  let Cf : ℝ := X+Dmain+2*CW+30
  have hChoose := parity_original_quarter_cauchy_full_ball_precision_compatible434
    Agoal K0 hAgoal hK0
  dsimp only at hChoose
  rcases hChoose with ⟨hDghost,hDmain,hPrecision,hCfmain,hCftail⟩
  have hBall := parity_eventually_original_actual_true_full_psi_physical_ball_any_log_quarter_common_precision434_four
    jQ Agoal Dmain C0 Cf K0 Cbox A R
    hDmain hPrecision (by simpa only [Cf,X,CW,P] using hCfmain) hK0 hCbox hA hR buf hSmooth hSupport hCube
  have hTail := parity_eventually_original_capfree_Cauchy_OD_full_ball_tail_any_log_quarter434_four
    K0 Cbox A R hK0 hCbox hA hR buf hSmooth hSupport hOne4 hCube
  obtain ⟨J,B,S,hBS,hBallL⟩ := hBall
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hBallL := hBallL beta gamma hbeta hgamma
  have hS : 0<S := by linarith
  have hAlpha := parity_eventually_original_actual_b629_K_fine_alpha_norm_one434
    S beta gamma hS hbeta hgamma
  filter_upwards [hBallL,hTail,hAlpha] with L hMain hTailL hAlphaL
  rcases hMain with ⟨h128,h6,hFamily,hReserved,hRest⟩
  rcases hTailL with ⟨_,_,hTRest⟩
  refine ⟨h128,h6,hFamily,hReserved,?_⟩
  intro hLw hFamily0 band hBand slot delta freq rho U E V signed
    hU hV hUV hUVhi hEscale hrho
    prime lFine uFine a b hFineLow hl hu huExp hDyad
  classical
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let Ybox := Nat.ceil (6*U*V)
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let Jn := parityOriginalHistoricalFullNEnvelope434 V
  let KS := parityOriginalHistoricalFullOddSmoothedKUnion434Four
    d L E V hLw band slot delta Ybox K
  let ZG := parityOriginalHistoricalFullOddOriginalZUnion434Four
    d L E V hLw band slot delta Ybox K
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 0
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 1
  let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
  let T : ℝ := L^Cf
  have hEpos : 0<E := by rw [hEscale]; positivity
  have hLbig : 128≤L := h128
  have hCoef : ∀m∈K,‖alpha m‖≤1 := by
    intro m hm
    exact hAlphaL prime lFine uFine hFineLow K m
  have hFull := hRest hLw hFamily0 band hBand slot delta freq rho U E V T signed
    hU hEpos hV hUV hEscale rfl hrho
    prime lFine uFine a b hFineLow hl hu huExp hDyad hUVhi
  have hError := hTRest hLbig U V E hU hV hUV hUVhi hEscale
    band slot delta freq rho K alpha signed 1 (by norm_num) hCoef hDyad
    Dghost hDghost
  let OD : ℂ := parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
    d L band slot delta freq rho K EF Jn alpha signed Ybox
    (parityOriginalHistoricalDyadicEtaWeight434 L E V hLw)
  let Full : ℂ := parityOriginalActualTruePsiGlobalPhysicalBall434Four
    d L U E V hLw band slot delta freq rho alpha signed Ybox K KS
    (parityOriginalActualSmoothPsiNeighborZEnvelope434 ZG)
    buf (-Real.log A) (Real.log A) T hSmooth hSupport
  have hCfEq : Cf = (X+(K0+89)+(2*CW+256))+Dghost := by
    simpa only [Cf,X,CW,P] using hCftail
  have hNormFull : ‖Full‖ ≤ Cphys*Real.exp L*L^(-Agoal) := by
    simpa only [Full,T,KS,ZG,Ybox,Cphys,Cmoment,C1,alpha,K,d] using hFull
  have hNormError : ‖OD-Full‖ ≤ 24*C1*Real.exp L*L^(-Dghost) := by
    dsimp only [OD,Full,T] at ⊢
    rw [hCfEq]
    simpa only [X,CW,P,KS,ZG,Ybox,EF,Jn,alpha,K,d,C1,
      one_pow,one_mul,mul_one] using hError
  have hPow : L^(-Dghost) ≤ L^(-Agoal) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤L) (by linarith : -Dghost≤-Agoal)
  have hPositive : 0≤24*C1*Real.exp L := by
    have hC1 : 0≤C1 := parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 1 hR
    positivity
  change ‖OD‖ ≤ _
  calc
    ‖OD‖ = ‖(OD-Full)+Full‖ := by ring
    _ ≤ ‖OD-Full‖+‖Full‖ := norm_add_le _ _
    _ ≤ 24*C1*Real.exp L*L^(-Dghost)+Cphys*Real.exp L*L^(-Agoal) :=
      add_le_add hNormError hNormFull
    _ ≤ 24*C1*Real.exp L*L^(-Agoal)+Cphys*Real.exp L*L^(-Agoal) := by
      have hh := mul_le_mul_of_nonneg_left hPow hPositive
      nlinarith [hh]
    _ = _ := by ring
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
theorem parity_eventually_original_actual_quarter_fine_Cauchy_square_common_precision434_four
    (jQ : ℕ) (Agoal C0 K0 Cbox A R : ℝ)
    (hAgoal : 0≤Agoal)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 128≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L) (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (U V E : ℝ),
          0<U → 0<V → Real.exp L≤4*U*V → U*V≤Cbox*Real.exp L →
          E=U*L^(-K0) → 1≤E → 1≤V →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (rho : ℝ), |rho|≤L^C0 →
        ∀ (a b : ℕ) (Jn : Finset ℕ) (prime : Bool)
          (lFine uFine : ℕ) (betaCoeff : ℕ → ℂ) (signed : Bool),
          Real.exp (beta*L)≤(lFine:ℝ) → 2≤lFine →
          uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
          (∀n∈Jn,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) →
          (∀n∈Jn,‖betaCoeff n‖≤1) →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
        let AGate := L^parityOriginalSelectedECoefficientPolylogExponent434 *
          (∏ i : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 d L) band slot).length,
            ‖(𝓕 (sourceBufferedGate 20 (delta i)) : 𝓢(ℝ,ℂ)) (freq i)‖)
        let Bp := parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
          d L E band slot delta freq rho K Jn alpha betaCoeff signed
        ‖Bp‖^2 ≤ (6*E*V*AGate^2) *
          (2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+344) +
            (Cphys+24*C1)*Real.exp L*L^(-Agoal)) := by
  have hOD := parity_eventually_original_actual_quarter_fine_postCauchy_OD_anylog_common_precision434_four
    jQ Agoal C0 K0 Cbox A R hAgoal hK0 hCbox
    hA hR buf hSmooth hSupport hOne4 hCube
  have hPre := parity_eventually_original_capfree_Bprime_Cauchy_box_precursor434_four
    Cbox hCbox
  have hW := parity_eventually_original_actual_cauchy_Wout_EV_all_log434
  have hSpos : ∀ S : ℝ, 2*((0:ℝ)+1)+3<S → 0<S := by intros; linarith
  obtain ⟨J,B,S,hBS,hODL⟩ := hOD
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hODL := hODL beta gamma hbeta hgamma
  have hS : 0<S := by linarith
  have hAlpha := parity_eventually_original_actual_b629_K_fine_alpha_norm_one434
    S beta gamma hS hbeta hgamma
  filter_upwards [hODL,hPre,hW,hAlpha] with L hODdata hP hWdata hAlphadata
  rcases hODdata with ⟨h128,h6,hFamily,hReserved,hODrest⟩
  refine ⟨h128,h6,hFamily,hReserved,?_⟩
  intro hLw hFamily0 U V E hU hV hUV hUVhi hE hEone hVone band hBand
    slot delta freq rho hrho a b Jn prime lFine uFine betaCoeff signed
    hlFine hl hu huExp hDyad hJn hBeta
  classical
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let AGate := L^parityOriginalSelectedECoefficientPolylogExponent434 *
    (∏ i : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length,
      ‖(𝓕 (sourceBufferedGate 20 (delta i)) : 𝓢(ℝ,ℂ)) (freq i)‖)
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 0
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 1
  let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Bp := parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
    d L E band slot delta freq rho K Jn alpha betaCoeff signed
  let Wout := ∑e∈parityOriginalHistoricalCauchyActiveESupport434
    d L E band slot delta, ∑n∈Jn,
      ‖parityOriginalHistoricalWindowAE434 d L E band slot delta freq rho e*betaCoeff n‖^2
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let NFull := parityOriginalHistoricalFullNEnvelope434 V
  let Y := Nat.ceil (6*U*V)
  let hLold : 8≤L := hLw
  let OD := parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
    d L band slot delta freq rho K EF NFull alpha signed Y
    (parityOriginalHistoricalDyadicEtaWeight434 L E V hLold)
  have hCoef : ∀m∈K,‖alpha m‖≤1 := by
    intro m hm
    exact hAlphadata prime lFine uFine hlFine K m
  have hPrec := hP.2.2 hLw U V E hU hV hUVhi (by rw [hE]; positivity)
    band slot delta freq rho K Jn alpha betaCoeff signed 1 hDyad hJn
    (by norm_num) hCoef
  have hODbound := hODrest hLw hFamily0 band hBand slot delta freq rho
    U E V signed hU hV hUV hUVhi hE hrho prime lFine uFine a b
    hlFine hl hu huExp hDyad
  have hWbound := hWdata band slot E V hEone hVone delta freq rho Jn betaCoeff
    (fun n hn => (hJn n hn).2) hBeta
  have hWpos : 0≤Wout := by
    dsimp [Wout]
    apply Finset.sum_nonneg
    intro e he
    apply Finset.sum_nonneg
    intro n hn
    positivity
  have hBracket : 0≤2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+344) +
      (Cphys+24*C1)*Real.exp L*L^(-Agoal) := by
    have hC0 : 0≤Cmoment := parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 0 hR
    have hC1 : 0≤C1 := parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 1 hR
    have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hCphys : 0≤Cphys := by dsimp [Cphys]; positivity
    positivity
  have hPre : ‖Bp‖^2 ≤ Wout*(2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+344)+‖OD‖) := by
    simpa only [Bp,Wout,OD,one_pow,one_mul,mul_one,d,K,alpha,EF,NFull,Y] using hPrec
  have hODEst : ‖OD‖ ≤ (Cphys+24*C1)*Real.exp L*L^(-Agoal) := by
    simpa only [OD,K,alpha,Cphys,C1,d,EF,NFull,Y] using hODbound
  have hWEst : Wout ≤ 6*E*V*AGate^2 := by
    simpa only [Wout,AGate,d] using hWbound
  change ‖Bp‖^2 ≤ _
  calc
    _ ≤ Wout*(2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+344)+‖OD‖) := hPre
    _ ≤ Wout*(2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+344)+
        (Cphys+24*C1)*Real.exp L*L^(-Agoal)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hODEst _) hWpos
    _ ≤ (6*E*V*AGate^2)*(2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+344)+
        (Cphys+24*C1)*Real.exp L*L^(-Agoal)) :=
      mul_le_mul_of_nonneg_right hWEst hBracket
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
theorem parity_eventually_original_actual_quarter_fine_preCauchy_norm_anylog_common_precision434_four
    (jQ : ℕ) (Agoal C0 K0 Cbox A R : ℝ)
    (hAgoal : 0≤Agoal)
    (hK0Target : 2*Agoal+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 128≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L) (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (U V E : ℝ),
          0<U → 0<V → Real.exp L≤4*U*V → U*V≤Cbox*Real.exp L →
          E=U*L^(-K0) → 1≤E → 1≤V →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (rho : ℝ), |rho|≤L^C0 →
        ∀ (a b : ℕ) (Jn : Finset ℕ) (prime : Bool)
          (lFine uFine : ℕ) (betaCoeff : ℕ → ℂ) (signed : Bool),
          Real.exp (beta*L)≤(lFine:ℝ) → 2≤lFine →
          uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
          (∀n∈Jn,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) →
          (∀n∈Jn,‖betaCoeff n‖≤1) →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
        let AGate := L^parityOriginalSelectedECoefficientPolylogExponent434 *
          (∏ i : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 d L) band slot).length,
            ‖(𝓕 (sourceBufferedGate 20 (delta i)) : 𝓢(ℝ,ℂ)) (freq i)‖)
        let Bp := parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
          d L E band slot delta freq rho K Jn alpha betaCoeff signed
        ‖Bp‖ ≤ (1+6*Cbox*(2+Cphys+24*C1))*AGate*Real.exp L*L^(-Agoal) := by
  have hSq := parity_eventually_original_actual_quarter_fine_Cauchy_square_common_precision434_four
    jQ Agoal C0 K0 Cbox A R hAgoal
    hK0 hCbox hA hR buf hSmooth hSupport hOne4 hCube
  obtain ⟨J,B,S,hBS,hSqL⟩ := hSq
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hSqL := hSqL beta gamma hbeta hgamma
  filter_upwards [hSqL] with L hS
  rcases hS with ⟨h128,h6,hFam,hReserved,hRest⟩
  refine ⟨h128,h6,hFam,hReserved,?_⟩
  intro hLw hFamily U V E hU hV hUV hUVhi hEscale hEone hVone
    band hBand slot delta freq rho hrho a b Jn prime lFine uFine
    betaCoeff signed hFine hl hu huExp hDyad hJn hBeta
  classical
  have hSquare := hRest hLw hFamily U V E hU hV hUV hUVhi
    hEscale hEone hVone band hBand slot delta freq rho hrho
    a b Jn prime lFine uFine betaCoeff signed hFine hl hu huExp
    hDyad hJn hBeta
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let alpha := restrictSequence K
    (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let AGate := L^parityOriginalSelectedECoefficientPolylogExponent434 *
    (∏ i : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length,
      ‖(𝓕 (sourceBufferedGate 20 (delta i)) : 𝓢(ℝ,ℂ)) (freq i)‖)
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Bp := parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
    d L E band slot delta freq rho K Jn alpha betaCoeff signed
  have hEV : E*V ≤ Cbox*Real.exp L*L^(-K0) := by
    rw [hEscale]
    calc
      (U*L^(-K0))*V = (U*V)*L^(-K0) := by ring
      _ ≤ (Cbox*Real.exp L)*L^(-K0) :=
        mul_le_mul_of_nonneg_right hUVhi (Real.rpow_nonneg (by linarith : 0≤L) _)
      _ = _ := by ring
  have hC0 : 0≤Cmoment := parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
    A R buf hSmooth hSupport 0 hR
  have hC1 : 0≤C1 := parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
    A R buf hSmooth hSupport 1 hR
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hCphys : 0≤Cphys := by dsimp [Cphys]; positivity
  have hAGate : 0≤AGate := by
    dsimp [AGate]
    exact mul_nonneg (Real.rpow_nonneg (by linarith : 0≤L) _)
      (Finset.prod_nonneg (by intro i hi; exact norm_nonneg _))
  have hBracket : 0≤2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+344) +
      (Cphys+24*C1)*Real.exp L*L^(-Agoal) := by positivity
  have hSquare' : ‖Bp‖^2 ≤ ((6*Cbox*Real.exp L*L^(-K0))*AGate^2)*
      (2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+344)+
       (Cphys+24*C1)*Real.exp L*L^(-Agoal)) := by
    have hSmaller := (show ‖Bp‖^2 ≤ (6*E*V*AGate^2)*
      (2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+344)+
       (Cphys+24*C1)*Real.exp L*L^(-Agoal)) from
         (by simpa only [Bp,AGate,Cphys,C1,Cmoment,d,K,alpha] using hSquare))
    have hFactor : 6*E*V*AGate^2 ≤ (6*Cbox*Real.exp L*L^(-K0))*AGate^2 := by
      have hh := mul_le_mul_of_nonneg_right hEV (by positivity : 0≤6*AGate^2)
      nlinarith [hh]
    exact hSmaller.trans (mul_le_mul_of_nonneg_right hFactor hBracket)
  have hNorm := parity_original_actual_cauchy_norm_power_absorption434
    L Agoal K0 parityOriginalW1PolylogExponent434 Agoal Cbox
    (Cphys+24*C1) 0 AGate Bp (by linarith : 1≤L)
    hAgoal parity_original_actual_W1_polylog_exponent_nonneg434
    hAgoal (by linarith : 0≤Cbox) (by positivity) (by positivity) hAGate
    hK0Target (by simpa [mul_assoc] using hSquare')
  dsimp only at hNorm ⊢
  simpa [Bp,Cphys,C1,Cmoment,AGate,zero_mul,add_zero,add_assoc] using hNorm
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
theorem parity_eventually_original_actual_quarter_fine_Bprime_fullQ_positive_anylog_common_precision434_four
    (jQ : ℕ) (goal target C0 K0 Cbox A R : ℝ)
    (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : goal+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 128≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hL : 128≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (U V E : ℝ),
          0<U → 0<V → Real.exp L≤4*U*V → U*V≤Cbox*Real.exp L →
          E=U*L^(-K0) → 1≤E → 1≤V →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20) (rho : ℝ), |rho|≤L^C0 →
        ∀ (a b : ℕ) (Jbeta : Finset ℕ) (prime : Bool)
          (lFine uFine : ℕ) (betaCoeff : ℕ → ℂ) (signed : Bool),
          Real.exp (beta*L)≤(lFine:ℝ) → 2≤lFine →
          uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
          (∀n∈Jbeta,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) →
          (∀n∈Jbeta,‖betaCoeff n‖≤1) →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let nQ := (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length
        let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
        let Csource := 1+6*Cbox*(2+Cphys+24*C1)
        (∑delta : Fin nQ → Bool,
          ∫freq in parityOriginalActualFullQFrequencyCube434 L,
            ‖parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
              d L E band slot delta freq rho K Jbeta alpha betaCoeff signed‖) ≤
          Csource*Real.exp L*L^(-goal) := by
  obtain ⟨J,B,S,hBS,hLocal⟩ :=
    parity_eventually_original_actual_quarter_fine_preCauchy_norm_anylog_common_precision434_four
      jQ target C0 K0 Cbox A R
      hTarget hK0Target hK0 hCbox hA hR
      buf hSmooth hSupport hOne4 hCube
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hLocal := hLocal beta gamma hbeta hgamma
  have hVariation := parity_eventually_original_actual_post_cauchy_Q_gate_L1_polylog434
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+6*Cbox*(2+Cphys+24*C1)
  have hC1 : 0≤C1 := parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
    A R buf hSmooth hSupport 1 hR
  have hCmoment : 0≤Cmoment :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 0 hR
  have hLogTwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hCphys : 0≤Cphys := by dsimp [Cphys]; positivity
  have hCsource : 0≤Csource := by dsimp [Csource]; positivity
  filter_upwards [hLocal,hVariation] with L hLocalL hVarL
  rcases hLocalL with ⟨hL32,hL6,hFamily,hReserved,hRest⟩
  refine ⟨hL32,hL6,hFamily,hReserved,?_⟩
  intro hL hFamily0 U V E hU hV hUV hUVhi hEscale hEone hVone
    band hBand slot rho hrho a b Jbeta prime lFine uFine betaCoeff signed
    hFineLow hl hu huExp hDyad hJ hBeta
  classical
  let d := sourceOriginalLiteralDepth 20 L
  let nQ := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length
  let K := Finset.Icc a b
  let alpha := restrictSequence K
    (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let sQ := sourceActualSortedFrequencyScales 20 d L band slot
  let F : (Fin nQ → Bool) → (Fin nQ → ℝ) → ℂ := fun delta freq =>
    parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
      d L E band slot delta freq rho K Jbeta alpha betaCoeff signed
  let C0p : ℝ := parityOriginalSelectedECoefficientPolylogExponent434
  let Cfp : ℝ := parityOriginalB590FixedFourierPolynomialExponent434
  let M : ℝ := Csource*L^C0p*Real.exp L*L^(-target)
  have hLp : 0<L := by linarith
  have hLone : (1:ℝ)≤L := by linarith
  have hM : 0≤M := by dsimp [M]; positivity
  have hMeas : ∀delta,AEStronglyMeasurable (F delta) := by
    intro delta
    exact (parity_original_capfree_Bprime_Q_frequency_continuous434_four
      d L E band slot delta rho K Jbeta alpha betaCoeff signed).aestronglyMeasurable
  have hPoint : ∀delta freq, freq∈parityOriginalActualFullQFrequencyCube434 L →
      ‖F delta freq‖≤M*‖parityOriginalActualPostCauchyQGate434 E sQ freq delta‖ := by
    intro delta freq hfreq
    have hLw : 8≤L := by linarith
    have hSingle := hRest hLw hFamily0 U V E hU hV hUV hUVhi
      hEscale hEone hVone band hBand slot delta freq rho hrho a b
      Jbeta prime lFine uFine betaCoeff signed
      hFineLow hl hu huExp hDyad hJ hBeta
    dsimp only at hSingle
    have hGate := parity_original_actual_post_cauchy_Q_gate_norm434 E sQ freq delta
    dsimp only [F,M,C0p,sQ]
    calc
      _ ≤ Csource*(L^parityOriginalSelectedECoefficientPolylogExponent434 *
        (∏i : Fin nQ,
          ‖(𝓕 (sourceBufferedGate 20 (delta i)) : 𝓢(ℝ,ℂ)) (freq i)‖)) *
          Real.exp L*L^(-target) := by
            simpa only [Csource,Cphys,C1,Cmoment,F,d,K,alpha,nQ] using hSingle
      _ = _ := by rw [hGate]; ring
  have hIntegral := parity_original_actual_Bprime_fullQ_gate_dominated_positive_integral434
    E L M sQ hM F hMeas hPoint
  have hVar := hVarL band slot E
  have hBound := hIntegral.trans (mul_le_mul_of_nonneg_left hVar hM)
  have hExponent : C0p+Cfp-target≤-goal := by
    dsimp [C0p,Cfp]
    linarith
  have hPower : L^C0p*L^(-target)*L^Cfp=L^(C0p+Cfp-target) := by
    rw [←Real.rpow_add hLp,←Real.rpow_add hLp]
    congr 1
    ring
  have hAbsorb : L^(C0p+Cfp-target)≤L^(-goal) :=
    Real.rpow_le_rpow_of_exponent_le hLone hExponent
  have hCoef : 0≤Csource*Real.exp L := by positivity
  dsimp only at hIntegral hBound ⊢
  calc
    _ ≤ M*L^Cfp := by simpa only [Cfp,d,nQ,sQ,F] using hBound
    _ = (Csource*Real.exp L)*(L^C0p*L^(-target)*L^Cfp) := by dsimp [M]; ring
    _ = (Csource*Real.exp L)*L^(C0p+Cfp-target) := by rw [hPower]
    _ ≤ (Csource*Real.exp L)*L^(-goal) :=
      mul_le_mul_of_nonneg_left hAbsorb hCoef
    _ = Csource*Real.exp L*L^(-goal) := by ring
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
theorem parity_eventually_original_actual_quarter_b629_single_slot_restricted_Psi_Mellin_Q_anylog_common_precision434_four
    (jQ : ℕ) (goal target C0 K0 Cbox A R : ℝ)
    (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : goal+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 128≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hL : 128≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (U V E : ℝ),
          0<U → 0<V → Real.exp L≤4*U*V → U*V≤Cbox*Real.exp L →
          E=U*L^(-K0) → 1≤E → 1≤V →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (a b : ℕ) (Jbeta : Finset ℕ) (prime : Bool)
          (betaCoeff : ℕ → ℂ) (signed : Bool),
          Real.exp (beta*L)≤(a:ℝ) → 2≤a →
          b≤2*a → (b:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
          (∀n∈Jbeta,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) →
          (∀n∈Jbeta,‖betaCoeff n‖≤1) →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma a b)
        let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
        let Csource := 1+6*Cbox*(2+Cphys+24*C1)
        let R_M : ℝ := L^C0/(2*Real.pi)
        ‖∫s in Set.Icc (-R_M) R_M,
          parityOriginalSignedWindowPsiMellinKernel434
            L Psi hPsiSmooth hPsiSupport s *
            (∑delta : Fin (sourceOrderedLabels 20
                (sourceActualSortedScales 20 d L) band slot).length → Bool,
                ∫freq in parityOriginalActualFullQFrequencyCube434 L,
                  parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
                    d L E band slot delta freq (2*Real.pi*s)
                    K Jbeta alpha betaCoeff signed)‖ ≤
          (Csource*Real.exp L*L^(-goal)) *
            (∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) := by
  obtain ⟨J,B,S,hBS,hOne⟩ :=
    parity_eventually_original_actual_quarter_fine_Bprime_fullQ_positive_anylog_common_precision434_four
      jQ goal target C0 K0 Cbox A R
      hTarget hK0Target hPrecision hK0 hCbox hA hR
      buf hSmooth hSupport hOne4 hCube
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hOne := hOne beta gamma hbeta hgamma
  filter_upwards [hOne,parity_eventually_original_cartesian_selected_e_odd_unit434,
    parity_eventually_odd_carrier434_four]
    with L hOneL hOdd hOddC
  rcases hOneL with ⟨hL32,hL6,hFam,hReserved,hOneRest⟩
  refine ⟨hL32,hL6,hFam,hReserved,?_⟩
  intro hL hFamily U V E hU hV hUV hUVhi hEscale hEone hVone
    band hb slot a b Jbeta prime betaCoeff signed
    hFineLow hTwo hUpper hExp hDyad hJ hBeta
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let alpha := restrictSequence K
    (b629ActualFineAlpha434 prime L S gamma a b)
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+6*Cbox*(2+Cphys+24*C1)
  have hSelected :
      ∀(delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool),
        ∀e∈parityOriginalHistoricalCauchyActiveESupport434
          d L E band slot delta,0<e := by
    intro delta e he
    exact (hOdd.2 band slot delta e (Finset.mem_filter.mp he).1).2.1
  have hK : ∀m∈K,(m:ℝ)≤2*U := by
    intro m hm
    exact (hDyad m hm).2.le
  have hN : ∀n∈Jbeta,(n:ℝ)≤3*V := by
    intro n hn
    have hn2 := (hJ n hn).2
    linarith
  have hC1 := parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
    A R buf hSmooth hSupport 1 hR
  have hC0 := parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
    A R buf hSmooth hSupport 0 hR
  have hLogTwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0≤Csource*Real.exp L*L^(-goal) := by
    dsimp [Csource,Cphys,C1,Cmoment]
    positivity
  have hPositive (rho : ℝ) (hrho : |rho|≤L^C0) :
      (∑delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool,
        ∫freq in parityOriginalActualFullQFrequencyCube434 L,
          ‖parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
            d L E band slot delta freq rho K Jbeta alpha betaCoeff signed‖) ≤
        Csource*Real.exp L*L^(-goal) := by
    have h := hOneRest hL hFamily U V E hU hV hUV hUVhi hEscale hEone hVone
      band hb slot rho hrho a b Jbeta prime a b betaCoeff signed
      hFineLow hTwo hUpper hExp hDyad hJ hBeta
    simpa only [d,K,alpha,C1,Cmoment,Cphys,Csource] using h
  have hBound := parity_original_actual_capfree_single_slot_restricted_Psi_Mellin_L1_bound434_four
    d L E U V C0 L (Csource*Real.exp L*L^(-goal))
    (by linarith : 0<L) rfl hU.le hV.le hC band slot hSelected hOddC
    K Jbeta alpha betaCoeff signed hK hN
    Psi hPsiSmooth hPsiSupport hPositive
  simpa only [d,K,alpha,C1,Cmoment,Cphys,Csource] using hBound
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
theorem parity_eventually_original_actual_quarter_b629_single_slot_full_Psi_Mellin_Q_anylog_common_precision434_four
    (jQ : ℕ) (goal target C0 K0 Cbox A R : ℝ)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : goal+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64) :
    ∃ H : ℕ, ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 128≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hL : 128≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (U V E : ℝ),
          0<U → 0<V → Real.exp L≤4*U*V → U*V≤Cbox*Real.exp L →
          E=U*L^(-K0) → 1≤E → 1≤V →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (a b : ℕ) (Jbeta : Finset ℕ) (prime : Bool)
          (betaCoeff : ℕ → ℂ) (signed : Bool),
          Real.exp (beta*L)≤(a:ℝ) → 2≤a →
          b≤2*a → (b:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
          (∀n∈Jbeta,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) →
          (∀n∈Jbeta,‖betaCoeff n‖≤1) →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma a b)
        let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
        let Csource := 1+6*Cbox*(2+Cphys+24*C1)
        let R_M : ℝ := L^C0/(2*Real.pi)
        let M_H := ∫s : ℝ, ‖s‖^H *
          ‖(𝓕 (parityOriginalLogCutoff434
            (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
        ‖∫s : ℝ,
          parityOriginalSignedWindowPsiMellinKernel434
            L Psi hPsiSmooth hPsiSupport s *
            (∑delta : Fin (sourceOrderedLabels 20
                (sourceActualSortedScales 20 d L) band slot).length → Bool,
                ∫freq in parityOriginalActualFullQFrequencyCube434 L,
                  parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
                    d L E band slot delta freq (2*Real.pi*s)
                    K Jbeta alpha betaCoeff signed)‖ ≤
          (Csource*(∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
           20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal) := by
  obtain ⟨H,hHigh⟩ :=
    parity_eventually_original_true_Ybox_capfree_single_slot_high_anylog_noUVlower434_four
      Cbox goal C0 hCbox hC0 Psi hPsiSmooth hPsiSupport
  obtain ⟨J,B,S,hBS,hLow⟩ :=
    parity_eventually_original_actual_quarter_b629_single_slot_restricted_Psi_Mellin_Q_anylog_common_precision434_four
      jQ goal target C0 K0 Cbox A R
      hTarget hK0Target hPrecision hK0 hCbox hA hR
      buf hSmooth hSupport hOne4 hCube Psi hPsiSmooth hPsiSupport
  refine ⟨H,J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hLow := hLow beta gamma hbeta hgamma
  have hSpos : 0<S := by
    have hh : (0:ℝ)≤(B:ℝ) := Nat.cast_nonneg _
    linarith [hBS]
  filter_upwards [hLow,hHigh,
      parity_eventually_original_actual_b629_K_fine_alpha_norm_one434
        S beta gamma hSpos hbeta hgamma,
      parity_eventually_original_cartesian_selected_e_odd_unit434,
      parity_eventually_odd_carrier434_four]
    with L hLowL hHighL hAlphaL hOdd hOddC
  rcases hLowL with ⟨hL32,hL6,hFamily,hReserved,hLowRest⟩
  rcases hHighL with ⟨hLone,hHighRest⟩
  refine ⟨hL32,hL6,hFamily,hReserved,?_⟩
  intro hL hFamily0 U V E hU hV hUV hUVhi hEscale hEone hVone
    band hBand slot a b Jbeta prime betaCoeff signed
    hFineLow hTwo hUpper hExp hDyad hJ hBeta
  classical
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let alpha := restrictSequence K
    (b629ActualFineAlpha434 prime L S gamma a b)
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+6*Cbox*(2+Cphys+24*C1)
  let R_M : ℝ := L^C0/(2*Real.pi)
  let M_H := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let M0 := ∫s : ℝ,
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let Dlow : ℝ := (Csource*Real.exp L*L^(-goal))*M0
  let Dhigh : ℝ := (20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
  have hLp : 0<L := by linarith
  have hSelected :
      ∀(delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool),
        ∀e∈parityOriginalHistoricalCauchyActiveESupport434
          d L E band slot delta,0<e := by
    intro delta e he
    exact (hOdd.2 band slot delta e (Finset.mem_filter.mp he).1).2.1
  have hK : ∀m∈K,(m:ℝ)≤2*U := by
    intro m hm
    exact (hDyad m hm).2.le
  have hN : ∀n∈Jbeta,(n:ℝ)≤3*V := by
    intro n hn
    have hN2 := (hJ n hn).2
    linarith
  have hAlpha : ∀m∈K,‖alpha m‖≤1 := by
    intro m hm
    have hPoint := hAlphaL prime a b hFineLow K m
    simpa only [alpha,restrictSequence,if_pos hm] using hPoint
  have hLowBound := hLowRest hL hFamily0 U V E hU hV hUV hUVhi
    hEscale hEone hVone band hBand slot a b Jbeta prime betaCoeff signed
    hFineLow hTwo hUpper hExp hDyad hJ hBeta
  have hHighBound := hHighRest U V hU hV hUVhi E signed band slot
    K Jbeta alpha betaCoeff hSelected hK hN hAlpha hBeta
  have hRm : 0≤R_M := by
    dsimp [R_M]
    exact div_nonneg (Real.rpow_nonneg hLp.le _) (by positivity)
  have hSource := parity_original_actual_capfree_single_slot_full_Psi_Mellin_from_low_high434_four
    d L E U V hLp rfl hU.le hV.le band slot hSelected hOddC K Jbeta hK hN
    alpha betaCoeff signed hAlpha hBeta Psi hPsiSmooth hPsiSupport
    L R_M Dlow Dhigh hRm
    (by simpa only [Dlow,M0,d,K,alpha,C1,Cmoment,Cphys,Csource,R_M]
        using hLowBound)
    (by simpa only [Dhigh,M_H,d,K,alpha,R_M]
        using hHighBound)
  dsimp only at hSource ⊢
  calc
    _ ≤ Dlow+Dhigh := by
      simpa only [d,K,alpha,R_M,M_H,C1,Cmoment,Cphys,Csource] using hSource
    _ = (Csource*M0+20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal) := by
      dsimp [Dlow,Dhigh]
      ring
    _ = _ := by rfl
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
theorem parity_eventually_original_signed_quarter_b629_fine_one_slot_Psi_Mellin_source_anylog_common_precision434_four
    (jQ : ℕ) (goal target C0 betaP K0 Cbox A R : ℝ)
    (hbetaP : 0<betaP)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ ≤ betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : goal+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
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
    ∃ H : ℕ, ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, (3:ℝ)^16≤L ∧ 128≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hL : 128≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (U V E : ℝ),
          0<U → 0<V → Real.exp L≤4*U*V → U*V≤Cbox*Real.exp L →
          E=U*L^(-K0) → 1≤E →
          E≤Real.exp ((1-betaP)*L) → 1≤V →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (a b : ℕ) (Jbeta : Finset ℕ) (prime : Bool)
          (betaCoeff : ℕ → ℂ) (signed : Bool),
          Real.exp (beta*L)≤(a:ℝ) → 2≤a →
          b≤2*a → (b:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
          (∀n∈Jbeta,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) →
          (∀n∈Jbeta,‖betaCoeff n‖≤1) →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma a b)
        let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
        let Csource := 1+6*Cbox*(2+Cphys+24*C1)
        let M_H := ∫s : ℝ, ‖s‖^H *
          ‖(𝓕 (parityOriginalLogCutoff434
            (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
        ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
            d L Psi K Jbeta alpha betaCoeff signed 0 ⌊2*Real.exp L⌋₊‖ ≤
          (4+Csource*(∫s : ℝ,
              ‖(𝓕 (parityOriginalLogCutoff434
                (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
           20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal) := by
  obtain ⟨H,J,B,S,hBS,hFull⟩ :=
    parity_eventually_original_actual_quarter_b629_single_slot_full_Psi_Mellin_Q_anylog_common_precision434_four
      jQ goal target C0 K0 Cbox A R
      hC0 hTarget hK0Target hPrecision hK0 hCbox hA hR
      buf hSmooth hSupport hOne4 hCube Psi hPsiSmooth hPsiSupport
  refine ⟨H,J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hFull := hFull beta gamma hbeta hgamma
  have hSpos : 0<S := by
    have hh : (0:ℝ)≤(B:ℝ) := Nat.cast_nonneg _
    linarith [hBS]
  filter_upwards [hFull,
      parity_eventually_original_signed_source_to_actual_capfree_Psi_Mellin_Bprime_quarter434_four
        betaP goal hbetaP jQ hBand,
      parity_eventually_original_actual_b629_K_fine_alpha_norm_one434
        S beta gamma hSpos hbeta hgamma,
      parity_eventually_original_cartesian_selected_e_odd_unit434,
      eventually_ge_atTop ((3:ℝ)^16),
      parity_eventually_odd_carrier434_four]
    with L hFullL hSourceL hAlphaL hOdd hBig hOddC
  rcases hFullL with ⟨hL32,hL6,hFam,hReserved,hFullRest⟩
  rcases hSourceL with ⟨hSourceBig,hSourceReserved,hSourceRest⟩
  refine ⟨hBig,hL32,hL6,hFam,hReserved,?_⟩
  intro hL hFamily U V E hU hV hUV hUVhi hEscale hEone hEupper hVone
    band hBandSlot slot a b Jbeta prime betaCoeff signed
    hFineLow hTwo hUpper hExp hDyad hJ hBeta
  classical
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let alpha := restrictSequence K
    (b629ActualFineAlpha434 prime L S gamma a b)
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cphys := 250*Cbox*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+6*Cbox*(2+Cphys+24*C1)
  let M_H := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let M0 := ∫s : ℝ,
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let X : ℂ := parityOriginalShiftTwoSignedBilinearMellinSource434Four
    d L Psi K Jbeta alpha betaCoeff signed 0 ⌊2*Real.exp L⌋₊
  let Z : ℂ := parityOriginalActualPsiMellinCapfreeBprimeQBox434Four
    d L E band slot Psi hPsiSmooth hPsiSupport K Jbeta alpha betaCoeff signed L
  have hLp : 0<L := by linarith
  have hSelected :
      ∀(delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool),
        ∀e∈parityOriginalHistoricalCauchyActiveESupport434
          d L E band slot delta,0<e := by
    intro delta e he
    exact (hOdd.2 band slot delta e (Finset.mem_filter.mp he).1).2.1
  have hK : ∀m∈K,(m:ℝ)≤2*U := by
    intro m hm
    exact (hDyad m hm).2.le
  have hN : ∀n∈Jbeta,(n:ℝ)≤3*V := by
    intro n hn
    have hh := (hJ n hn).2
    linarith
  have hAlpha : ∀m∈K,‖alpha m‖≤1 := by
    intro m hm
    have hPoint := hAlphaL prime a b hFineLow K m
    simpa only [alpha,restrictSequence,if_pos hm] using hPoint
  have hFullBound := hFullRest hL hFamily U V E hU hV hUV hUVhi
    hEscale hEone hVone band hBandSlot slot a b Jbeta prime betaCoeff signed
    hFineLow hTwo hUpper hExp hDyad hJ hBeta
  have hFubini := parity_original_actual_capfree_single_slot_full_Psi_Mellin_Q_swap434_four
    d L E U V hLp rfl hU.le hV.le band slot hSelected hOddC K Jbeta hK hN
    alpha betaCoeff signed hAlpha hBeta Psi hPsiSmooth hPsiSupport L
  have hZ : ‖Z‖≤ (Csource*M0+20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal) := by
    change ‖parityOriginalActualPsiMellinCapfreeBprimeQBox434Four
      d L E band slot Psi hPsiSmooth hPsiSupport K Jbeta alpha betaCoeff signed L‖ ≤
      (Csource*M0+20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)
    rw [hFubini]
    simpa only [d,K,alpha,C1,Cmoment,Cphys,Csource,M_H,M0] using hFullBound
  have hCmp := hSourceRest band hBandSlot E U V hEone hEupper
    hU hV hUV Psi hPsiSet hPsiSmooth hPsiPos hPsiLe
    slot K Jbeta alpha betaCoeff 1 1
    (by norm_num) (by norm_num) hAlpha hBeta
    (by intro m hm; exact (hDyad m hm).2)
    (by intro n hn; exact (hJ n hn).2) signed
  have hXZ : ‖X-Z‖≤4*Real.exp L*L^(-goal) := by
    simpa only [X,Z,d,K,alpha,one_mul,mul_one] using hCmp
  have hTri : ‖X‖≤‖X-Z‖+‖Z‖ := by
    have hh := norm_add_le (X-Z) Z
    simpa only [sub_add_cancel] using hh
  calc
    _ ≤ ‖X-Z‖+‖Z‖ := hTri
    _ ≤ 4*Real.exp L*L^(-goal)+
       (Csource*M0+20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal) :=
        add_le_add hXZ hZ
    _ = (4+Csource*M0+20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal) := by ring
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
set_option maxHeartbeats 5000000
/-- Literal original physical quarter dyads for a rectangle. The carrier is independent
of sharp tests, proxy values, factor orientations and parity signs. -/
def parityOriginalSourceRectangleDyads434Four (L : ℝ) (a b c e Y : ℕ) : Finset (ℕ×ℕ) :=
  (parityOriginalActualTypeIIDyadicPairScales434
    (parityOriginalTypeIIPhysicalPairs434Four (Finset.Icc a b) (Finset.Icc c e) Y)).filter
      (parityOriginalTypeIIQuarterProductGate434Four L)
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
set_option maxHeartbeats 5000000
/-- An actual stage of the original Parity source, including both factor orders. -/
def parityOriginalFullCellPairStage434Four
    (proxyM proxyN primeM primeN : Bool)
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (S gammaM gammaN : ℝ)
    (a b c e Y : ℕ) : ℂ :=
  parityOriginalParityBilinearSource434Four d L rho Psi (Finset.Icc a b) (Finset.Icc c e)
    (parityOriginalFullCellCoefficient434 proxyM primeM L S gammaM a b)
    (parityOriginalFullCellCoefficient434 proxyN primeN L S gammaN c e) Y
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
set_option maxHeartbeats 5000000
theorem parity_original_parity_source_coeff_congr434_four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (K J : Finset ℕ)
    (alpha beta alpha' beta' : ℕ → ℂ) (Y : ℕ)
    (hAlpha : ∀m∈K,alpha m=alpha' m) (hBeta : ∀n∈J,beta n=beta' n) :
    parityOriginalParityBilinearSource434Four d L rho Psi K J alpha beta Y =
      parityOriginalParityBilinearSource434Four d L rho Psi K J alpha' beta' Y := by
  unfold parityOriginalParityBilinearSource434Four
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hprod := (Finset.mem_filter.mp hz).1
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hprod
  rw [hAlpha z.1 hm,hBeta z.2 hn]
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
set_option maxHeartbeats 5000000
/-- Both genuine parity projections inherit the exact signed quarter-source identity. -/
theorem parity_original_parity_positive_Icc_eq_quarter_nested_sources434_four
    (d : ℕ) (L rho : ℝ) (hL : 0<L) (Psi : ℝ → ℝ)
    (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (a b c e Y : ℕ) (ha : 0<a) (hc : 0<c) (alpha beta : ℕ → ℂ) :
    parityOriginalParityBilinearSource434Four d L rho Psi
      (Finset.Icc a b) (Finset.Icc c e) alpha beta Y =
    ∑ scale ∈ parityOriginalSourceRectangleDyads434Four L a b c e Y,
      parityOriginalParityBilinearSource434Four d L rho Psi
        (Finset.Icc (max a scale.1) (min b (2*scale.1-1)))
        (Finset.Icc (max c scale.2) (min e (2*scale.2-1))) alpha beta Y := by
  rw [parity_original_parity_bilinear_eq_signed_mellin_projection434_four d L rho hL]
  rw [parity_original_signed_positive_Icc_eq_quarter_nested_sources434_four
    d L Psi hL.le hPsi a b c e Y ha hc alpha beta false 0,
    parity_original_signed_positive_Icc_eq_quarter_nested_sources434_four
    d L Psi hL.le hPsi a b c e Y ha hc alpha beta true 0]
  rw [Finset.mul_sum,←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro scale hs
  exact (parity_original_parity_bilinear_eq_signed_mellin_projection434_four
    d L rho hL Psi _ _ alpha beta Y).symm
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
set_option maxHeartbeats 5000000
/-- Every sharp/proxy stage is reconstructed over the SAME actual physical quarter
family, including terms introduced by a proxy where a sharp test vanishes. -/
theorem parity_original_fullcell_pair_stage_eq_quarter_cuts434_four
    (proxyM proxyN primeM primeN : Bool)
    (d : ℕ) (L rho : ℝ) (hL : 0<L) (Psi : ℝ → ℝ)
    (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (S gammaM gammaN : ℝ) (a b c e Y : ℕ) (ha : 0<a) (hc : 0<c) :
    parityOriginalFullCellPairStage434Four proxyM proxyN primeM primeN
      d L rho Psi S gammaM gammaN a b c e Y =
    ∑ scale ∈ parityOriginalSourceRectangleDyads434Four L a b c e Y,
      parityOriginalFullCellPairStage434Four proxyM proxyN primeM primeN
        d L rho Psi S gammaM gammaN
        (max a scale.1) (min b (2*scale.1-1))
        (max c scale.2) (min e (2*scale.2-1)) Y := by
  unfold parityOriginalFullCellPairStage434Four
  rw [parity_original_parity_positive_Icc_eq_quarter_nested_sources434_four
    d L rho hL Psi hPsi a b c e Y ha hc]
  apply Finset.sum_congr rfl
  intro scale hs
  apply parity_original_parity_source_coeff_congr434_four
  · intro m hm
    exact parity_original_fullcell_coefficient_nested_eq434
      proxyM primeM L S gammaM a b _ _ m (le_max_left _ _) (min_le_left _ _) hm
  · intro n hn
    exact parity_original_fullcell_coefficient_nested_eq434
      proxyN primeN L S gammaN c e _ _ n (le_max_left _ _) (min_le_left _ _) hn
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
set_option maxHeartbeats 5000000
/-- Explicit number of distinct source dyads in every stage of one actual rectangle. -/
theorem parity_original_source_rectangle_dyads_card434_four
    (L : ℝ) (a b c e Y : ℕ) :
    (parityOriginalSourceRectangleDyads434Four L a b c e Y).card ≤
      (Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1) := by
  exact parity_original_actual_quarter_Icc_dyadic_card_le_log_sq434_four a b c e Y L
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
set_option maxHeartbeats 5000000
/-- Finite norm summation on actual source differences. The analytic premise here is
discharged by the common-precision theorem in the following production module. -/
theorem parity_original_fullcell_pair_difference_sum_bound434_four
    (proxyM proxyN proxyM' proxyN' primeM primeN : Bool)
    (d : ℕ) (L rho : ℝ) (hL : 0<L) (Psi : ℝ → ℝ)
    (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (S gammaM gammaN : ℝ) (a b c e Y : ℕ) (ha : 0<a) (hc : 0<c)
    (M : ℝ)
    (hEach : ∀ scale ∈ parityOriginalSourceRectangleDyads434Four L a b c e Y,
      ‖parityOriginalFullCellPairStage434Four proxyM proxyN primeM primeN
          d L rho Psi S gammaM gammaN
          (max a scale.1) (min b (2*scale.1-1)) (max c scale.2) (min e (2*scale.2-1)) Y -
        parityOriginalFullCellPairStage434Four proxyM' proxyN' primeM primeN
          d L rho Psi S gammaM gammaN
          (max a scale.1) (min b (2*scale.1-1)) (max c scale.2) (min e (2*scale.2-1)) Y‖ ≤ M) :
    ‖parityOriginalFullCellPairStage434Four proxyM proxyN primeM primeN
        d L rho Psi S gammaM gammaN a b c e Y -
      parityOriginalFullCellPairStage434Four proxyM' proxyN' primeM primeN
        d L rho Psi S gammaM gammaN a b c e Y‖ ≤
      ((parityOriginalSourceRectangleDyads434Four L a b c e Y).card:ℝ)*M := by
  rw [parity_original_fullcell_pair_stage_eq_quarter_cuts434_four
    proxyM proxyN primeM primeN d L rho hL Psi hPsi S gammaM gammaN a b c e Y ha hc,
    parity_original_fullcell_pair_stage_eq_quarter_cuts434_four
    proxyM' proxyN' primeM primeN d L rho hL Psi hPsi S gammaM gammaN a b c e Y ha hc,
    ←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ scale ∈ parityOriginalSourceRectangleDyads434Four L a b c e Y,
      ‖parityOriginalFullCellPairStage434Four proxyM proxyN primeM primeN
          d L rho Psi S gammaM gammaN
          (max a scale.1) (min b (2*scale.1-1)) (max c scale.2) (min e (2*scale.2-1)) Y -
        parityOriginalFullCellPairStage434Four proxyM' proxyN' primeM primeN
          d L rho Psi S gammaM gammaN
          (max a scale.1) (min b (2*scale.1-1)) (max c scale.2) (min e (2*scale.2-1)) Y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _scale ∈ parityOriginalSourceRectangleDyads434Four L a b c e Y, M :=
      Finset.sum_le_sum hEach
    _ = _ := by simp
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
set_option maxHeartbeats 2500000
/-- Original source lower physical factor endpoints imply the TRUE
scale lower gates for EVERY actually attained dyadic pair. The
factor-two rounding slack is paid at a fixed eventual L threshold. -/
theorem parity_eventually_original_actual_quarter_dyads_source_lower434_four
    (bstar : ℝ) (hbstar : 0<bstar) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (a b c e Y : ℕ)
        (ha : Real.exp (2*bstar*L)≤(a:ℝ))
        (hc : Real.exp (2*bstar*L)≤(c:ℝ))
        (scale : ℕ×ℕ),
        scale ∈ parityOriginalActualTypeIIDyadicPairScales434
          (parityOriginalTypeIIPhysicalPairs434Four
            (Finset.Icc a b) (Finset.Icc c e) Y) →
        Real.exp (bstar*L)≤(scale.1:ℝ) ∧
        Real.exp (bstar*L)≤(scale.2:ℝ) := by
  filter_upwards [eventually_ge_atTop (Real.log 2/bstar)] with L hLarge
  have hExp : (2:ℝ)≤Real.exp (bstar*L) := by
    have hLog := (div_le_iff₀ hbstar).mp hLarge
    have hE := Real.exp_le_exp.mpr hLog
    simpa [mul_comm,Real.exp_log (by norm_num : (0:ℝ)<2)] using hE
  intro a b c e Y ha hc scale hs
  obtain ⟨z,hz,hScale⟩ := Finset.mem_image.mp hs
  have hPhysical : z ∈ (Finset.Icc a b).product (Finset.Icc c e) := by
    have hh := hz
    simp only [parityOriginalTypeIIPhysicalPairs434Four,Finset.mem_filter] at hh
    exact hh.1
  have hm := (Finset.mem_product.mp hPhysical).1
  have hn := (Finset.mem_product.mp hPhysical).2
  have hmLow : Real.exp (2*bstar*L)≤(z.1:ℝ) := by
    have hh : a≤z.1 := (Finset.mem_Icc.mp hm).1
    exact ha.trans (by exact_mod_cast hh)
  have hnLow : Real.exp (2*bstar*L)≤(z.2:ℝ) := by
    have hh : c≤z.2 := (Finset.mem_Icc.mp hn).1
    exact hc.trans (by exact_mod_cast hh)
  have hFirst := congrArg Prod.fst hScale
  have hSecond := congrArg Prod.snd hScale
  exact parity_original_actual_quarter_dyad_lower_scales_from_factors434
    bstar L hbstar hExp z.1 z.2 scale.1 scale.2
    hFirst hSecond hmLow hnLow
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
set_option maxHeartbeats 2200000
/-- For EVERY physically attained quarter dyadic pair cut of the
actual original positive factor support, the original source
E=U L^-K0 is simultaneously legal: U,V>=1 and
1<=E<=exp((1-betaP)L). This uses TRUE source factor lower slack
exp(2bstar L), true quarter product UV<=4exp L, and existing
native source geometry with fixed Cbox=4. No new E hypothesis. -/
theorem parity_eventually_original_actual_quarter_dyad_every_E_legal434_four
    (betaP bstar K0 : ℝ)
    (hbetaP : 0<betaP) (hbstar : 2*betaP≤bstar)
    (hK0 : 0≤K0) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (a b c e Y : ℕ)
        (ha : Real.exp (2*bstar*L)≤(a:ℝ))
        (hc : Real.exp (2*bstar*L)≤(c:ℝ))
        (scale : ℕ×ℕ),
        scale ∈ (parityOriginalActualTypeIIDyadicPairScales434
          (parityOriginalTypeIIPhysicalPairs434Four
            (Finset.Icc a b) (Finset.Icc c e) Y)).filter
          (parityOriginalTypeIIQuarterProductGate434Four L) →
        1≤(scale.1:ℝ) ∧ 1≤(scale.2:ℝ) ∧
        1≤(scale.1:ℝ)*L^(-K0) ∧
        (scale.1:ℝ)*L^(-K0)≤Real.exp ((1-betaP)*L) := by
  have hBstar : 0<bstar := by linarith
  have hLower := parity_eventually_original_actual_quarter_dyads_source_lower434_four
    bstar hBstar
  have hWindow := parity_eventually_original_TypeII_source_UV_full_E_window434
    9 betaP bstar K0 (by norm_num) hbetaP hbstar hK0
  filter_upwards [hLower,hWindow] with L hL hW
  refine ⟨hW.1,?_⟩
  intro a b c e Y ha hc scale hs
  have hAttained := (Finset.mem_filter.mp hs).1
  have hQuarter := (Finset.mem_filter.mp hs).2
  have hScales := hL a b c e Y ha hc scale hAttained
  exact hW.2 (scale.1:ℝ) (scale.2:ℝ)
    hScales.1 hScales.2 hQuarter.2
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
set_option maxHeartbeats 4800000
/-- All geometric, source E and legal fine interval conditions
needed by original one-fine, one-slot quarter-UV b629 TypeII are
TRUE for EACH attained physical dyadic pair, given fixed original
positive factor margin. No signed Fourier/Q or external family
estimate is claimed here. -/
theorem parity_eventually_original_actual_quarter_cut_all_numeric_gates434_four
    (beta betaP bstar K0 : ℝ)
    (hbetaP : 0<betaP) (hbstar : 2*betaP≤bstar)
    (hBeta : beta≤2*bstar) (hK0 : 0≤K0) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (a b c e Y : ℕ)
        (ha : Real.exp (2*bstar*L)≤(a:ℝ))
        (hc : Real.exp (2*bstar*L)≤(c:ℝ))
        (hab : b≤2*a) (hExpB : (b:ℝ)≤Real.exp (2*L))
        (scale : ℕ×ℕ),
        scale ∈ (parityOriginalActualTypeIIDyadicPairScales434
          (parityOriginalTypeIIPhysicalPairs434Four
            (Finset.Icc a b) (Finset.Icc c e) Y)).filter
          (parityOriginalTypeIIQuarterProductGate434Four L) →
        let U : ℝ := scale.1
        let V : ℝ := scale.2
        let E : ℝ := U*L^(-K0)
        let ac : ℕ := max a scale.1
        let bc : ℕ := min b (2*scale.1-1)
        let Jcut : Finset ℕ := Finset.Icc (max c scale.2) (min e (2*scale.2-1))
        0<U ∧ 0<V ∧ Real.exp L≤4*U*V ∧ U*V≤9*Real.exp L ∧
        1≤E ∧ E≤Real.exp ((1-betaP)*L) ∧ 1≤V ∧
        Real.exp (beta*L)≤(ac:ℝ) ∧ 2≤ac ∧ bc≤2*ac ∧
        (bc:ℝ)≤Real.exp (2*L) ∧
        (∀m∈Finset.Icc ac bc,U≤(m:ℝ) ∧ (m:ℝ)<2*U) ∧
        (∀n∈Jcut,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) := by
  have hbstarPos : 0<bstar := by linarith
  have hTwoBstar : 0<2*bstar := by linarith
  have hWin := parity_eventually_original_actual_quarter_dyad_every_E_legal434_four
    betaP bstar K0 hbetaP hbstar hK0
  filter_upwards [hWin,eventually_ge_atTop (Real.log 2/(2*bstar))]
    with L hWindow hLarge
  have hExp2 : (2:ℝ)≤Real.exp (2*bstar*L) := by
    have hh := (div_le_iff₀ hTwoBstar).mp hLarge
    have hp := Real.exp_le_exp.mpr hh
    simpa [mul_comm,Real.exp_log (by norm_num : (0:ℝ)<2)] using hp
  intro a b c e Y ha hc hab hExpB scale hs
  have hProduct := (Finset.mem_filter.mp hs).2
  have hW := hWindow.2 a b c e Y ha hc scale hs
  have ha2 : 2≤a := by
    exact_mod_cast hExp2.trans ha
  have hLow : Real.exp (beta*L)≤((max a scale.1:ℕ):ℝ) :=
    parity_original_actual_quarter_cut_fine_lower434
      L bstar beta a scale.1 (by linarith [hWindow.1]) hBeta ha
  have hCut2 : 2 ≤ max a scale.1 := by omega
  have hCut2a : min b (2*scale.1-1)≤2*(max a scale.1) := by omega
  have hCutExp : ((min b (2*scale.1-1):ℕ):ℝ)≤Real.exp (2*L) := by
    have hh : min b (2*scale.1-1)≤b := min_le_left _ _
    have hCast : ((min b (2*scale.1-1):ℕ):ℝ)≤(b:ℝ) := by
      exact_mod_cast hh
    exact hCast.trans hExpB
  dsimp
  refine ⟨by linarith [hW.1],by linarith [hW.2.1],
    hProduct.1.le,hProduct.2,hW.2.2.1,hW.2.2.2,
    hW.2.1,hLow,hCut2,hCut2a,hCutExp,?_,?_⟩
  · have hScalePos : 0<scale.1 := by
      have hR : (0:ℝ)<(scale.1:ℝ) := by linarith [hW.1]
      exact_mod_cast hR
    exact parity_original_actual_quarter_cut_m_dyad_bounds434 a b scale.1 hScalePos
  · exact parity_original_actual_quarter_cut_n_dyad_bounds434 c e scale.2
end Green64Analytic.Parity
end
end
