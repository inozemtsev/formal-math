module

public import Green64.Library.Sieve.Foundations.Part042
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part041

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part042` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 1100000
/-- EXACT one original reserved-Q slot historical Ybox Cauchy sum
is identical to the cap-free Bprime source at EVERY real rho and
all original Boolean allocations and native N-dimensional Q cubes.
This per-slot identity (unlike the full all-slot complex sum)
can be composed directly with the original Parity(4.7) pre-Cauchy
one-slot comparison. Positive selected e and actual K/J support
are explicit use-site constraints. Y0 is NOT exchanged pointwise. -/
theorem parity_original_true_Ybox_single_slot_Q_hist_eq_capfree434_four
    (d : ℕ) (L E U V : ℝ) (hL : 0<L)
    (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (hSelected : ∀ (delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool),
      ∀e∈parityOriginalHistoricalCauchyActiveESupport434
        d L E band slot delta,0<e)
    (hC : parityOriginalOddCarrier434Four d L)
    (K J : Finset ℕ) (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V)
    (alpha beta : ℕ → ℂ) (signed : Bool) (rho T : ℝ) :
    (∑delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool,
      ∫xi in parityOriginalActualFullQFrequencyCube434 T,
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta xi rho K J alpha beta signed
          (Nat.ceil (6*U*V))) =
    (∑delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool,
      ∫xi in parityOriginalActualFullQFrequencyCube434 T,
        parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
          d L E band slot delta xi rho K J alpha beta signed) := by
  classical
  apply Finset.sum_congr rfl
  intro delta hdelta
  apply integral_congr_ae
  filter_upwards [] with xi
  exact parity_original_historical_selected_Q_Cauchy_box_eq_no_u_cap434_four
    d L E U V hL hU hV band slot delta xi rho
    K J alpha beta signed (hSelected delta) hC hK hJ
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 1100000
/-- Same exact single-slot physical identity AFTER the complex
high-|s| Mellin integration, retaining genuine 2πs and Q measure.
This is used to obtain an actual one-slot high-s O_A bound, not
only a bound for the sum of twenty complex reserved Q slots. -/
theorem parity_original_true_Ybox_single_slot_high_hist_eq_capfree434_four
    (d : ℕ) (L E U V : ℝ) (hL : 0<L)
    (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (hSelected : ∀ (delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool),
      ∀e∈parityOriginalHistoricalCauchyActiveESupport434
        d L E band slot delta,0<e)
    (hC : parityOriginalOddCarrier434Four d L)
    (K J : Finset ℕ) (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V)
    (alpha beta : ℕ → ℂ) (signed : Bool)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (R T : ℝ) :
    (∫s in {s : ℝ | R≤‖s‖},
      parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
      (∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalCauchyAtDelta434Four
            d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed (Nat.ceil (6*U*V)))) =
    (∫s in {s : ℝ | R≤‖s‖},
      parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
      (∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
            d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed)) := by
  apply integral_congr_ae
  filter_upwards [] with s
  exact congrArg (fun z : ℂ =>
    parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s*z)
    (parity_original_true_Ybox_single_slot_Q_hist_eq_capfree434_four
      d L E U V hL hU hV band slot hSelected hC K J hK hJ
      alpha beta signed (2*Real.pi*s) T)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 1800000
/-- For ONE actual original reserved Q slot, the cap-free Bprime Q
Fourier integral summed over its Boolean allocations is strongly
measurable in real Mellin s and uniformly dominated by its OWN
positive Ybox=ceil(6UV) B590 shifted-divisor arithmetic mass.
The proof uses literal selected-Q e positivity, source rho/Q joint
continuity and original e/n historical↔capfree equality, never a
complex cancellation between distinct reserved slots. -/
theorem parity_original_true_Ybox_capfree_single_slot_Mellin_meas_tau_bound434_four
    (d : ℕ) (L E U V : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (hSelected : ∀ (delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool),
      ∀e∈parityOriginalHistoricalCauchyActiveESupport434
        d L E band slot delta,0<e)
    (hC : parityOriginalOddCarrier434Four d L)
    (K J : Finset ℕ) (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V)
    (alpha beta : ℕ → ℂ) (signed : Bool)
    (hAlpha : ∀m∈K,‖alpha m‖≤1)
    (hBeta : ∀n∈J,‖beta n‖≤1) (T : ℝ) :
    let B : ℝ → ℂ := fun s =>
      ∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
            d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed
    let M : ℝ := ∑delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool,
      ∫xi in parityOriginalActualFullQFrequencyCube434 T,
        ∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
          ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
            d L E u signed band slot delta xi‖ *
          ((4*u+1).divisors.card:ℝ)
    AEStronglyMeasurable B ∧ 0≤M ∧ ∀s:ℝ,‖B s‖≤M := by
  classical
  let n := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length
  let B : ℝ → ℂ := fun s =>
    ∑delta : Fin n → Bool,
      ∫xi in parityOriginalActualFullQFrequencyCube434 T,
        parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
          d L E band slot delta xi (2*Real.pi*s) K J alpha beta signed
  let M : ℝ := ∑delta : Fin n → Bool,
    ∫xi in parityOriginalActualFullQFrequencyCube434 T,
      ∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
        ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
          d L E u signed band slot delta xi‖ *
          ((4*u+1).divisors.card:ℝ)
  have hJoint (delta : Fin n → Bool) :=
    parity_original_actual_capfree_Bprime_joint_rho_Q_continuous434_four
      d L E U V hL hd hU hV band slot delta (hSelected delta) hC
      K J alpha beta signed hK hJ
  have hMeasRho : StronglyMeasurable (fun rho : ℝ =>
      ∑delta : Fin n → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
            d L E band slot delta xi rho K J alpha beta signed) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro delta hdelta
    exact (hJoint delta).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Fin n → ℝ)).restrict
        (parityOriginalActualFullQFrequencyCube434 T))
  have hMeas : AEStronglyMeasurable B :=
    (hMeasRho.comp_measurable
      (by fun_prop : Measurable (fun s : ℝ => 2*Real.pi*s))).aestronglyMeasurable
  have hM : 0≤M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro delta hdelta
    apply integral_nonneg
    intro xi
    apply Finset.sum_nonneg
    intro u hu
    positivity
  have hBound (s : ℝ) : ‖B s‖≤M := by
    have hHistory (delta : Fin n → Bool) :=
      parity_original_historical_Cauchy_Qcube_rho_tau_bound_lean434_four
        d L E hL hd band slot delta K J alpha beta signed
        (Nat.ceil (6*U*V)) (2*Real.pi*s) T 1 1
        (by norm_num) (by norm_num) hAlpha hBeta
    have hEq := parity_original_true_Ybox_single_slot_Q_hist_eq_capfree434_four
      d L E U V hL hU hV band slot hSelected hC K J hK hJ
      alpha beta signed (2*Real.pi*s) T
    dsimp [B]
    rw [←hEq]
    calc
      _ ≤ ∑delta : Fin n → Bool,
        ‖∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalCauchyAtDelta434Four
            d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed (Nat.ceil (6*U*V))‖ := norm_sum_le _ _
      _ ≤ ∑delta : Fin n → Bool,
        (∫xi in parityOriginalActualFullQFrequencyCube434 T,
          ∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
            ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
              d L E u signed band slot delta xi‖ *
              ((4*u+1).divisors.card:ℝ)) := by
          apply Finset.sum_le_sum
          intro delta hdelta
          simpa only [one_mul] using hHistory delta
      _ = M := by rfl
  change AEStronglyMeasurable B ∧ 0≤M ∧ ∀s:ℝ,‖B s‖≤M
  exact ⟨hMeas,hM,hBound⟩
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 1400000
/-- For ONE chosen original reserved Q slot (the one required by
Parity's pre-Cauchy source theorem), the genuine full REAL Ψ-Mellin
complex norm of the actual capfree Bprime is at most its low-Icc
plus high-|s| bounds. The actual Bochner integrability and strong
measurability come from the native selected-e physical Ybox Cauchy
source, the one-slot Q arithmetic τ majorant, and true joint
Mellin×Q continuity: no assumed hMeas, no cancellation with the
19 other complex reserved slots. Both parts use the same capfree
Bprime at each real rho=2πs. -/
theorem parity_original_actual_capfree_single_slot_full_Psi_Mellin_from_low_high434_four
    (d : ℕ) (L E U V : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (hSelected : ∀ (delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool),
      ∀e∈parityOriginalHistoricalCauchyActiveESupport434
        d L E band slot delta,0<e)
    (hC : parityOriginalOddCarrier434Four d L)
    (K J : Finset ℕ) (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V)
    (alpha beta : ℕ → ℂ) (signed : Bool)
    (hAlpha : ∀m∈K,‖alpha m‖≤1)
    (hBeta : ∀n∈J,‖beta n‖≤1)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (T R Dlow Dhigh : ℝ) (hR : 0≤R)
    (hLow :
      ‖∫s in Set.Icc (-R) R,
        parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
        (∑delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool,
          ∫xi in parityOriginalActualFullQFrequencyCube434 T,
            parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
              d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed)‖≤Dlow)
    (hHigh :
      ‖∫s in {s : ℝ | R≤‖s‖},
        parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
        (∑delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool,
          ∫xi in parityOriginalActualFullQFrequencyCube434 T,
            parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
              d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed)‖≤Dhigh) :
    ‖∫s : ℝ,
      parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
      (∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
            d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed)‖≤Dlow+Dhigh := by
  classical
  let B : ℝ → ℂ := fun s =>
    ∑delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool,
      ∫xi in parityOriginalActualFullQFrequencyCube434 T,
        parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
          d L E band slot delta xi (2*Real.pi*s) K J alpha beta signed
  let M : ℝ := ∑delta : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → Bool,
    ∫xi in parityOriginalActualFullQFrequencyCube434 T,
      ∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
        ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
          d L E u signed band slot delta xi‖ *
        ((4*u+1).divisors.card:ℝ)
  have hSource := parity_original_true_Ybox_capfree_single_slot_Mellin_meas_tau_bound434_four
    d L E U V hL hd hU hV band slot hSelected hC K J hK hJ
    alpha beta signed hAlpha hBeta T
  rcases hSource with ⟨hMeas,hMnonneg,hBound⟩
  have h := parity_original_true_Psi_Mellin_full_norm_le_parts434
    L Psi hSmooth hSupport R hR B hMeas M hMnonneg hBound
    Dlow Dhigh hLow hHigh
  simpa only [B,M] using h
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 2100000
/-- LITERAL original one reserved-Q-slot cap-free Bprime SOURCE
Parity(4.7) with original Q-OUTER Lebesgue product box and full real
Ψ-Mellin INNER integral is exactly the same COMPLEX number as the
full real Ψ-Mellin OUTER of the single-slot sum of Q-integrated
Bprime. Uses the true historical Ybox=ceil6UV, genuine 2πs,
original selected/skipped Q labels, source P/W1/e and finite
Bochner Fubini integrability dominated by Schwartz×shifted τ.
No fictitious measure normalization, duplicated selected Q gate or
complex cancellation of distinct reserved slots. -/
theorem parity_original_actual_capfree_single_slot_full_Psi_Mellin_Q_swap434_four
    (d : ℕ) (L E U V : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (hSelected : ∀ (delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool),
      ∀e∈parityOriginalHistoricalCauchyActiveESupport434
        d L E band slot delta,0<e)
    (hC : parityOriginalOddCarrier434Four d L)
    (K J : Finset ℕ) (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V)
    (alpha beta : ℕ → ℂ) (signed : Bool)
    (hAlpha : ∀m∈K,‖alpha m‖≤1)
    (hBeta : ∀n∈J,‖beta n‖≤1)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (T : ℝ) :
    parityOriginalActualPsiMellinCapfreeBprimeQBox434Four
      d L E band slot Psi hSmooth hSupport K J alpha beta signed T =
    ∫s : ℝ,
      parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
        (∑delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool,
          ∫xi in parityOriginalActualFullQFrequencyCube434 T,
            parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
              d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed) := by
  classical
  let n := (sourceOrderedLabels 20 (sourceActualSortedScales 20 d L) band slot).length
  let Ybox := Nat.ceil (6*U*V)
  let Kpsi : ℝ → ℂ := parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport
  have hHistory := parity_original_actual_historical_Psi_Mellin_Ybox_eq_capfree434_four
    d L E U V hL hU hV band slot hSelected hC K J hK hJ
    Psi hSmooth hSupport alpha beta signed T
  have hSwap := parity_original_historical_single_slot_full_Psi_Mellin_Q_Fubini434_four
    d L E hL hd band slot K J alpha beta signed Ybox T 1 1
    (by norm_num) (by norm_num) hAlpha hBeta Psi hSmooth hSupport
  have hInt (s : ℝ) (delta : Fin n → Bool) :
      IntegrableOn (fun xi : Fin n → ℝ =>
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta xi (2*Real.pi*s) K J alpha beta signed Ybox)
        (parityOriginalActualFullQFrequencyCube434 T) := by
    have hMap : Continuous (fun xi : Fin n → ℝ => (2*Real.pi*s,xi)) :=
      continuous_const.prodMk continuous_id
    have hCont :=
      (parity_original_historical_Cauchy_joint_mellin_Q_continuous434_four
        d L E hL hd band slot delta K J alpha beta signed Ybox).comp hMap
    exact hCont.continuousOn.integrableOn_compact
      (parity_original_true_full_Q_frequency_cube_compact434 T)
  have hExchange (s : ℝ) :
      (∫xi in parityOriginalActualFullQFrequencyCube434 T,
        Kpsi s * (∑delta : Fin n → Bool,
          parityOriginalHistoricalCauchyAtDelta434Four
            d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed Ybox)) =
      Kpsi s * (∑delta : Fin n → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalCauchyAtDelta434Four
            d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed Ybox) := by
    rw [integral_const_mul]
    rw [integral_finset_sum]
    intro delta hdelta
    exact hInt s delta
  have hEQ (s : ℝ) :
      (∑delta : Fin n → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalCauchyAtDelta434Four
            d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed Ybox) =
      (∑delta : Fin n → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
            d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed) :=
    parity_original_true_Ybox_single_slot_Q_hist_eq_capfree434_four
      d L E U V hL hU hV band slot hSelected hC K J hK hJ
      alpha beta signed (2*Real.pi*s) T
  calc
    parityOriginalActualPsiMellinCapfreeBprimeQBox434Four
      d L E band slot Psi hSmooth hSupport K J alpha beta signed T =
      parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
        d L E band slot Psi hSmooth hSupport K J alpha beta signed Ybox T :=
        hHistory.symm
    _ = ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          ∫s : ℝ, Kpsi s *
            (∑delta : Fin n → Bool,
              parityOriginalHistoricalCauchyAtDelta434Four
                d L E band slot delta xi (2*Real.pi*s)
                K J alpha beta signed Ybox) := by
          unfold parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
            parityOriginalActualHistoricalPsiMellinCauchyAtXi434Four
          rw [parity_original_Q_fourier_product_restrict_measure_eq_cube434 T]
    _ = ∫s : ℝ,
          ∫xi in parityOriginalActualFullQFrequencyCube434 T,
            Kpsi s * (∑delta : Fin n → Bool,
              parityOriginalHistoricalCauchyAtDelta434Four
                d L E band slot delta xi (2*Real.pi*s)
                K J alpha beta signed Ybox) := hSwap
    _ = ∫s : ℝ, Kpsi s *
          (∑delta : Fin n → Bool,
            ∫xi in parityOriginalActualFullQFrequencyCube434 T,
              parityOriginalHistoricalCauchyAtDelta434Four
                d L E band slot delta xi (2*Real.pi*s)
                K J alpha beta signed Ybox) := by
          apply integral_congr_ae
          filter_upwards [] with s
          exact hExchange s
    _ = ∫s : ℝ, Kpsi s *
          (∑delta : Fin n → Bool,
            ∫xi in parityOriginalActualFullQFrequencyCube434 T,
              parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
                d L E band slot delta xi (2*Real.pi*s)
                K J alpha beta signed) := by
          apply integral_congr_ae
          filter_upwards [] with s
          exact congrArg (fun z:ℂ => Kpsi s*z) (hEQ s)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 1200000
/-- Every ONE actual original reserved-Q slot has a positive
shifted-divisor τ(u+2) B590 Fourier mass bounded by the complete
already proved 20-slot source budget at Ybox=ceil6UV. This is the
valid one-slot subestimate (positive integrals), NOT an inequality
between complex signed subsums. The remaining 19 slots contribute
nonnegative real integrals and thus cannot cancel this one. -/
theorem parity_original_true_Ybox_single_slot_tau_le_allslots434_four
    (d : ℕ) (L E U V : ℝ) (signed : Bool)
    (band : Fin (d+1)) (slot : Fin 20) (T : ℝ) :
    (∑delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool,
      ∫xi in parityOriginalActualFullQFrequencyCube434 T,
        ∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
          ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
            d L E u signed band slot delta xi‖ *
          ((4*u+1).divisors.card:ℝ)) ≤
    (∑slot0 : Fin 20,
      ∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot0).length → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          ∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
            ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
              d L E u signed band slot0 delta xi‖ *
            ((4*u+1).divisors.card:ℝ)) := by
  classical
  let F : Fin 20 → ℝ := fun slot =>
    ∑delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool,
      ∫xi in parityOriginalActualFullQFrequencyCube434 T,
        ∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
          ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
            d L E u signed band slot delta xi‖ *
          ((4*u+1).divisors.card:ℝ)
  have hNonneg (slot : Fin 20) : 0≤F slot := by
    dsimp [F]
    apply Finset.sum_nonneg
    intro delta hdelta
    apply integral_nonneg
    intro xi
    apply Finset.sum_nonneg
    intro u hu
    positivity
  exact Finset.single_le_sum (fun slot0 (_ : slot0∈(Finset.univ : Finset (Fin 20))) =>
    hNonneg slot0) (Finset.mem_univ slot)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 4200000
/-- A single signed nonzero original k, with arbitrary complex
cofactor/phase W, reindexed from e,m,(m',n) Cauchy fibres to
m,(e,m',n) native Sigma-source fibres WITHOUT any extra counting.
This exact identity is what permits a common Schwartz Fourier
integral over the COMPLETE original ungated finite e/n support;
no positive norm majorant or conditional analytic bound appears. -/
theorem parity_original_full_psi_unfiltered_fixed_k_fubini_source_exact434_four
    (d : ℕ) (L E V : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (k : ℤ) (hk : k≠0)
    (W : (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ) :
    (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,∑m∈K,
      if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
        ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot delta Y e m K
          (parityOriginalHistoricalFullNEnvelope434 V) k,
          W (parityOriginalHistoricalUngatedSourceToSigma434Four m (e,q))
      else 0) =
    ∑m∈K,∑q∈parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot delta Y m K k,
      W (parityOriginalHistoricalUngatedSourceToSigma434Four m q) := by
  classical
  have hIndex := parity_original_full_psi_unfiltered_global_kZ_sigma_image_exact434_four
    d L E V band slot delta Y K ({k}:Finset ℤ) ({1}:Finset ℕ)
    (by intro k0 hk0; have heq : k0=k := Finset.mem_singleton.mp hk0; rw [heq]; exact hk)
    (fun _ _ i => W i)
  simp only [Finset.sum_singleton] at hIndex
  calc
    _ = ∑m∈K,∑i∈(parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
        d L E V band slot delta Y m K k).image
        (parityOriginalHistoricalUngatedSourceToSigma434Four m),W i := hIndex
    _ = ∑m∈K,∑q∈parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
        d L E V band slot delta Y m K k,
        W (parityOriginalHistoricalUngatedSourceToSigma434Four m q) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact (parity_original_ungated_actual_fixed_m_k_sigma_signed_reindex434_four
        d L E V band slot delta Y m K k hk W).symm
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
set_option maxHeartbeats 8000000
/-- Pointwise EXACT original Parity(4.16) physical cofactor coefficient:
when the WHOLE native Parity (2.6) character projector on m,m' has value
one, the original full-odd natural (e,n,m,m') Cauchy coefficient with
three source imaginary powers is EXACTLY the real B633 character-free
atom times both original alpha cofactors. This uses the actual native
Q/P/H0 skipped-prime residual, W1 and signed epsilon; no individual
chi is erased and no positive-correlation norm monotonicity is used.
The arithmetic projector equality is an explicit use-site hypothesis,
to be discharged on actual b629 rough-alpha support. -/
theorem parity_original_ungated_physical_coeff_eq_B633_projected434_four
    (d : ℕ) (L : ℝ) (hL : 1≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (K : Finset ℕ) (alpha : ℕ → ℂ)
    (Y e m mp n : ℕ) (he : Odd e) (hNe : m≠mp)
    (hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot delta Y e m mp n)
    (k : ℤ) (hk : parityOriginalHistoricalOffdiagK434Four e m mp=k)
    (rho xi1 xi2 xi3 : ℝ) (signed : Bool)
    (hProjector :
      (∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
        parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
        chi (mp:ZMod (2*(8*k).natAbs)) *
        star (chi (m:ZMod (2*(8*k).natAbs))))=1) :
    let z := parityOriginalHistoricalCanonicalZ434Four e m mp n
    let zp := ((z:ℤ)+2*k).toNat
    let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
      (2*(8*k).natAbs) (1:DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
    let Atom := parityOriginalHistoricalB633CharacterFreeAtom434
      L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi m mp z zp
    imaginaryPower m xi1 * imaginaryPower mp xi2 * imaginaryPower z xi3 *
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot delta freq rho alpha signed Y e n m mp =
      Atom * alpha m * star (alpha mp) := by
  classical
  dsimp only
  let z := parityOriginalHistoricalCanonicalZ434Four e m mp n
  let zp := ((z:ℤ)+2*k).toNat
  let q := 2*(8*k).natAbs
  let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha q
    (1:DirichletCharacter ℂ q) 0 0
  let Atom := parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi m mp z zp
  let P : ℂ := imaginaryPower m xi1 * imaginaryPower mp xi2 *
    imaginaryPower z xi3 *
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot delta freq rho alpha signed Y e n m mp
  let Q : ℂ := Atom * alpha m * star (alpha mp)
  let c : DirichletCharacter ℂ q → ℂ :=
    parityShiftTwoMaskCoefficient434 (8*k).natAbs
  let cm : DirichletCharacter ℂ q → ℂ := fun chi =>
    chi (mp:ZMod q) * star (chi (m:ZMod q))
  obtain ⟨u,hu,up,hup,hDiv,hDivp,hVS,hVPS⟩ := hValid
  have hmN : m*n=4*u+1 := (Finset.mem_filter.mp hu).2.2.2.1
  have hmpN : mp*n=4*up+1 := (Finset.mem_filter.mp hup).2.2.2.1
  have huOdd : Odd u := (Finset.mem_filter.mp hu).2.2.2.2
  have hupOdd : Odd up := (Finset.mem_filter.mp hup).2.2.2.2
  have huE : e*(u/e)=u := Nat.mul_div_cancel_left' hDiv
  have hupE : e*(up/e)=up := Nat.mul_div_cancel_left' hDivp
  have hMN : m*n=4*(e*(u/e))+1 := by rw [hmN,huE]
  have hMpN : mp*n=4*(e*(up/e))+1 := by rw [hmpN,hupE]
  have hvOdd : Odd (u/e) := Nat.Odd.of_mul_right (by rw [huE]; exact huOdd)
  have hvpOdd : Odd (up/e) := Nat.Odd.of_mul_right (by rw [hupE]; exact hupOdd)
  obtain ⟨k0,hDet,hVShift,hShift⟩ :=
    parity_original_historical_ungated_two_endpoint_signed_k_exists434_four
      e n m mp (u/e) (up/e) he hvOdd hvpOdd hMN hMpN
  have hkCanonical : parityOriginalHistoricalOffdiagK434Four e m mp=k0 :=
    parity_original_historical_physical_k_eq_quotient434_four e m mp he.pos k0 hDet
  have hk0 : k0=k := hkCanonical.symm.trans hk
  have hZpoint : z=mp*(u/e) := by
    dsimp [z,parityOriginalHistoricalCanonicalZ434Four,
      parityOriginalHistoricalCanonicalV434Four]
    have hU : m*n-1=(4*e)*(u/e) := by rw [hMN, Nat.add_sub_cancel, mul_assoc]
    rw [hU, Nat.mul_div_cancel_left (u/e) (by have := he.pos; omega)]
  have hShiftInt : (((mp*(u/e):ℕ):ℤ)+2*k)=((m*(up/e):ℕ):ℤ) := by
    simpa only [hk0, Nat.cast_mul] using hShift
  have hZpPoint : zp=m*(up/e) := by
    dsimp [zp]
    rw [hZpoint]
    have hh := congrArg Int.toNat hShiftInt
    simpa only [Int.toNat_natCast] using hh
  have hTerm (chi : DirichletCharacter ℂ q) : cm chi * P = Q * cm chi := by
    have hSrc := parity_original_historical_ungated_two_endpoint_source_eq_B633434_four
      d L band slot delta freq K alpha q chi Y e n m mp u up
      hu hup hDiv hDivp hVS hVPS rho xi1 xi2 xi3 signed
    have hFac := parity_original_historical_B633_full_character_factor434
      L rho xi1 xi2 xi3 signed alpha
      (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).residual
      q chi
      (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).lo
      (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).hi
      m mp z zp
    dsimp only at hSrc hFac
    rw [←hZpoint,←hZpPoint] at hSrc
    change (chi (mp:ZMod q) * star (chi (m:ZMod q)) *
      imaginaryPower m xi1 * imaginaryPower mp xi2 * imaginaryPower z xi3 *
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot delta freq rho alpha signed Y e n m mp) =
      parityOriginalHistoricalB633PhysicalPairTerm434
        L rho xi1 xi2 xi3 signed alpha
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).residual
        q chi
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).lo
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).hi
        m mp z zp at hSrc
    have hEqual :
      parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).residual
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).lo
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).hi
        m mp z zp = Atom := rfl
    rw [hEqual] at hFac
    have hFactored :
      parityOriginalHistoricalB633PhysicalPairTerm434
        L rho xi1 xi2 xi3 signed alpha
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).residual
        q chi
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).lo
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).hi
        m mp z zp = Q*cm chi := by
      simpa only [Q,cm,mul_assoc] using hFac
    calc
      cm chi * P = parityOriginalHistoricalB633PhysicalPairTerm434
        L rho xi1 xi2 xi3 signed alpha
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).residual
        q chi
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).lo
        (sourceNativePrimeCore 20 d L band slot delta freq K alpha q chi 0 0).hi
        m mp z zp := by simpa only [cm,P,mul_assoc] using hSrc
      _ = Q*cm chi := hFactored
  have hProj : (∑chi : DirichletCharacter ℂ q,c chi*cm chi)=1 := by
    simpa only [q,c,cm,mul_assoc] using hProjector
  have hSum : (∑chi : DirichletCharacter ℂ q,c chi*(cm chi*P)) =
      ∑chi : DirichletCharacter ℂ q,c chi*(Q*cm chi) := by
    apply Finset.sum_congr rfl
    intro chi hchi
    rw [hTerm chi]
  have hLeft : (∑chi : DirichletCharacter ℂ q,c chi*(cm chi*P)) = P := by
    calc
      _ = (∑chi : DirichletCharacter ℂ q,c chi*cm chi)*P := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro chi hchi
        ring
      _ = P := by rw [hProj]; ring
  have hRight : (∑chi : DirichletCharacter ℂ q,c chi*(Q*cm chi)) = Q := by
    calc
      _ = Q*(∑chi : DirichletCharacter ℂ q,c chi*cm chi) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro chi hchi
        ring
      _ = Q := by rw [hProj]; ring
  change P=Q
  exact hLeft.symm.trans (hSum.trans hRight)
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
set_option maxHeartbeats 9000000
/-- The actual original full-odd physical B509 cofactor pair is
EXACTLY the original Parity(4.16) B633 character-free atom with
source b629 fine alpha and genuine reserved H0, including ALL
three original source-frequency powers. For nonzero alpha the
entire chi projector is proved from actual roughness and the
physical signed h=-2 bilinear equations; the zero-alpha cases
vanish algebraically. No isolated-chi cancellation is asserted,
no artificial Pfree-e gate or post-Fourier hard mask is introduced.
This is an exact physical coefficient equality, not yet TypeII(4.2). -/
theorem parity_eventually_original_actual_fine_physical_B509_eq_B633_atom434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l uFine : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (freq : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (Y e m mp n : ℕ),
      Odd e → m≠mp →
      parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot delta Y e m mp n →
      parityOriginalHistoricalOffdiagK434Four e m mp=k →
      ∀ (rho xi1 xi2 xi3 : ℝ) (signed : Bool),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l uFine)
      let z := parityOriginalHistoricalCanonicalZ434Four e m mp n
      let zp := ((z:ℤ)+2*k).toNat
      let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
        (2*(8*k).natAbs) (1:DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
      let Atom := parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi m mp z zp
      imaginaryPower m xi1 * imaginaryPower mp xi2 * imaginaryPower z xi3 *
        parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot delta freq rho alpha signed Y e n m mp =
        Atom * alpha m * star (alpha mp) := by
  filter_upwards [parity_eventually_original_actual_fine_physical_full_projector_one434_four
    S beta gamma Ck hS hbeta hgamma] with L hProj
  refine ⟨hProj.1,?_⟩
  intro prime l uFine hl hlow K k hk hkBound d band slot delta freq
    Y e m mp n he hNe hValid hK rho xi1 xi2 xi3 signed
  classical
  let alpha := restrictSequence K
    (b629ActualFineAlpha434 prime L S gamma l uFine)
  let z := parityOriginalHistoricalCanonicalZ434Four e m mp n
  let zp := ((z:ℤ)+2*k).toNat
  let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
    (2*(8*k).natAbs) (1:DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let Atom := parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi m mp z zp
  by_cases hmZero : alpha m=0
  · have hPair : parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot delta freq rho alpha signed Y e n m mp=0 := by
        simp [parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four,hmZero]
    dsimp only
    change imaginaryPower m xi1 * imaginaryPower mp xi2 * imaginaryPower z xi3 *
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot delta freq rho alpha signed Y e n m mp =
      Atom * alpha m * star (alpha mp)
    rw [hPair,hmZero]
    ring
  by_cases hmpZero : alpha mp=0
  · have hPair : parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot delta freq rho alpha signed Y e n m mp=0 := by
        simp [parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four,hmpZero]
    dsimp only
    change imaginaryPower m xi1 * imaginaryPower mp xi2 * imaginaryPower z xi3 *
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot delta freq rho alpha signed Y e n m mp =
      Atom * alpha m * star (alpha mp)
    rw [hPair,hmpZero]
    simp
  have hMask := hProj.2 prime l uFine hl hlow K k hk hkBound
    d band slot delta Y e m mp n he hNe hValid hK hmZero hmpZero
  have hEq := parity_original_ungated_physical_coeff_eq_B633_projected434_four
    d L hProj.1 band slot delta freq K alpha
    Y e m mp n he hNe hValid k hK rho xi1 xi2 xi3 signed hMask
  dsimp only at hEq ⊢
  exact hEq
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
/-- The actual Parity(4.10) ungated B509 physical source coefficient is
the literal Parity(4.16) B633 source prime-slot atom, before the 3D
Fourier exponent is inserted, with its THREE additional cofactor
frequencies all exactly zero. This is the use-site matching the
original unseparated post-Cauchy complex offdiagonal; the later
Schwartz Fourier integral supplies the nonzero 2πζ shifts. All actual
b629 alpha values including zeros, original H0/W1/epsilon and
signed k modulus 2|k| remain SOURCE-correct. -/
theorem parity_eventually_original_actual_fine_ungated_physical_coeff_eq_B633_zero_twist434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l uFine : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (freq : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (Y e m mp n : ℕ),
      Odd e → m≠mp →
      parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot delta Y e m mp n →
      parityOriginalHistoricalOffdiagK434Four e m mp=k →
      ∀ (rho : ℝ) (signed : Bool),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l uFine)
      let z := parityOriginalHistoricalCanonicalZ434Four e m mp n
      let zp := ((z:ℤ)+2*k).toNat
      let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
        (2*(8*k).natAbs) (1:DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot delta freq rho alpha signed Y e n m mp =
      parityOriginalHistoricalB633CharacterFreeAtom434
        L rho 0 0 0 signed F0.residual F0.lo F0.hi m mp z zp *
        alpha m * star (alpha mp) := by
  filter_upwards [parity_eventually_original_actual_fine_physical_B509_eq_B633_atom434_four
    S beta gamma Ck hS hbeta hgamma] with L hRoot
  refine ⟨hRoot.1,?_⟩
  intro prime l uFine hl hlow K k hk hkBound d band slot delta freq
    Y e m mp n he hNe hValid hK rho signed
  have h := hRoot.2 prime l uFine hl hlow K k hk hkBound
    d band slot delta freq Y e m mp n he hNe hValid hK rho 0 0 0 signed
  dsimp only at h ⊢
  have hPow (q : ℕ) : imaginaryPower q (0:ℝ)=1 := by
    unfold imaginaryPower
    simp
  simp only [hPow,one_mul] at h
  exact h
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
set_option maxHeartbeats 9000000
/-- Exact entire original full-odd ungated Parity (4.10) physical
complex post-Cauchy source sum at fixed signed k, rewritten as the
native B633 Sigma-source image with the ACTUAL zero-frequency
physical cofactor atom and actual fine b629 alpha, including zeros.
All natural e,m,m',n multiplicities, original Q/P/H0 residual,
W1 and ε, and the complete original odd-e character projector are
kept; no cancellation, hard dyadic mask or new coefficient hypothesis
is used. Arbitrary complex W will later be ψ(z/Z)*the true Fourier
phase under a common Schwartz integral. -/
theorem parity_eventually_original_actual_fine_physical_full_odd_k_outer_eq_B633_sigma434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l uFine : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (freq : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (Y : ℕ) (E V rho : ℝ) (signed : Bool)
        (W : (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l uFine)
      let Ssource := fun m => parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
        d L E V band slot delta Y m K k
      let phi := parityOriginalHistoricalUngatedSourceToSigma434Four
      let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
        (2*(8*k).natAbs) (1:DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
      let Atom := fun i : (Σ z : ℕ, Σ mp : ℕ, ℕ) =>
        parityOriginalHistoricalB633CharacterFreeAtom434
          L rho 0 0 0 signed F0.residual F0.lo F0.hi
          i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
      (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
            d L band slot delta Y e m K
            (parityOriginalHistoricalFullNEnvelope434 V) k,
            parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
              d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
            W (phi m (e,q))
        else 0) =
      (∑m∈K,∑q∈Ssource m,
        (Atom (phi m q)*alpha m*star (alpha q.2.1)) * W (phi m q)) := by
  filter_upwards [parity_eventually_original_actual_fine_ungated_physical_coeff_eq_B633_zero_twist434_four
    S beta gamma Ck hS hbeta hgamma] with L hPoint
  refine ⟨hPoint.1,?_⟩
  intro prime l uFine hl hlow K k hk hkBound d band slot delta freq
    Y E V rho signed W
  classical
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l uFine)
  let Ssource := fun m => parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
    d L E V band slot delta Y m K k
  let phi := parityOriginalHistoricalUngatedSourceToSigma434Four
  let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
    (2*(8*k).natAbs) (1:DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let Atom := fun i : (Σ z : ℕ, Σ mp : ℕ, ℕ) =>
    parityOriginalHistoricalB633CharacterFreeAtom434
      L rho 0 0 0 signed F0.residual F0.lo F0.hi
      i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
  let WA : (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ := fun i =>
    (Atom i*alpha i.2.2*star (alpha i.2.1))*W i
  have hElement (e m : ℕ) (he : e∈parityOriginalHistoricalFullOddEEnvelope434 E)
    (hm : m∈K) (q : ℕ×ℕ)
    (hq : q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot delta Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k) :
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
        W (phi m (e,q)) = WA (phi m (e,q)) := by
    have heOdd : Odd e := (Finset.mem_filter.mp he).2
    have hP := Finset.mem_filter.mp hq
    have hmp := Finset.mem_filter.mp (Finset.mem_product.mp hP.1).1
    have hNe : m≠q.1 := (Finset.mem_erase.mp hmp.1).1.symm
    have hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot delta Y e m q.1 q.2 := hP.2
    have hkq : parityOriginalHistoricalOffdiagK434Four e m q.1=k := hmp.2
    have h := hPoint.2 prime l uFine hl hlow K k hk hkBound
      d band slot delta freq Y e m q.1 q.2 heOdd hNe hValid hkq rho signed
    dsimp only at h
    change parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot delta freq rho alpha signed Y e q.2 m q.1 =
        Atom (phi m (e,q))*alpha m*star (alpha q.1) at h
    rw [h]
    rfl
  have hPhysical :
      (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
            d L band slot delta Y e m K
            (parityOriginalHistoricalFullNEnvelope434 V) k,
            parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
              d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
            W (phi m (e,q)) else 0) =
      (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
            d L band slot delta Y e m K
            (parityOriginalHistoricalFullNEnvelope434 V) k,
            WA (phi m (e,q)) else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro m hm
    split_ifs
    · apply Finset.sum_congr rfl
      intro q hq
      exact hElement e m he hm q hq
    · rfl
  have hIndex := parity_original_full_psi_unfiltered_fixed_k_fubini_source_exact434_four
    d L E V band slot delta Y K k hk WA
  dsimp only at hPhysical hIndex ⊢
  calc
    _ = (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,∑m∈K,
      if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
        ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot delta Y e m K
          (parityOriginalHistoricalFullNEnvelope434 V) k,
          WA (phi m (e,q)) else 0) := hPhysical
    _ = ∑m∈K,∑q∈Ssource m, WA (phi m q) := by
      simpa only [WA,phi,Ssource] using hIndex
    _ = ∑m∈K,∑q∈Ssource m,
          (Atom (phi m q)*alpha m*star (alpha q.2.1))*W (phi m q) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro q hq
      rfl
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
set_option maxHeartbeats 9000000
/-- LITERAL, UNFILTERED source: the full original Cauchy (4.10)
full-odd natural e,m,m',n physical B509 3D Fourier BALL at a genuine
(k,Z) is IDENTICAL to the already Parity(4.17)-estimated Bprime signal
with actual fine b629 alpha. This is proved by exact integral Fubini
and the native real original B509→B633 cofactor identity, with the
complete projected 2|k| character and all original Q/P/H0/W1/epsilon
inside the literal B633 atom. The original C∞ smooth psi(z/Z) and
eta_e*eta_n Schwartz kernel are unchanged, including zero-eta Fourier
ghosts. No Pfree-e gate, no single-chi cancellation or norm monotonicity.
The remaining global k/Z sum follows by finite sum_congr, not a new
TypeII or proxy/sieve theorem. -/
theorem parity_eventually_original_actual_fine_full_psi_physical_cell_ball_eq_Bprime434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 8≤L ∧
      ∀ (hLw : 8≤L) (prime : Bool) (l uFine : ℕ),
        2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (freq : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (U E V Z T rho A : ℝ) (signed : Bool)
        (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
        (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A),
      let Y := Nat.ceil (6*U*V)
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l uFine)
      let EF := parityOriginalHistoricalFullOddEEnvelope434 E
      let J := parityOriginalHistoricalFullNEnvelope434 V
      (∑e∈EF,∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          parityOriginalActualTruePsiPhysicalCellFourierBall434Four
            d L U E V Z hLw band slot delta freq rho alpha signed Y e m K J k
            buf (-Real.log A) (Real.log A) T hSmooth hSupport else 0) =
      parityOriginalActualBprimeFineLowfreqSignal434Four
        d L U E V hLw Z k band slot delta freq K alpha
        rho 0 0 0 T signed buf A hSmooth hSupport := by
  filter_upwards [parity_eventually_original_actual_fine_physical_full_odd_k_outer_eq_B633_sigma434_four
    S beta gamma Ck hS hbeta hgamma, eventually_ge_atTop (8:ℝ)] with L hSource hL
  refine ⟨hL,?_⟩
  intro hLw prime l uFine hl hLow K k hk hkBound d band slot delta freq
    U E V Z T rho A signed buf hSmooth hSupport
  classical
  let Y := Nat.ceil (6*U*V)
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l uFine)
  let EF := parityOriginalHistoricalFullOddEEnvelope434 E
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let B : Set (EuclideanSpace ℝ (Fin 3)) := {ζ | ‖ζ‖≤T}
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
    (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let Atom : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
    L rho 0 0 0 signed F0.residual F0.lo F0.hi
    i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
  let sourceTerms : ℕ → Finset (ℕ×(ℕ×ℕ)) := fun m =>
    parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot delta Y m K k
  let phi := parityOriginalHistoricalUngatedSourceToSigma434Four
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf (-Real.log A) (Real.log A) hSmooth hSupport
  let S0 : ℕ → ℕ → Finset (ℕ×ℕ) := fun e m =>
    if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot delta Y e m K J k else ∅
  let W : ℕ → ℕ → (ℕ×ℕ) → ℂ := fun e m q =>
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
    parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/Z)
  let t : ℕ → ℕ → (ℕ×ℕ) → EuclideanSpace ℝ (Fin 3) := fun e m q =>
    parityOriginalHistoricalPhysicalFourierEventTriple434Four U Z e m
      (fun q : ℕ×ℕ => q.1) (fun q : ℕ×ℕ => q.2) q
  let Wζ : EuclideanSpace ℝ (Fin 3) → I → ℂ := fun ζ i =>
    parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
    parityOriginal3DPhysicalLogFourierPhase434 ζ
      (parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1)
  have hFubini := parity_original_full_psi_physical_ball_two_outer_fubini434
    EF K S0 W t f T
  have hSourceWeight (ζ : EuclideanSpace ℝ (Fin 3)) :
    (∑e∈EF,∑m∈K,∑q∈S0 e m,
      W e m q*parityOriginal3DPhysicalLogFourierPhase434 ζ (t e m q)) =
    ∑m∈K,∑q∈sourceTerms m,
      (Atom (phi m q)*alpha m*star (alpha q.2.1))*Wζ ζ (phi m q) := by
    have hExact := hSource.2 prime l uFine hl hLow K k hk hkBound
      d band slot delta freq Y E V rho signed (Wζ ζ)
    dsimp only at hExact
    calc
      _ = ∑e∈EF,∑m∈K,
          if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
            ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
              d L band slot delta Y e m K J k,
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot delta freq rho alpha signed Y e q.2 m q.1 *
                Wζ ζ (phi m (e,q)) else 0 := by
                apply Finset.sum_congr rfl
                intro e he
                apply Finset.sum_congr rfl
                intro m hm
                by_cases hK : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K
                · simp only [S0,hK,ite_true]
                  apply Finset.sum_congr rfl
                  intro q hq
                  dsimp [W,t,Wζ,phi,
                    parityOriginalHistoricalPhysicalFourierEventTriple434Four,
                    parityOriginalHistoricalUngatedSourceToSigma434Four]
                  ring
                · simp [S0,hK]
      _ = ∑m∈K,∑q∈sourceTerms m,
          (Atom (phi m q)*alpha m*star (alpha q.2.1))*Wζ ζ (phi m q) := by
          simpa only [EF,J,alpha,sourceTerms,phi,F0,Atom] using hExact
  have hInput : (∑e∈EF,∑m∈K,
      if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
        parityOriginalActualTruePsiPhysicalCellFourierBall434Four
          d L U E V Z hLw band slot delta freq rho alpha signed Y e m K J k
          buf (-Real.log A) (Real.log A) T hSmooth hSupport else 0) =
    (∑e∈EF,∑m∈K,
      ∫ζ in B,parityOriginal3DPhysicalFiniteTwistedSource434
        (S0 e m) (W e m) (t e m) f ζ) := by
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hK : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K
    · simp only [S0,hK,ite_true]
      rfl
    · simp [S0,hK,parityOriginal3DPhysicalFiniteTwistedSource434]
  dsimp only
  calc
    _ = ∑e∈EF,∑m∈K,
       ∫ζ in B,parityOriginal3DPhysicalFiniteTwistedSource434
         (S0 e m) (W e m) (t e m) f ζ := hInput
    _ = ∫ζ in B,(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
       (∑e∈EF,∑m∈K,∑q∈S0 e m,
         W e m q*parityOriginal3DPhysicalLogFourierPhase434 ζ (t e m q)) := hFubini
    _ = ∫ζ in B,(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
       (∑m∈K,∑q∈sourceTerms m,
         (Atom (phi m q)*alpha m*star (alpha q.2.1))*Wζ ζ (phi m q)) := by
       apply integral_congr_ae
       filter_upwards [] with ζ
       rw [hSourceWeight ζ]
    _ = parityOriginalActualBprimeFineLowfreqSignal434Four
         d L U E V hLw Z k band slot delta freq K alpha
         rho 0 0 0 T signed buf A hSmooth hSupport := by
         unfold parityOriginalActualBprimeFineLowfreqSignal434Four
         apply integral_congr_ae
         filter_upwards [] with ζ
         congr 1
         apply Finset.sum_congr rfl
         intro m hm
         apply Finset.sum_congr rfl
         intro q hq
         dsimp only [Wζ,Atom,phi,
           parityOriginalHistoricalUngatedSourceToSigma434Four]
         ring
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
set_option maxHeartbeats 3000000
/-- Full all-odd original Parity(4.10) physical LOW-FREQUENCY BALL,
with all actual signed k and both genuine smooth-psi dyadic Z,
is EXACTLY the Bprime source-image Fourier-ball OUTER sum already
bounded through unrestricted signed Parity (4.17). Real b629 prime/rough
fine alpha is preserved. The original physical Ybox=ceil6UV is used;
all χ are projected before source-image restriction, the actual
eta_e/eta_n Schwartz kernel remains unchanged and no zero-eta
complex-subsums are dropped. This is an exact equality at ONE
reserved band/slot, ONE fine interval and Q allocation/frequency;
no full TypeII(4.2) assertion or full external family sum. -/
theorem parity_eventually_original_actual_fine_full_psi_global_ball_eq_Bprime434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 8≤L ∧
      ∀ (hLw : 8≤L) (prime : Bool) (l uFine : ℕ),
        2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (KS : Finset ℤ),
        (∀k∈KS,k≠0 ∧ (k.natAbs:ℝ)≤L^Ck) →
      ∀ (ZS : Finset ℕ)
        (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (freq : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (U E V T rho A : ℝ) (signed : Bool)
        (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
        (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A),
      let Y := Nat.ceil (6*U*V)
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l uFine)
      parityOriginalActualTruePsiGlobalPhysicalBall434Four
        d L U E V hLw band slot delta freq rho alpha signed Y K KS ZS
        buf (-Real.log A) (Real.log A) T hSmooth hSupport =
      ∑k∈KS,∑Z∈ZS,
        parityOriginalActualBprimeFineLowfreqSignal434Four
          d L U E V hLw (Z:ℝ) k band slot delta freq K alpha
          rho 0 0 0 T signed buf A hSmooth hSupport := by
  filter_upwards [parity_eventually_original_actual_fine_full_psi_physical_cell_ball_eq_Bprime434_four
    S beta gamma Ck hS hbeta hgamma] with L hPoint
  refine ⟨hPoint.1,?_⟩
  intro hLw prime l uFine hl hlow K KS hKS ZS d band slot delta freq
    U E V T rho A signed buf hSmooth hSupport
  classical
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l uFine)
  let Y := Nat.ceil (6*U*V)
  dsimp only
  unfold parityOriginalActualTruePsiGlobalPhysicalBall434Four
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro Z hZ
  have hk0 := hKS k hk
  have hCell := hPoint.2 hLw prime l uFine hl hlow K k hk0.1 hk0.2
    d band slot delta freq U E V (Z:ℝ) T rho A signed buf hSmooth hSupport
  dsimp only at hCell ⊢
  exact hCell
end Green64Analytic.Parity
end
end
