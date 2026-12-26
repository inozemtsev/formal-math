module

public import Green64.Library.Sieve.Foundations.Part039
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part038

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part039` to the shift 4u+1.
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
set_option maxHeartbeats 13500000
/-- The literal original Parity(4.7) AFTER Ψ-Mellin integration and
full Q-Fourier box, with an honest *cap-free* physical Bprime at each
frequency rho=2πs. There is ONE original selected-Q a_e(e) factor
inside each Bprime, no extra multiplicative Q gate, original beta,
H0, W1 and signed E parity unaltered. -/
def parityOriginalActualPsiMellinCapfreeBprimeQBox434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t : ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (T : ℝ) : ℂ :=
  ∫ xi : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ,
    (∫ s : ℝ, parityOriginalSignedWindowPsiMellinKernel434
      L Psi hSmooth hSupport s *
      (∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
          parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
            d L E band slot delta xi (2*Real.pi*s) K J alpha beta signed))
    ∂(Measure.pi (fun _ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length =>
      (volume : Measure ℝ).restrict (Set.Icc (-T) T)))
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
set_option maxHeartbeats 13500000
/-- Exact SOURCE join from the historical selected Q-allocated
original Psi-Mellin Cauchy source with actual Ybox=ceil(6UV) to
the honest cap-free natural e|u and a_v(u/e) Bprime, including ALL
real Mellin and N-dimensional Q Fourier frequencies. The source
selected e's must be positive (derived from original Q labels for
large L). No new e/Pfree gate is inserted in the subsequent positive
Cauchy square. -/
theorem parity_original_actual_historical_Psi_Mellin_Ybox_eq_capfree434_four
    (d : ℕ) (L E U V : ℝ)
    (hL : 0<L) (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (hSelected : ∀ (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool),
      ∀e∈parityOriginalHistoricalCauchyActiveESupport434 d L E band slot delta, 0<e)
    (hC : parityOriginalOddCarrier434Four d L)
    (K J : Finset ℕ) (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t : ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (alpha beta : ℕ → ℂ) (signed : Bool) (T : ℝ) :
    parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
      d L E band slot Psi hSmooth hSupport K J alpha beta signed
      (Nat.ceil (6*U*V)) T =
    parityOriginalActualPsiMellinCapfreeBprimeQBox434Four
      d L E band slot Psi hSmooth hSupport K J alpha beta signed T := by
  unfold parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
    parityOriginalActualPsiMellinCapfreeBprimeQBox434Four
  apply integral_congr_ae
  filter_upwards [] with xi
  unfold parityOriginalActualHistoricalPsiMellinCauchyAtXi434Four
  apply integral_congr_ae
  filter_upwards [] with s
  let D := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length
  have hSourceFinite :
      (∑delta : Fin D → Bool,
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta xi (2*Real.pi*s) K J alpha beta signed
          (Nat.ceil (6*U*V))) =
      (∑delta : Fin D → Bool,
        parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
          d L E band slot delta xi (2*Real.pi*s) K J alpha beta signed) := by
    apply Finset.sum_congr rfl
    intro delta hdelta
    exact parity_original_historical_selected_Q_Cauchy_box_eq_no_u_cap434_four
      d L E U V hL hU hV band slot delta xi (2*Real.pi*s)
      K J alpha beta signed (hSelected delta) hC hK hJ
  exact congrArg
    (fun z : ℂ => parityOriginalSignedWindowPsiMellinKernel434
      L Psi hSmooth hSupport s * z) hSourceFinite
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
set_option maxHeartbeats 8500000
/-- The full ORIGINAL historical signed source Bprime is JOINTLY
continuous in real Mellin rho and the original variable-length
N-dimensional Q Fourier xi, not merely separately continuous.
The proof is the exact finite trigonometric polynomial
∑_{u:mn=u+2} exp(i rho log u)×actual B590 full Q coefficient.
No a.e. measurable assumption, universal alpha condition, or
new Q gate is inserted. This is the analytic input to the genuine
outer source Ψ Mellin after Lebesgue Q integration. -/
theorem parity_original_historical_Cauchy_joint_mellin_Q_continuous434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    Continuous (fun p : ℝ × (Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ) =>
      parityOriginalHistoricalCauchyAtDelta434Four
        d L E band slot delta p.2 p.1 K J alpha beta signed Y) := by
  classical
  let n := (sourceOrderedLabels 20 (sourceActualSortedScales 20 d L) band slot).length
  let W : ℕ → ℂ := fun u =>
    ∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
      alpha w.1*beta w.2
  let H : ℕ → (ℝ × (Fin n → ℝ)) → ℂ := fun u p =>
    sourceOriginalPureMellinPhase434 p.1 u *
    parityOriginalSignedFullQWindowAllGateFourierAtU434
      d L E u signed band slot delta p.2 * W u
  have hH (u : ℕ) : Continuous (H u) := by
    have hR : Continuous (fun p : ℝ × (Fin n → ℝ) =>
        sourceOriginalPureMellinPhase434 p.1 u) :=
      (parity_original_actual_mellin_phase_rho_continuous434 u).comp continuous_fst
    have hQ : Continuous (fun p : ℝ × (Fin n → ℝ) =>
        parityOriginalSignedFullQWindowAllGateFourierAtU434
          d L E u signed band slot delta p.2) :=
      (parity_original_actual_signed_window_fullQ_fibre_continuous434
        d L E u signed band slot delta).comp continuous_snd
    exact (hR.mul hQ).mul_const (W u)
  have hSum : Continuous (fun p : ℝ × (Fin n → ℝ) =>
      ∑u∈Finset.Ioc 0 Y,H u p) := by
    apply continuous_finsetSum
    intro u hu
    exact hH u
  have hEquality :
      (fun p : ℝ × (Fin n → ℝ) =>
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta p.2 p.1 K J alpha beta signed Y) =
      (fun p => ∑u∈Finset.Ioc 0 Y,H u p) := by
    funext p
    exact parity_original_historical_Cauchy_Mellin_polynomial434_four
      d L E hL hd band slot delta p.2 p.1
      K J alpha beta signed Y
  change Continuous (fun p : ℝ × (Fin n → ℝ) =>
      parityOriginalHistoricalCauchyAtDelta434Four
        d L E band slot delta p.2 p.1 K J alpha beta signed Y)
  rw [hEquality]
  exact hSum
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
set_option maxHeartbeats 10500000
/-- The ACTUAL original cap-free Bprime physical amplitude is
JOINTLY continuous in (real Mellin rho, full original Q Fourier xi).
This is transferred from the exact historical SOURCE finite-u
Mellin polynomial with the honest Ybox=ceil(6UV) and original
selected-Q e positivity. No replacement of source Q gate, no
pointwise Mellin truncation and no hypothetical measurable Bprime. -/
theorem parity_original_actual_capfree_Bprime_joint_rho_Q_continuous434_four
    (d : ℕ) (L E U V : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (hSelected : ∀e∈parityOriginalHistoricalCauchyActiveESupport434
       d L E band slot delta,0<e)
    (hC : parityOriginalOddCarrier434Four d L)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ) (signed : Bool)
    (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V) :
    Continuous (fun p : ℝ × (Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ) =>
        parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
          d L E band slot delta p.2 p.1 K J alpha beta signed) := by
  have hHistorical := parity_original_historical_Cauchy_joint_mellin_Q_continuous434_four
    d L E hL hd band slot delta K J alpha beta signed (Nat.ceil (6*U*V))
  have hEq :
      (fun p : ℝ × (Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → ℝ) =>
        parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
          d L E band slot delta p.2 p.1 K J alpha beta signed) =
      (fun p => parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta p.2 p.1 K J alpha beta signed
          (Nat.ceil (6*U*V))) := by
    funext p
    exact (parity_original_historical_selected_Q_Cauchy_box_eq_no_u_cap434_four
      d L E U V hL hU hV band slot delta p.2 p.1
      K J alpha beta signed hSelected hC hK hJ).symm
  rw [hEq]
  exact hHistorical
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
set_option maxHeartbeats 1750000
/-- TRUE original one-reserved-Q-slot Parity(4.7) cap-free Bprime,
with ALL its genuine Boolean Q allocations and native full Q Fourier
cubical volume, integrated over the original real Ψ-Mellin window
|s|<=L^C0/(2π). The pointwise positive Q Fourier bound is the
ONLY quantitative input; source rho-joint-Q measurability comes from
the native physical finite polynomial, not an assumed hMeas. The
unique selected-Q phase remains INSIDE a_e(e), with no second gate.
This one-slot form is necessary for comparing to original SOURCE
pre-Cauchy per-slot approximation without invalid complex sum
cancellation. -/
theorem parity_original_actual_capfree_single_slot_restricted_Psi_Mellin_L1_bound434_four
    (d : ℕ) (L E U V C0 T C : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (hU : 0≤U) (hV : 0≤V) (hC : 0≤C)
    (band : Fin (d+1)) (slot : Fin 20)
    (hSelected : ∀(delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool),
      ∀e∈parityOriginalHistoricalCauchyActiveESupport434
        d L E band slot delta,0<e)
    (hOddC : parityOriginalOddCarrier434Four d L)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ) (signed : Bool)
    (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hQ : ∀rho:ℝ, |rho|≤L^C0 →
      (∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          ‖parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
            d L E band slot delta xi rho K J alpha beta signed‖) ≤ C) :
    let R := L^C0/(2*Real.pi)
    ‖∫s in Set.Icc (-R) R,
      parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
        (∑delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool,
          ∫xi in parityOriginalActualFullQFrequencyCube434 T,
            parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
              d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed)‖ ≤
      C * (∫s : ℝ,
        ‖(𝓕 (parityOriginalLogCutoff434
          (fun t : ℝ => (Psi t : ℂ)) hSmooth hSupport) : 𝓢(ℝ,ℂ)) s‖) := by
  classical
  let n := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length
  let S : Set (Fin n → ℝ) := parityOriginalActualFullQFrequencyCube434 T
  let F : ℝ → ℂ := fun rho =>
    ∑delta : Fin n → Bool,
      ∫xi in S,
        parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
          d L E band slot delta xi rho K J alpha beta signed
  have hSM : StronglyMeasurable F := by
    dsimp only [F]
    apply Finset.stronglyMeasurable_fun_sum
    intro delta hdelta
    have hJoint := parity_original_actual_capfree_Bprime_joint_rho_Q_continuous434_four
      d L E U V hL hd hU hV band slot delta (hSelected delta) hOddC
      K J alpha beta signed hK hJ
    exact hJoint.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Fin n → ℝ)).restrict S)
  have hSMs : AEStronglyMeasurable (fun s : ℝ => F (2*Real.pi*s)) :=
    (hSM.comp_measurable (by fun_prop : Measurable (fun s : ℝ => 2*Real.pi*s))).aestronglyMeasurable
  have hPoint (rho : ℝ) (hrho : |rho|≤L^C0) : ‖F rho‖≤C := by
    dsimp [F]
    calc
      _ ≤ ∑delta : Fin n → Bool,
          ‖∫xi in S,
            parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
              d L E band slot delta xi rho K J alpha beta signed‖ :=
          norm_sum_le _ _
      _ ≤ ∑delta : Fin n → Bool,
          ∫xi in S,
            ‖parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
              d L E band slot delta xi rho K J alpha beta signed‖ := by
          apply Finset.sum_le_sum
          intro delta hdelta
          exact norm_integral_le_integral_norm _
      _ ≤ C := by simpa only [S,n] using hQ rho hrho
  have hRbound (s : ℝ)
      (hs : s∈Set.Icc (-(L^C0/(2*Real.pi))) (L^C0/(2*Real.pi))) :
      ‖F (2*Real.pi*s)‖≤C :=
    hPoint _ (parity_original_true_Psi_Mellin_cutoff_rho_power434 L C0 hL s hs)
  have hMain := parity_original_actual_Psi_Mellin_restricted_outer_L1_bound434
    L Psi hSmooth hSupport (L^C0/(2*Real.pi)) C hC
    (fun s => F (2*Real.pi*s)) hSMs hRbound
  dsimp only
  simpa only [F,S,n] using hMain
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
/-- TRUE original historical e/n Cauchy source at fixed physical
Mellin rho and every FULL original Q xi has positive ∑_{u=mn−2}
shifted τ(u+2) and complete B590 factorial weight bound.
This is before both Q integration and external Ψ Mellin integration;
alpha and beta are the physical coefficients with |alpha|<=A,
|beta|<=B, preserving signs, full reserved Q and e-window. -/
theorem parity_original_historical_Cauchy_pointwise_tau434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (xi : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (rho A B : ℝ)
    (hA : 0≤A) (hB : 0≤B)
    (hAlpha : ∀m∈K,‖alpha m‖≤A)
    (hBeta : ∀n∈J,‖beta n‖≤B) :
    ‖parityOriginalHistoricalCauchyAtDelta434Four
      d L E band slot delta xi rho K J alpha beta signed Y‖ ≤
      (A*B)*(∑u∈Finset.Ioc 0 Y,
        ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
          d L E u signed band slot delta xi‖ *
          ((4*u+1).divisors.card:ℝ)) :=
  (parity_original_historical_Cauchy_mellin_uniform_arithmetic_mass434_four
    d L E hL hd band slot delta xi rho K J alpha beta signed Y).trans
    (parity_original_historical_Bprime_mellin_arithmetic_mass_le_tau434_four
      d L E band slot delta xi K J alpha beta signed Y A B hA hB hAlpha hBeta)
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
set_option maxHeartbeats 950000
/-- Genuine original fixed-rho Parity Cauchy source Bprime
integrated over one REAL original N-dimensional Q Fourier cube.
Complex norm is dominated by actual bounded alpha,beta shifted-tau
B590 source mass, no source e/P gate enlargement, no new Q gate.
All Q variables use actual original sorted Q Fourier dimensions. -/
theorem parity_original_historical_Cauchy_Qcube_rho_tau_bound_lean434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (rho T A B : ℝ)
    (hA : 0≤A) (hB : 0≤B)
    (hAlpha : ∀m∈K,‖alpha m‖≤A)
    (hBeta : ∀n∈J,‖beta n‖≤B) :
    ‖∫xi in parityOriginalActualFullQFrequencyCube434 T,
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta xi rho K J alpha beta signed Y‖ ≤
    (A*B) *
      (∫xi in parityOriginalActualFullQFrequencyCube434 T,
        ∑u∈Finset.Ioc 0 Y,
          ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
            d L E u signed band slot delta xi‖ *
          ((4*u+1).divisors.card:ℝ)) := by
  classical
  let n := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length
  let F : (Fin n → ℝ) → ℂ := fun xi =>
    parityOriginalHistoricalCauchyAtDelta434Four
      d L E band slot delta xi rho K J alpha beta signed Y
  let M : (Fin n → ℝ) → ℝ := fun xi =>
    ∑u∈Finset.Ioc 0 Y,
      ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
        d L E u signed band slot delta xi‖ *
        ((4*u+1).divisors.card:ℝ)
  have hF : Continuous F :=
    parity_original_historical_Cauchy_Q_frequency_continuous434_four
      d L E hL hd band slot delta rho K J alpha beta signed Y
  have hM : Continuous M := by
    dsimp [M]
    apply continuous_finsetSum
    intro u hu
    exact (parity_original_actual_signed_window_fullQ_fibre_continuous434
      d L E u signed band slot delta).norm.mul_const _
  have hG : Continuous (fun xi : Fin n → ℝ => (A*B)*M xi) :=
    continuous_const.mul hM
  have hPoint (xi : Fin n → ℝ) : ‖F xi‖≤(A*B)*M xi := by
    have hOne := parity_original_historical_Cauchy_mellin_uniform_arithmetic_mass434_four
      d L E hL hd band slot delta xi rho K J alpha beta signed Y
    have hTwo := parity_original_historical_Bprime_mellin_arithmetic_mass_le_tau434_four
      d L E band slot delta xi K J alpha beta signed Y
      A B hA hB hAlpha hBeta
    exact hOne.trans hTwo
  have hIntegrated :=
    parity_original_continuous_Q_cube_complex_integral_majorant434
      T F (fun xi => (A*B)*M xi) hF hG hPoint
  calc
    _ ≤ ∫xi in parityOriginalActualFullQFrequencyCube434 T,
      (A*B)*M xi := hIntegrated
    _ = (A*B)*(∫xi in parityOriginalActualFullQFrequencyCube434 T,M xi) :=
      integral_const_mul _ _
    _ = _ := rfl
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
set_option maxHeartbeats 1600000
/-- Literal original fixed-Q-allocation e/n historical Cauchy
amplitude evaluated at rho=2πs, jointly continuous in all (s,xi)
from the already native joint source Mellin/Q theorem. The helper
factorizes composition BEFORE Lean unfolds the massive source tensor. -/
theorem parity_original_historical_Cauchy_single_joint_s_Q_continuous434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    Continuous (fun p : ℝ × (Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ) =>
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta p.2 (2*Real.pi*p.1) K J alpha beta signed Y) := by
  let n := (sourceOrderedLabels 20 (sourceActualSortedScales 20 d L) band slot).length
  let F : ℝ × (Fin n → ℝ) → ℂ := fun p =>
    parityOriginalHistoricalCauchyAtDelta434Four
      d L E band slot delta p.2 p.1 K J alpha beta signed Y
  have hF : Continuous F :=
    parity_original_historical_Cauchy_joint_mellin_Q_continuous434_four
      d L E hL hd band slot delta K J alpha beta signed Y
  have hScaled := parity_original_mellin_scale_product_continuous434 F hF
  change Continuous (fun p : ℝ × (Fin n → ℝ) => F (2*Real.pi*p.1,p.2))
  exact hScaled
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
set_option maxHeartbeats 1700000
/-- ORIGINAL h=-2 historical Parity(4.7) reserved-Q **ONE SLOT**
complex high-|s| Ψ-Mellin tail, with ALL its Boolean allocations and
real Q frequency integration, bounded by the genuine one-slot
positive B590 τ(u+2) arithmetic mass times R^-H Ψ-Schwartz moment.
Unlike the all-slot complex sum, this can be compared directly with
the original per-slot pre-Cauchy source approximation. No false
complex-subsum norm monotonicity, no Y0=Ybox at fixed s, no new
e/P gate. Actual integrability in Mellin follows from native joint
source rho/Q continuity and compact Q cube. -/
theorem parity_original_historical_single_slot_high_Psi_Mellin_Q_tau_bound434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ) (signed : Bool)
    (Y : ℕ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hAlpha : ∀m∈K,‖alpha m‖≤A)
    (hBeta : ∀n∈J,‖beta n‖≤B)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (R : ℝ) (hR : 0<R) (H : ℕ) (T : ℝ) :
    ‖∫s in {s : ℝ | R≤‖s‖},
      parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
      (∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalCauchyAtDelta434Four
            d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed Y)‖ ≤
      ((A*B)*(∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          ∑u∈Finset.Ioc 0 Y,
            ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
              d L E u signed band slot delta xi‖ *
              ((4*u+1).divisors.card:ℝ))) *
       ((R^H)⁻¹ *
        (∫s : ℝ, ‖s‖^H *
          ‖(𝓕 (parityOriginalLogCutoff434
            (fun t : ℝ => (Psi t : ℂ)) hSmooth hSupport) : 𝓢(ℝ,ℂ)) s‖)) := by
  classical
  let n := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length
  let M : ℝ := ∑delta : Fin n → Bool,
    ∫xi in parityOriginalActualFullQFrequencyCube434 T,
      ∑u∈Finset.Ioc 0 Y,
        ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
          d L E u signed band slot delta xi‖ *
          ((4*u+1).divisors.card:ℝ)
  let C : ℝ := (A*B)*M
  let F : ℝ → ℂ := fun s => ∑delta : Fin n → Bool,
    ∫xi in parityOriginalActualFullQFrequencyCube434 T,
      parityOriginalHistoricalCauchyAtDelta434Four
        d L E band slot delta xi (2*Real.pi*s) K J alpha beta signed Y
  have hM : 0≤M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro delta hdelta
    apply integral_nonneg
    intro xi
    apply Finset.sum_nonneg
    intro u hu
    positivity
  have hC : 0≤C := mul_nonneg (mul_nonneg hA hB) hM
  have hMeasRho : StronglyMeasurable (fun rho : ℝ =>
      ∑delta : Fin n → Bool,
        ∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalCauchyAtDelta434Four
            d L E band slot delta xi rho K J alpha beta signed Y) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro delta hdelta
    have hJoint := parity_original_historical_Cauchy_joint_mellin_Q_continuous434_four
      d L E hL hd band slot delta K J alpha beta signed Y
    exact hJoint.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Fin n → ℝ)).restrict
        (parityOriginalActualFullQFrequencyCube434 T))
  have hMeas : AEStronglyMeasurable F :=
    (hMeasRho.comp_measurable
      (by fun_prop : Measurable (fun s : ℝ => 2*Real.pi*s))).aestronglyMeasurable
  have hBound (s : ℝ) : ‖F s‖≤C := by
    have hOne (delta : Fin n → Bool) :
        ‖∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalCauchyAtDelta434Four
            d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed Y‖ ≤
        (A*B) * (∫xi in parityOriginalActualFullQFrequencyCube434 T,
          ∑u∈Finset.Ioc 0 Y,
            ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
              d L E u signed band slot delta xi‖ *
              ((4*u+1).divisors.card:ℝ)) :=
      parity_original_historical_Cauchy_Qcube_rho_tau_bound_lean434_four
        d L E hL hd band slot delta K J alpha beta signed Y
        (2*Real.pi*s) T A B hA hB hAlpha hBeta
    change ‖∑delta : Fin n → Bool,
      ∫xi in parityOriginalActualFullQFrequencyCube434 T,
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta xi (2*Real.pi*s)
            K J alpha beta signed Y‖≤(A*B)*M
    calc
      _ ≤ ∑delta : Fin n → Bool,
        ‖∫xi in parityOriginalActualFullQFrequencyCube434 T,
          parityOriginalHistoricalCauchyAtDelta434Four
            d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed Y‖ := norm_sum_le _ _
      _ ≤ ∑delta : Fin n → Bool, (A*B)*
          (∫xi in parityOriginalActualFullQFrequencyCube434 T,
            ∑u∈Finset.Ioc 0 Y,
              ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
                d L E u signed band slot delta xi‖ *
                ((4*u+1).divisors.card:ℝ)) := by
          apply Finset.sum_le_sum
          intro delta hdelta
          exact hOne delta
      _ = (A*B)*M := by dsimp [M]; rw [Finset.mul_sum]
  have hMain := parity_original_true_Psi_Mellin_high_outer_L1_bound434
    L Psi hSmooth hSupport R hR H C hC F hMeas hBound
  simpa only [F,C,M] using hMain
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
set_option maxHeartbeats 1500000
/-- Exact original historical finite Boolean Q-allocation sum is
jointly continuous in the real inverse-Mellin s and original N-dimensional
Q Fourier xi. This uses actual source one-allocation continuity
at rho=2πs, no inlining or loss of selected/skipped Q prime tuples. -/
theorem parity_original_historical_allocation_joint_s_Q_short434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    Continuous (fun p : ℝ × (Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ) =>
      ∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta p.2 (2*Real.pi*p.1)
          K J alpha beta signed Y) := by
  classical
  apply continuous_finsetSum
  intro delta hdelta
  exact parity_original_historical_Cauchy_single_joint_s_Q_continuous434_four
    d L E hL hd band slot delta K J alpha beta signed Y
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
set_option maxHeartbeats 1500000
/-- Literal original Parity(4.7) source integrand, the REAL Ψ-Mellin
kernel times the complete historical 2^N allocation sum of e/n
Bprime amplitudes, is JOINTLY continuous on (s,xi). Does NOT
introduce a duplicated Fourier gate or a fake pointwise s cutoff.
This is the native proof of compact source Fubini integrability. -/
theorem parity_original_historical_Psi_Mellin_allocation_joint_short434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    Continuous (fun p : ℝ × (Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ) =>
      parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport p.1 *
      (∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot delta p.2 (2*Real.pi*p.1)
          K J alpha beta signed Y)) :=
  ((parity_original_true_Psi_Mellin_kernel_s_continuous_short434
      L Psi hSmooth hSupport).comp continuous_fst).mul
    (parity_original_historical_allocation_joint_s_Q_short434_four
      d L E hL hd band slot K J alpha beta signed Y)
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
/-- The COMPLETE original signed historical Parity(4.7) source at ONE
reserved Q slot has lawful FULL REAL Ψ-Mellin↔N-dimensional Q Fourier
Fubini. This is noncompact in s; the source kernel is Schwartz and
the actual Q-positive B590 shifted τ(u+2) sum is an integrable
uniform majorant independent of s. No false compactification,
no exchange between complex different reserved slots, no new
selected-Q gate or fictitious Y0/Ybox pointwise identity.
This theorem keeps the genuine Y cutoff and exact 2πs Mellin phase. -/
theorem parity_original_historical_single_slot_full_Psi_Mellin_Q_Fubini434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (T : ℝ)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hAlpha : ∀m∈K,‖alpha m‖≤A)
    (hBeta : ∀n∈J,‖beta n‖≤B)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64) :
    (∫xi in parityOriginalActualFullQFrequencyCube434 T,
      ∫s : ℝ,
        parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
          (∑delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 d L) band slot).length → Bool,
            parityOriginalHistoricalCauchyAtDelta434Four
              d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed Y)) =
    (∫s : ℝ,
      ∫xi in parityOriginalActualFullQFrequencyCube434 T,
        parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
          (∑delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 d L) band slot).length → Bool,
            parityOriginalHistoricalCauchyAtDelta434Four
              d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed Y)) := by
  classical
  let n := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length
  let Kpsi : ℝ → ℂ := parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport
  let M : (Fin n → ℝ) → ℝ := fun xi =>
    (A*B)*(∑delta : Fin n → Bool,
      ∑u∈Finset.Ioc 0 Y,
        ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
          d L E u signed band slot delta xi‖ *
          ((4*u+1).divisors.card:ℝ))
  let F : ℝ → (Fin n → ℝ) → ℂ := fun s xi =>
    Kpsi s * (∑delta : Fin n → Bool,
      parityOriginalHistoricalCauchyAtDelta434Four
        d L E band slot delta xi (2*Real.pi*s) K J alpha beta signed Y)
  have hKInt : Integrable Kpsi := parity_original_true_Psi_Mellin_kernel_integrable434
    L Psi hSmooth hSupport
  have hMCont : Continuous M := by
    dsimp [M]
    apply Continuous.mul continuous_const
    apply continuous_finsetSum
    intro delta hdelta
    apply continuous_finsetSum
    intro u hu
    exact (parity_original_actual_signed_window_fullQ_fibre_continuous434
      d L E u signed band slot delta).norm.mul_const _
  have hMInt : IntegrableOn M (parityOriginalActualFullQFrequencyCube434 T) :=
    hMCont.continuousOn.integrableOn_compact
      (parity_original_true_full_Q_frequency_cube_compact434 T)
  have hMnonneg (xi : Fin n → ℝ) : 0≤M xi := by
    dsimp [M]
    apply mul_nonneg (mul_nonneg hA hB)
    apply Finset.sum_nonneg
    intro delta hdelta
    apply Finset.sum_nonneg
    intro u hu
    positivity
  have hFCont : Continuous (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) :=
    parity_original_historical_Psi_Mellin_allocation_joint_short434_four
      d L E hL hd band slot Psi hSmooth hSupport K J alpha beta signed Y
  have hPoint (s : ℝ) (xi : Fin n → ℝ) :
      ‖F s xi‖≤‖Kpsi s‖*M xi := by
    have hSingle (delta : Fin n → Bool) :=
      parity_original_historical_Cauchy_pointwise_tau434_four
        d L E hL hd band slot delta xi K J alpha beta signed Y
        (2*Real.pi*s) A B hA hB hAlpha hBeta
    have hBound :
        ‖∑delta : Fin n → Bool,
            parityOriginalHistoricalCauchyAtDelta434Four
              d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed Y‖ ≤ M xi := by
      calc
        _ ≤ ∑delta : Fin n → Bool,
          ‖parityOriginalHistoricalCauchyAtDelta434Four
              d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed Y‖ := norm_sum_le _ _
        _ ≤ ∑delta : Fin n → Bool,(A*B)*
            (∑u∈Finset.Ioc 0 Y,
              ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
                d L E u signed band slot delta xi‖ *
                ((4*u+1).divisors.card:ℝ)) := by
              apply Finset.sum_le_sum
              intro delta hdelta
              exact hSingle delta
        _ = M xi := by dsimp [M]; rw [Finset.mul_sum]
    change ‖Kpsi s * (∑delta : Fin n → Bool,
      parityOriginalHistoricalCauchyAtDelta434Four
        d L E band slot delta xi (2*Real.pi*s) K J alpha beta signed Y)‖ ≤
        ‖Kpsi s‖*M xi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hBound (norm_nonneg (Kpsi s))
  have hSwap := parity_original_true_high_Mellin_Q_Fubini_dominated434
    (0:ℝ) T Kpsi M F hKInt hMInt hMnonneg hFCont hPoint
  have hAll : ({s : ℝ | (0:ℝ)≤‖s‖}) = Set.univ := by
    ext s
    simp
  rw [hAll] at hSwap
  simp only [setIntegral_univ] at hSwap
  simpa only [F,Kpsi,M,n] using hSwap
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
set_option maxHeartbeats 2500000
/-- The genuine original signed 20! Q-labelled historical B590
arithmetic τ(u+2) weight separates WITHOUT paying another Q gate:

  Σ_{1≤u≤Y} |B590_src(u,δ,ξ)| τ(u+2)
   ≤ [Σ_{1≤u≤Y} W1(P,u) τ(u+2)] × ∏_i |F(f_{δi})(ξ_i)|.

This holds at ANY original finite Y, signed ε=1 or ε=E, and
historical selected e window. Source original QSkip factorials
are already inside the W1 mass. -/
theorem parity_original_signed_fullQ_tau_source_separates_W1_gate434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L) (signed : Bool)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (xi : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (Y : ℕ) :
    (∑u∈Finset.Ioc 0 Y,
      ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
        d L E u signed band slot delta xi‖ *
        ((4*u+1).divisors.card:ℝ)) ≤
    (∑u∈Finset.Ioc 0 Y,
      sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
        ((4*u+1).divisors.card:ℝ)) *
      (∏i : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length,
          ‖(𝓕 (sourceBufferedGate 20 (delta i)) : 𝓢(ℝ,ℂ)) (xi i)‖) := by
  let Q : ℝ := ∏i : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length,
      ‖(𝓕 (sourceBufferedGate 20 (delta i)) : 𝓢(ℝ,ℂ)) (xi i)‖
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hOne (u : ℕ) :
      ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
        d L E u signed band slot delta xi‖ ≤
      sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u * Q :=
    parity_original_actual_signed_fullQ_window_fibre_norm_le_W1_gate434
      d L E hL u signed band slot delta xi
  calc
    _ ≤ ∑u∈Finset.Ioc 0 Y,
        (sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u * Q) *
          ((4*u+1).divisors.card:ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      exact mul_le_mul_of_nonneg_right (hOne u) (Nat.cast_nonneg _)
    _ = (∑u∈Finset.Ioc 0 Y,
      sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
        ((4*u+1).divisors.card:ℝ)) * Q := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = _ := rfl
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
set_option maxHeartbeats 1800000
/-- TRUE SOURCE fixed-δ ORIGINAL shifted τ B590 Q Fourier mass,
in the actual physical cube, bounded by ONE original arithmetic
W1(P,u)τ(u+2) scalar times the FULL ℝ^N Fourier variation of
ONE common source Q gate. No second selected-Q prime phase,
no Q factorial multiplicity, no unjustified signed subsum norm.
Q-integrability is proved from literal finite-source continuity
on a compact cube, not stipulated. -/
theorem parity_original_signed_fullQ_tau_Qcube_integral_le_W1_L1434_four
    (d : ℕ) (L E T : ℝ) (hL : 0<L) (signed : Bool)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) :
    (∫xi in parityOriginalActualFullQFrequencyCube434 T,
      ∑u∈Finset.Ioc 0 Y,
        ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
          d L E u signed band slot delta xi‖ *
        ((4*u+1).divisors.card:ℝ)) ≤
    (∑u∈Finset.Ioc 0 Y,
      sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
        ((4*u+1).divisors.card:ℝ)) *
      (∫xi : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → ℝ,
        ‖parityOriginalActualPostCauchyQGate434 E
          (sourceActualSortedFrequencyScales 20 d L band slot) xi delta‖) := by
  let n := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length
  let S : Set (Fin n → ℝ) := parityOriginalActualFullQFrequencyCube434 T
  let G : (Fin n → ℝ) → ℂ := fun xi =>
    parityOriginalActualPostCauchyQGate434 E
      (sourceActualSortedFrequencyScales 20 d L band slot) xi delta
  let M : (Fin n → ℝ) → ℝ := fun xi =>
    ∑u∈Finset.Ioc 0 Y,
      ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
        d L E u signed band slot delta xi‖ *
      ((4*u+1).divisors.card:ℝ)
  let W : ℝ := ∑u∈Finset.Ioc 0 Y,
      sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
        ((4*u+1).divisors.card:ℝ)
  have hW : 0≤W := by
    dsimp [W]
    apply Finset.sum_nonneg
    intro u hu
    exact mul_nonneg (source_original_W1_nonneg _ _) (Nat.cast_nonneg _)
  have hMcont : Continuous M := by
    dsimp [M]
    apply continuous_finsetSum
    intro u hu
    exact (parity_original_actual_signed_window_fullQ_fibre_continuous434
      d L E u signed band slot delta).norm.mul_const _
  have hMInt : IntegrableOn M S :=
    hMcont.continuousOn.integrableOn_compact
      (parity_original_true_full_Q_frequency_cube_compact434 T)
  have hGInt : Integrable (fun xi : Fin n → ℝ => ‖G xi‖) :=
    (parity_original_actual_post_cauchy_Q_gate_integrable434 E
      (sourceActualSortedFrequencyScales 20 d L band slot) delta).norm
  have hPoint (xi : Fin n → ℝ) : M xi≤W*‖G xi‖ := by
    have h := parity_original_signed_fullQ_tau_source_separates_W1_gate434_four
      d L E hL signed band slot delta xi Y
    rw [parity_original_actual_post_cauchy_Q_gate_norm434 E
      (sourceActualSortedFrequencyScales 20 d L band slot)]
    exact h
  calc
    (∫xi in S,M xi) ≤ ∫xi in S,W*‖G xi‖ :=
      integral_mono hMInt ((hGInt.const_mul W).integrableOn) (fun xi => hPoint xi)
    _ = W*(∫xi in S,‖G xi‖) := integral_const_mul _ _
    _ ≤ W*(∫xi : Fin n → ℝ,‖G xi‖) :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hGInt (Filter.Eventually.of_forall
          (fun xi => norm_nonneg (G xi)))) hW
end Green64Analytic.Parity
end
end
