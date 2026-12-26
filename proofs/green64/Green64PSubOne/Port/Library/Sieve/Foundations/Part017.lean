module

public import Green64.Library.Sieve.Foundations.Part017
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part016

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part017` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 15000000
/-- The exact **historical SELECTED-e physical** e-only × H(vStar) nonzero-Mellin rho
representation after integrating genuine B590 f0/f1 source Fourier
gates over the real N-dimensional box and summing all original
shift-two factorizations mn=4*u+1. Source W1/P odd parity and
reserved prime are carried in actual native H(vStar). -/
def parityOriginalShiftTwoSignedBilinearMellinSelectedEHBox434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) : ℂ :=
  ∫ ξ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ,
    (∑ u ∈ Finset.Ioc 0 Y,
      (parityOriginalSignedWindowSourceMellinHAtU434 d L E u signed band slot K α 1
          (1 : DirichletCharacter ℂ 1) 0 0 rho ξ *
        (Psi ((u:ℝ)/Real.exp L):ℂ)) *
        (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
          α z.1*β z.2))
    ∂(Measure.pi (fun _ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length =>
      (volume : Measure ℝ).restrict (Set.Icc (-T) T)))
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
set_option maxHeartbeats 15000000
/-- True ORIGINAL full-source h=-2 alpha beta B590 Fourier BOX
bilinear equality to selected e^(i rho) × physical v^(i rho) H_0(vStar)
for ANY real Mellin frequency rho. Every original Q/P W1/parity
factor and all alpha_m beta_n remain literal, with 20! factorial
normalization once and real product Lebesgue Fubini. The source
B590 frequency box is not evaluated at ξ=0. The separate Mellin
inversion of Psi, historical epsilon, and nonzero reserved p^(iσ)
are still distinct mathematical obligations. -/
theorem parity_original_hminus2_signed_bilinear_mellin_inside_e_fourier_box_eq_source_H434_four
    (d : ℕ) (L E : ℝ) (hL : 0 < L)
    (hd : d = sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) :
    parityOriginalShiftTwoSignedBilinearMellinInsideEBox434Four d L E band slot
      Psi K J α β signed rho Y T =
    parityOriginalShiftTwoSignedBilinearMellinSelectedEHBox434Four d L E band slot
      Psi K J α β signed rho Y T := by
  let μ : Measure (Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ) :=
    Measure.pi (fun _ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length =>
      (volume : Measure ℝ).restrict (Set.Icc (-T) T))
  let H := fun (u : ℕ) (ξ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ) =>
    parityOriginalSignedWindowSourceMellinHAtU434 d L E u signed band slot K α 1
      (1 : DirichletCharacter ℂ 1) 0 0 rho ξ
  let C : ℕ → ℂ := fun u =>
    (Psi ((u:ℝ)/Real.exp L):ℂ) *
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α z.1*β z.2)
  have hPos (u : ℕ) (hu : u ∈ Finset.Ioc 0 Y) : u ≠ 0 := by
    exact (Finset.mem_Ioc.mp hu).1.ne'
  have hA (u : ℕ) (hu : u ∈ Finset.Ioc 0 Y) :
      Integrable (H u) μ ∧
      sourceOriginalPureMellinPhase434 rho u *
        parityOriginalSignedB590InsideEAtU434 d L E u signed band slot T =
        ∫ ξ, H u ξ ∂μ :=
    parity_original_signed_window_A_box_mellin_H_integral434
      d L E hL hd u (hPos u hu) signed band slot K α 1
        (1 : DirichletCharacter ℂ 1) 0 0 rho T
  have hInt (u : ℕ) (hu : u ∈ Finset.Ioc 0 Y) :
      Integrable (fun ξ => H u ξ * C u) μ :=
    (hA u hu).1.mul_const _
  unfold parityOriginalShiftTwoSignedBilinearMellinInsideEBox434Four
    parityOriginalShiftTwoSignedBilinearMellinSelectedEHBox434Four
  calc
    (∑ u ∈ Finset.Ioc 0 Y,
      (sourceOriginalPureMellinPhase434 rho u *
        parityOriginalSignedB590InsideEAtU434 d L E u signed band slot T *
        (Psi ((u:ℝ)/Real.exp L):ℂ)) *
        (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
          α z.1*β z.2)) =
      ∑ u ∈ Finset.Ioc 0 Y, ∫ ξ, H u ξ * C u ∂μ := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [integral_mul_const, ←(hA u hu).2]
        ring
    _ = ∫ ξ, ∑ u ∈ Finset.Ioc 0 Y, H u ξ * C u ∂μ :=
      (integral_finsetSum (Finset.Ioc 0 Y) hInt).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      apply Finset.sum_congr rfl
      intro u hu
      dsimp [H,C]
      ring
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
set_option maxHeartbeats 17000000
/-- ORIGINAL h=-2 full 20!-labelled independent signed source
is O_A(x L^-A)-close to the REAL Parity (4.5) e-window FILTERED
Fourier/Mellin selected-e and physical a_v(v)=v^(i rho)W1(P,v)
epsilon(v)H_0(vStar) integral, individually for epsilon=1,E.
Actual alpha_m beta_n, Psi(u/x), all Q labels and B590 f0/f1
integrations are retained. This is NOT a universal E Theorem 4.1,
NOT a proof of Parity (4.17) and NOT a nonzero reserved sigma source. -/
theorem parity_eventually_original_signed_hminus2_source_to_selected_e_physical_H_box_all_log434_four
    (betaP A : ℝ) (hbetaP : 0 < betaP)
    (jQ : ℕ)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ ≤ betaP/4) :
    ∀ᶠ L : ℝ in atTop,
      (3:ℝ)^16 ≤ L ∧ jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
      ∀ (E : ℝ), 1 ≤ E → E ≤ Real.exp ((1-betaP)*L) →
      ∀ (Psi : ℝ → ℝ), Function.support Psi ⊆ Set.Icc 1 2 →
        (∀ t, 0 ≤ Psi t) → (∀ t, Psi t ≤ 1) →
      ∀ (slot : Fin 20) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (Acoef Bcoef : ℝ), 0 ≤ Acoef → 0 ≤ Bcoef →
        (∀ m ∈ K, ‖α m‖ ≤ Acoef) →
        (∀ n ∈ J, ‖β n‖ ≤ Bcoef) →
      ∀ (signed : Bool) (rho : ℝ),
      ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
          (sourceOriginalLiteralDepth 20 L) L Psi K J α β signed rho
          ⌊2*Real.exp L⌋₊ -
        parityOriginalShiftTwoSignedBilinearMellinSelectedEHBox434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi K J α β signed rho ⌊2*Real.exp L⌋₊ L‖ ≤
        4*Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_signed_hminus2_source_to_inside_e_box_all_log434_four
    betaP A hbetaP jQ hBand] with L h
  refine ⟨h.1,h.2.1,?_⟩
  intro band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  rw [←parity_original_hminus2_signed_bilinear_mellin_inside_e_fourier_box_eq_source_H434_four
    (sourceOriginalLiteralDepth 20 L) L E (by nlinarith [h.1]) rfl
    band slot Psi K J α β signed rho ⌊2*Real.exp L⌋₊ L]
  exact h.2.2 band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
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
set_option maxHeartbeats 18000000
/-- The ACTUAL independently signed Parity (4.7) SOURCE physical H0
BOX Fourier/Mellin integral with selected e as the outermost
finite sum and all actual original h=-2 alpha_m beta_n fibres.
No postulated independence: a_e(e,delta,xi) is the source native
selected-Q Fourier Mellin coefficient; physical v bears W1/P parity
and the genuine reserved prime H_0(vStar). -/
def parityOriginalShiftTwoSignedBilinearMellinWindowHEFirst434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) : ℂ :=
  ∫ ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ,
    ∑ e ∈ parityOriginalSignedWindowHEFirstSupport434 d L E band slot,
      ∑ u ∈ Finset.Ioc 0 Y,
        (parityOriginalSignedWindowHAtE434 d L E u signed band slot K α 1
          (1 : DirichletCharacter ℂ 1) 0 0 rho ξ e *
          (Psi ((u:ℝ)/Real.exp L):ℂ)) *
          (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
            α z.1*β z.2)
    ∂(Measure.pi (fun _ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length =>
      (volume : Measure ℝ).restrict (Set.Icc (-T) T)))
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
set_option maxHeartbeats 18000000
/-- Exact N-dimensional REAL Lebesgue Fourier integrals and genuine
source selected-e product support: original signed physical H BOX
is equal to the selected e-FIRST H0 physical integral with full
h=-2 alpha_m beta_n convolution. Neither σ=0 nor the factorial
normalization has been modified. The ε=1/E signs are not combined. -/
theorem parity_original_signed_selected_e_H_box_eq_e_first434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) :
    parityOriginalShiftTwoSignedBilinearMellinSelectedEHBox434Four
      d L E band slot Psi K J α β signed rho Y T =
    parityOriginalShiftTwoSignedBilinearMellinWindowHEFirst434Four
      d L E band slot Psi K J α β signed rho Y T := by
  let M := parityOriginalSignedWindowHEFirstSupport434 d L E band slot
  let U := Finset.Ioc 0 Y
  let F : ℕ → ℕ → (Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ) → ℂ :=
    fun e u ξ => parityOriginalSignedWindowHAtE434
      d L E u signed band slot K α 1 (1 : DirichletCharacter ℂ 1) 0 0 rho ξ e
  let S : ℕ → ℂ := fun u => (Psi ((u:ℝ)/Real.exp L):ℂ)
  let B : ℕ → ℂ := fun u =>
    ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u, α z.1*β z.2
  unfold parityOriginalShiftTwoSignedBilinearMellinSelectedEHBox434Four
    parityOriginalShiftTwoSignedBilinearMellinWindowHEFirst434Four
  apply integral_congr_ae
  filter_upwards [] with ξ
  change (∑ u ∈ U,
      (parityOriginalSignedWindowSourceMellinHAtU434 d L E u signed
        band slot K α 1 (1 : DirichletCharacter ℂ 1) 0 0 rho ξ * S u) * B u) =
    ∑ e ∈ M, ∑ u ∈ U, (F e u ξ * S u) * B u
  calc
    _ = ∑ u ∈ U, ((∑ e ∈ M, F e u ξ) * S u) * B u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [parity_original_signed_window_H_integrand_eq_e_first434
        d L E u signed band slot K α 1 (1 : DirichletCharacter ℂ 1) 0 0 rho ξ]
    _ = ∑ u ∈ U, ∑ e ∈ M, (F e u ξ * S u) * B u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_mul,Finset.sum_mul]
    _ = _ := Finset.sum_comm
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
set_option maxHeartbeats 17000000
/-- ORIGINAL full Q/P factorial source with each ε=1/E branch
is O_A(exp(L)*L^-A)-close to the *ACTUAL* historical e-FIRST physical
Parity (4.7) Fourier B' representation, with true selected-e support
E L^-88<=e<=E, true B590 f0/f1 gates, full Mellin rho,
real N-dimensional Lebesgue box, unchanged Ψ(u/exp L),
full h=-2 α_m β_n, reserved Q prime H_0 and independent signed
W1(P,v)ε(v). No new phase σ≠0, character correlation (4.17),
Cauchy/TypeII or Green64 conclusion is claimed. -/
theorem parity_eventually_original_signed_hminus2_source_to_e_first_physical_H_box_all_log434_four
    (betaP A : ℝ) (hbetaP : 0 < betaP)
    (jQ : ℕ)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ ≤ betaP/4) :
    ∀ᶠ L : ℝ in atTop,
      (3:ℝ)^16 ≤ L ∧ jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
      ∀ (E : ℝ), 1 ≤ E → E ≤ Real.exp ((1-betaP)*L) →
      ∀ (Psi : ℝ → ℝ), Function.support Psi ⊆ Set.Icc 1 2 →
        (∀ t, 0 ≤ Psi t) → (∀ t, Psi t ≤ 1) →
      ∀ (slot : Fin 20) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (Acoef Bcoef : ℝ), 0 ≤ Acoef → 0 ≤ Bcoef →
        (∀ m ∈ K, ‖α m‖ ≤ Acoef) →
        (∀ n ∈ J, ‖β n‖ ≤ Bcoef) →
      ∀ (signed : Bool) (rho : ℝ),
      ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
          (sourceOriginalLiteralDepth 20 L) L Psi K J α β signed rho
          ⌊2*Real.exp L⌋₊ -
        parityOriginalShiftTwoSignedBilinearMellinWindowHEFirst434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi K J α β signed rho ⌊2*Real.exp L⌋₊ L‖ ≤
        4*Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_signed_hminus2_source_to_selected_e_physical_H_box_all_log434_four
    betaP A hbetaP jQ hBand] with L h
  refine ⟨h.1,h.2.1,?_⟩
  intro band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  rw [←parity_original_signed_selected_e_H_box_eq_e_first434_four
    (sourceOriginalLiteralDepth 20 L) L E band slot
    Psi K J α β signed rho ⌊2*Real.exp L⌋₊ L]
  exact h.2.2 band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
end Green64Analytic.Parity
end
end
