module

public import Green64.Library.Sieve.Foundations.Part016
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part013

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part016` to the shift 4u+1.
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
/-- The genuine original signed ε=1/E physical h=-2 B590 Fourier-box bilinear
with nonzero Mellin phase u^(i rho), where u=mn-2 on its actual
positive source carrier. This is the source B590 sum, not a fabricated
separable alpha/beta twist. -/
def parityOriginalShiftTwoSignedBilinearMellinFourierBox434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) : ℂ :=
  ∑ u ∈ Finset.Ioc 0 Y,
    (sourceOriginalPureMellinPhase434 rho u *
      parityOriginalSignedPhysicalABoxAtU434 d L E u signed band slot T *
      (Psi ((u:ℝ)/Real.exp L):ℂ)) *
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α z.1*β z.2)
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
/-- The exact **physical** e-only × H(vStar) nonzero-Mellin rho
representation after integrating genuine B590 f0/f1 source Fourier
gates over the real N-dimensional box and summing all original
shift-two factorizations mn=4*u+1. Source W1/P odd parity and
reserved prime are carried in actual native H(vStar). -/
def parityOriginalShiftTwoSignedBilinearMellinHBox434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) : ℂ :=
  ∫ ξ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ,
    (∑ u ∈ Finset.Ioc 0 Y,
      (parityOriginalSignedSourceMellinHAtU434 d L E u signed band slot K α 1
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
theorem parity_original_hminus2_signed_bilinear_mellin_fourier_box_eq_source_H434_four
    (d : ℕ) (L E : ℝ) (hL : 0 < L)
    (hd : d = sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) :
    parityOriginalShiftTwoSignedBilinearMellinFourierBox434Four d L E band slot
      Psi K J α β signed rho Y T =
    parityOriginalShiftTwoSignedBilinearMellinHBox434Four d L E band slot
      Psi K J α β signed rho Y T := by
  let μ : Measure (Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ) :=
    Measure.pi (fun _ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length =>
      (volume : Measure ℝ).restrict (Set.Icc (-T) T))
  let H := fun (u : ℕ) (ξ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ) =>
    parityOriginalSignedSourceMellinHAtU434 d L E u signed band slot K α 1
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
        parityOriginalSignedPhysicalABoxAtU434 d L E u signed band slot T =
        ∫ ξ, H u ξ ∂μ :=
    parity_original_signed_A_box_mellin_H_integral434
      d L E hL hd u (hPos u hu) signed band slot K α 1
        (1 : DirichletCharacter ℂ 1) 0 0 rho T
  have hInt (u : ℕ) (hu : u ∈ Finset.Ioc 0 Y) :
      Integrable (fun ξ => H u ξ * C u) μ :=
    (hA u hu).1.mul_const _
  unfold parityOriginalShiftTwoSignedBilinearMellinFourierBox434Four
    parityOriginalShiftTwoSignedBilinearMellinHBox434Four
  calc
    (∑ u ∈ Finset.Ioc 0 Y,
      (sourceOriginalPureMellinPhase434 rho u *
        parityOriginalSignedPhysicalABoxAtU434 d L E u signed band slot T *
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
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 15500000
/-- Genuine independent signed Parity ε=1/E original full-Q B590
allocation error after summing all actual h=-2 pairs mn=4*u+1,
real Psi and nonzero Mellin rho source u=mn-2. No sign is absorbed
into alpha_m or beta_n and every original 20! Q label is retained. -/
def parityOriginalSignedShiftTwoBilinearMellinBufferError434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (Y+1),
    (sourceOriginalPureMellinPhase434 rho u *
      (((parityOriginalSignedFullQBufferDefectAtU434
         d L E band slot signed u * Psi ((u:ℝ)/Real.exp L):ℝ):ℂ))) *
    (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
      α z.1*β z.2)
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 15500000
/-- True SOURCE Parity signed ε=1/E pre-Cauchy B590 smooth allocation
error is controlled by the SAME original discarded-Ppart W1τ mass
as the old odd-projected buffer, for ANY Mellin rho. The signed E
branch is NOT nonnegative, hence the proof explicitly uses its
independent original Q factorial TOTAL VARIATION≤W1(P,u) and the
retained β/4 Ppart signed defect ZERO at each u with Ψ≠0.

No false pointwise τ(4*u+1)≤polylog and no sqrt(correlation) estimate. -/
theorem parity_original_signed_mellin_buffer_pre_cauchy_tau434_four
    (betaP : ℝ) (hbetaP : 0 < betaP)
    (d : ℕ) (L E : ℝ) (hL : 0 < L)
    (hElo : 1 ≤ E) (hEhi : E ≤ Real.exp ((1-betaP)*L))
    (Psi : ℝ → ℝ)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsi0 : ∀ t, 0 ≤ Psi t) (hPsi1 : ∀ t, Psi t ≤ 1)
    (band : Fin (d+1))
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 band.val ≤ betaP/4)
    (slot : Fin 20) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : ∀ m ∈ K, ‖α m‖ ≤ A)
    (hβ : ∀ n ∈ J, ‖β n‖ ≤ B)
    (signed : Bool) (rho : ℝ) :
    ‖parityOriginalSignedShiftTwoBilinearMellinBufferError434Four
      d L E band slot Psi K J α β signed rho (⌊2*Real.exp L⌋₊)‖ ≤
      A*B*(∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
        if parityOriginalPhysicalPcapBeta434 betaP L u then (0:ℝ)
        else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
          ((4*u+1).divisors.card:ℝ)) := by
  let Y := ⌊2*Real.exp L⌋₊
  let D := parityOriginalSignedFullQBufferDefectAtU434 d L E band slot signed
  let C := fun u => ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
    α z.1 * β z.2
  have hD (u : ℕ) : |D u| ≤
      sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u :=
    parity_original_signed_buffer_defect_abs_le_W1434 d L E hL band slot signed u
  have hRetained (u : ℕ) (hLarge : Real.exp L ≤ (u:ℝ))
      (hCap : parityOriginalPhysicalPcapBeta434 betaP L u) : D u = 0 := by
    have hu : u ≠ 0 := by
      intro hz
      subst u
      have hp := Real.exp_pos L
      norm_num at hLarge
      linarith
    exact parity_original_signed_buffer_defect_retained_zero434
      betaP hbetaP d L E hL hElo hEhi u hu hLarge hCap
      band hBand slot signed
  have hTerm (u : ℕ) (hu : u ∈ Finset.range (Y+1)) :
      ‖sourceOriginalPureMellinPhase434 rho u *
         (((D u * Psi ((u:ℝ)/Real.exp L):ℝ):ℂ)) * C u‖ ≤
      A*B*(if parityOriginalPhysicalPcapBeta434 betaP L u then (0:ℝ)
        else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
          ((4*u+1).divisors.card:ℝ)) := by
    rw [norm_mul,norm_mul,source_original_pure_mellin_phase_norm_one434,one_mul]
    have hC := parity_original_shift_two_bilinear_fibre_norm_le_tau434_four
      K J u α β A B hA hB hα hβ
    have hPsiPos := hPsi0 ((u:ℝ)/Real.exp L)
    have hPsiHi := hPsi1 ((u:ℝ)/Real.exp L)
    by_cases hCap : parityOriginalPhysicalPcapBeta434 betaP L u
    · by_cases hPsiZero : Psi ((u:ℝ)/Real.exp L)=0
      · simp [hCap,hPsiZero]
      · have hS : ((u:ℝ)/Real.exp L) ∈ Set.Icc (1:ℝ) 2 :=
          hSupport (by simpa [Function.mem_support] using hPsiZero)
        have huLarge : Real.exp L ≤ (u:ℝ) := by
          have hExp : 0 < Real.exp L := Real.exp_pos _
          have h := (le_div_iff₀ hExp).mp hS.1
          simpa only [one_mul] using h
        have hZero := hRetained u huLarge hCap
        simp [hCap,hZero]
    · simp only [if_neg hCap]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg hPsiPos]
      have hProd : |D u| * Psi ((u:ℝ)/Real.exp L) ≤
          sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u := by
        calc
          _ ≤ |D u| := mul_le_of_le_one_right (abs_nonneg _) hPsiHi
          _ ≤ _ := hD u
      calc
        _ ≤ (|D u| * Psi ((u:ℝ)/Real.exp L)) *
            (((4*u+1).divisors.card:ℝ)*A*B) :=
              mul_le_mul_of_nonneg_left hC
                (mul_nonneg (abs_nonneg _) hPsiPos)
        _ ≤ sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
            (((4*u+1).divisors.card:ℝ)*A*B) :=
              mul_le_mul_of_nonneg_right hProd (by positivity)
        _ = A*B*(sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
            ((4*u+1).divisors.card:ℝ)) := by ring
  unfold parityOriginalSignedShiftTwoBilinearMellinBufferError434Four
  let W : ℕ → ℂ := fun u =>
    (sourceOriginalPureMellinPhase434 rho u *
      (((D u*Psi ((u:ℝ)/Real.exp L):ℝ):ℂ)))*C u
  have hTriangle := norm_sum_le (Finset.range (Y+1)) W
  calc
    _ ≤ ∑ u ∈ Finset.range (Y+1), ‖W u‖ := hTriangle
    _ ≤ ∑ u ∈ Finset.range (Y+1),
        A*B*(if parityOriginalPhysicalPcapBeta434 betaP L u then (0:ℝ)
          else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
          ((4*u+1).divisors.card:ℝ)) := Finset.sum_le_sum hTerm
    _ = _ := by rw [←Finset.mul_sum]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 16000000
/-- Individually signed Parity(4.7) ε=1 or ε=E ORIGINAL full
20!-labelled source B590 allocation buffer error before Cauchy:
for arbitrary fixed beta>0 and requested inverse-log A, every
physical reserved band, every bounded original alpha_m beta_n
with true mn=4*u+1 and EVERY Mellin rho, the signed buffer error is
≤Acoef Bcoef exp(L)L^-A. This uses native original signed total
variation ≤W1(P,u), retained beta/4 Ppart defect ZERO, and genuine
shifted fourth-divisor Rankin; no nonnegativity or odd-projector
replacement for ε=E, and no false alpha_m beta_n separability.
This closes the SOURCE allocation error for each signed branch,
not by itself the entire source-to-signed-H Fourier inverse.
-/
theorem parity_eventually_original_hminus2_signed_mellin_buffer_all_log434_four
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
      ‖parityOriginalSignedShiftTwoBilinearMellinBufferError434Four
        (sourceOriginalLiteralDepth 20 L) L E band slot
        Psi K J α β signed rho (⌊2*Real.exp L⌋₊)‖ ≤
        Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_beta_Pcap_discard_W1_shifted_tau_all_log434_four
      betaP A hbetaP,
    parity_eventually_original_reserved_Q_band_in_moving_depth434 jQ] with
    L hRankin hDepth
  refine ⟨hRankin.1,hDepth,?_⟩
  intro band hb E hElo hEhi Psi hSupport hPsi0 hPsi1
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  have hLp : 0 < L := by nlinarith [hRankin.1]
  have hActual : (6/5:ℝ)*sourceOriginalQActualExponent 20 band.val ≤ betaP/4 := by
    rw [hb]; exact hBand
  have hPre := parity_original_signed_mellin_buffer_pre_cauchy_tau434_four
    betaP hbetaP (sourceOriginalLiteralDepth 20 L) L E hLp
    hElo hEhi Psi hSupport hPsi0 hPsi1 band hActual slot
    K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  have hRange := parity_original_beta_shifted_tau_Pcap_range_eq_Ioc434_four
    betaP L hbetaP (le_of_lt hLp) ⌊2*Real.exp L⌋₊
  have hIte :
      (∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
        if parityOriginalPhysicalPcapBeta434 betaP L u then (0:ℝ)
        else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
          ((4*u+1).divisors.card:ℝ)) =
      (∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
        (if parityOriginalPhysicalPcapBeta434 betaP L u then (0:ℝ)
         else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u) *
          ((4*u+1).divisors.card:ℝ)) := by
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hc : parityOriginalPhysicalPcapBeta434 betaP L u <;> simp [hc]
  rw [hIte,hRange] at hPre
  have hAB : 0 ≤ Acoef*Bcoef := mul_nonneg hAcoef hBcoef
  calc
    _ ≤ (Acoef*Bcoef)*
      (∑ u ∈ Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
        (if parityOriginalPhysicalPcapBeta434 betaP L u then (0:ℝ)
          else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u)*
          ((4*u+1).divisors.card:ℝ)) := hPre
    _ ≤ (Acoef*Bcoef)*(Real.exp L*L^(-A)) :=
      mul_le_mul_of_nonneg_left hRankin.2 hAB
    _ = Acoef*Bcoef*Real.exp L*L^(-A) := by ring
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 18000000
/-- Individually signed TRUE historical Parity(4.5) OUTSIDE selected-e window on the
ORIGINAL h=-2 B590 Fourier box: all 20! Q prime labelled tuples,
W1, independent epsilon=1/E multiplicity parity, Psi and the true mn=4*u+1 alpha/beta.
No proxy e-support assumption: outside branches are kept as the actual
truncated Fourier integrals (which need not be zero individually). -/
def parityOriginalShiftTwoSignedBilinearMellinOutsideEBox434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) : ℂ :=
  ∑ u ∈ Finset.Ioc 0 Y,
    (sourceOriginalPureMellinPhase434 rho u *
    (parityOriginalSignedB590OutsideEAtU434 d L E u signed band slot T *
      (Psi ((u:ℝ)/Real.exp L):ℂ))) *
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α z.1*β z.2)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 18000000
/-- TRUE individually signed outside-e-box pre-Cauchy bound after summing all h=-2
alpha_m beta_n factorisations. The retained beta/4 source Ppart has
arbitrary small L^-A leakage; the discarded part has only its honest
source Fourier-variation times the exact W1(u)tau(4*u+1) mass.
This is a bound on a literal COMPLEX source bilinear difference, not
an unconnected variation budget or artificial zero of Fourier gates. -/
theorem parity_eventually_original_signed_hminus2_mellin_outside_e_box_pre_cauchy434_four
    (beta A : ℝ) (hbeta : 0 < beta)
    (jQ : ℕ)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ ≤ beta/4) :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ L ∧ jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ∀ (E : ℝ), 1 ≤ E → E ≤ Real.exp ((1-beta)*L) →
      ∀ (Psi : ℝ → ℝ), Function.support Psi ⊆ Set.Icc 1 2 →
        (∀ t, 0 ≤ Psi t) → (∀ t, Psi t ≤ 1) →
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
      ∀ (slot : Fin 20) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (Acoef Bcoef : ℝ), 0 ≤ Acoef → 0 ≤ Bcoef →
        (∀ m ∈ K, ‖α m‖ ≤ Acoef) →
        (∀ n ∈ J, ‖β n‖ ≤ Bcoef) →
      ∀ (signed : Bool) (rho : ℝ),
      ‖parityOriginalShiftTwoSignedBilinearMellinOutsideEBox434Four
        (sourceOriginalLiteralDepth 20 L) L E band slot Psi K J α β signed rho
        ⌊2*Real.exp L⌋₊ L‖ ≤
      Acoef*Bcoef *
        ((L^(-A)) *
          (∑ u ∈ Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
            sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
            ((4*u+1).divisors.card:ℝ)) +
        (∑ δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → Bool,
          parityOriginalB590FourierBranchVariation434 δ) *
        (∑ u ∈ Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
          (if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
            else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u) *
            ((4*u+1).divisors.card:ℝ))) := by
  filter_upwards [parity_eventually_original_signed_outside_e_Psi_pointwise_bound434
    beta A hbeta jQ hBand] with L h
  refine ⟨h.1,h.2.1,?_⟩
  intro E hE hEcap Psi hSupport hPsi0 hPsi1 band hb slot
    K J α β Acoef Bcoef hA hB hα hβ signed rho
  let Y := ⌊2*Real.exp L⌋₊
  let w : ℕ → ℝ := fun u => sourceOriginalW1
    (sourceOriginalPAllActualBands 20 L) u
  let t : ℝ := ∑ δ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
    band slot).length → Bool,
    parityOriginalB590FourierBranchVariation434 δ
  let c : ℕ → ℝ := fun u => if parityOriginalPhysicalPcapBeta434 beta L u then 0 else t
  let Q : ℕ → ℂ := fun u => parityOriginalSignedB590OutsideEAtU434
    (sourceOriginalLiteralDepth 20 L) L E u signed band slot L *
    (Psi ((u:ℝ)/Real.exp L):ℂ)
  let F : ℕ → ℂ := fun u =>
    ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
      α z.1*β z.2
  have hU (u : ℕ) : ‖Q u‖ ≤ w u*(L^(-A)+c u) :=
    h.2.2 E hE hEcap Psi hSupport hPsi0 hPsi1 u band hb slot signed
  have hF (u : ℕ) : ‖F u‖ ≤
      ((4*u+1).divisors.card:ℝ)*Acoef*Bcoef :=
    parity_original_shift_two_bilinear_fibre_norm_le_tau434_four K J u
      α β Acoef Bcoef hA hB hα hβ
  have hw (u : ℕ) : 0 ≤ w u := source_original_W1_nonneg _ _
  have ht : 0 ≤ t := by
    apply Finset.sum_nonneg
    intro δ hδ
    unfold parityOriginalB590FourierBranchVariation434
    exact Finset.prod_nonneg (by intro i hi; exact integral_nonneg (fun ξ => norm_nonneg _))
  have hPow : 0 ≤ L^(-A) := Real.rpow_nonneg (by linarith [h.1]) _
  have hc (u : ℕ) : 0 ≤ c u := by
    dsimp [c]
    split <;> positivity
  have hterm (u : ℕ) :
      ‖(sourceOriginalPureMellinPhase434 rho u*Q u)*F u‖ ≤ Acoef*Bcoef *
        (w u * ((4*u+1).divisors.card:ℝ) * (L^(-A)+c u)) := by
    rw [norm_mul,norm_mul,source_original_pure_mellin_phase_norm_one434,one_mul]
    have hn : 0 ≤ (w u*(L^(-A)+c u)) :=
      mul_nonneg (hw u) (add_nonneg hPow (hc u))
    have hn2 : 0 ≤ ((4*u+1).divisors.card:ℝ)*Acoef*Bcoef := by positivity
    calc
      _ ≤ (w u*(L^(-A)+c u))*
          (((4*u+1).divisors.card:ℝ)*Acoef*Bcoef) :=
        mul_le_mul (hU u) (hF u) (norm_nonneg _) hn
      _ = _ := by ring
  unfold parityOriginalShiftTwoSignedBilinearMellinOutsideEBox434Four
  calc
    _ ≤ ∑ u ∈ Finset.Ioc 0 Y,
        ‖(sourceOriginalPureMellinPhase434 rho u*Q u)*F u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ Finset.Ioc 0 Y,
        Acoef*Bcoef*(w u*((4*u+1).divisors.card:ℝ)*(L^(-A)+c u)) := by
      apply Finset.sum_le_sum
      intro u hu
      exact hterm u
    _ = Acoef*Bcoef *
        (∑ u ∈ Finset.Ioc 0 Y, w u*((4*u+1).divisors.card:ℝ)*(L^(-A)+c u)) := by
      rw [Finset.mul_sum]
    _ = Acoef*Bcoef *
        (L^(-A)*(∑ u ∈ Finset.Ioc 0 Y,
          w u*((4*u+1).divisors.card:ℝ)) +
         t*(∑ u ∈ Finset.Ioc 0 Y,
          (if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
            else w u)*((4*u+1).divisors.card:ℝ))) := by
      congr 1
      have hSplit (u : ℕ) :
          w u * ((4*u+1).divisors.card:ℝ) * (L^(-A)+c u) =
          L^(-A)*(w u*((4*u+1).divisors.card:ℝ)) +
          t*((if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
              else w u)*((4*u+1).divisors.card:ℝ)) := by
        by_cases hp : parityOriginalPhysicalPcapBeta434 beta L u
        · simp [c,hp]
          ring
        · simp [c,hp]
          ring
      conv_lhs =>
        arg 2
        ext u
        rw [hSplit u]
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 18000000
/-- FULL unconditional separate SIGNED original Parity §4.2 (4.5) source e-window
truncation: the ACTUAL h=-2 complex α_m β_n Fourier-BOX contribution
from selected e OUTSIDE `[E*L^-88,E]` is negligible with arbitrary
inverse-log precision, uniformly in all original reserved Q slots and
all originally allowed `1≤E≤exp((1-beta)L)`.
The retained beta/4 original Ppart uses true real f0/f1 gate support,
and outside window the truncated integral is bounded by Fourier tails,
not assumed zero. The discarded Ppart gets the original weighted
shifted-divisor Rankin estimate times genuine Fourier variation. All
original factorial W1/P parity and source `mn=4*u+1` factors are kept.
The constant 2 is explicit; accuracy A and beta are arbitrary fixed
parameters. This establishes support truncation for the integrated
source object, NOT pointwise ξ support or finished Parity(4.7) a_e. -/
theorem parity_eventually_original_signed_hminus2_mellin_outside_e_fourier_box_all_log434_four
    (beta A : ℝ) (hbeta : 0 < beta)
    (jQ : ℕ)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ ≤ beta/4) :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ L ∧ jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ∀ (E : ℝ), 1 ≤ E → E ≤ Real.exp ((1-beta)*L) →
      ∀ (Psi : ℝ → ℝ), Function.support Psi ⊆ Set.Icc 1 2 →
        (∀ t, 0 ≤ Psi t) → (∀ t, Psi t ≤ 1) →
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
      ∀ (slot : Fin 20) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (Acoef Bcoef : ℝ), 0 ≤ Acoef → 0 ≤ Bcoef →
        (∀ m ∈ K, ‖α m‖ ≤ Acoef) →
        (∀ n ∈ J, ‖β n‖ ≤ Bcoef) →
      ∀ (signed : Bool) (rho : ℝ),
      ‖parityOriginalShiftTwoSignedBilinearMellinOutsideEBox434Four
        (sourceOriginalLiteralDepth 20 L) L E band slot Psi K J α β signed rho
        ⌊2*Real.exp L⌋₊ L‖ ≤
        2*Acoef*Bcoef*Real.exp L*L^(-A) := by
  let D := parityOriginalOutsideEBoxRetainedAccuracy434 A
  let R := parityOriginalOutsideEBoxDiscardAccuracy434 A
  filter_upwards [parity_eventually_original_signed_hminus2_mellin_outside_e_box_pre_cauchy434_four
      beta D hbeta jQ hBand,
    parity_eventually_original_W1_shifted_tau_total_mass_polylog434_four,
    parity_eventually_original_beta_Pcap_discard_W1_shifted_tau_all_log434_four
      beta R hbeta,
    parity_eventually_original_B590_actual_full_fourier_variation_polylog434]
    with L hPre hTotal hDiscard hVariation
  refine ⟨hPre.1,hPre.2.1,?_⟩
  intro E hE hEcap Psi hSupport hPsi0 hPsi1 band hb slot
    K J α β Acoef Bcoef hA hB hα hβ signed rho
  let Y := ⌊2*Real.exp L⌋₊
  let M : ℝ := ∑ u ∈ Finset.Ioc 0 Y,
    sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
    ((4*u+1).divisors.card:ℝ)
  let V : ℝ := ∑ δ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
    band slot).length → Bool, parityOriginalB590FourierBranchVariation434 δ
  let B : ℝ := ∑ u ∈ Finset.Ioc 0 Y,
    (if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
     else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u) *
     ((4*u+1).divisors.card:ℝ)
  have hLp : 0 < L := by linarith [hPre.1]
  have hMass : M ≤ Real.exp L*L^parityOriginalW1PolylogExponent434*L^16 := hTotal
  have hV : V ≤ L^parityOriginalB590FixedFourierPolynomialExponent434 :=
    hVariation band slot
  have hDiscardBound : B ≤ Real.exp L*L^(-R) := hDiscard.2
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro u hu
    exact mul_nonneg (source_original_W1_nonneg _ _) (Nat.cast_nonneg _)
  have hVnonneg : 0 ≤ V := by
    apply Finset.sum_nonneg
    intro δ hδ
    unfold parityOriginalB590FourierBranchVariation434
    exact Finset.prod_nonneg (by intro i hi; exact integral_nonneg (fun ξ => norm_nonneg _))
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    apply Finset.sum_nonneg
    intro u hu
    by_cases hc : parityOriginalPhysicalPcapBeta434 beta L u
    · simp [hc]
    · simp only [if_neg hc]
      exact mul_nonneg (source_original_W1_nonneg _ _) (Nat.cast_nonneg _)
  have hD0 : 0 ≤ L^(-D) := Real.rpow_nonneg hLp.le _
  have hR0 : 0 ≤ L^(-R) := Real.rpow_nonneg hLp.le _
  have hCF0 : 0 ≤ L^parityOriginalB590FixedFourierPolynomialExponent434 :=
    Real.rpow_nonneg hLp.le _
  have hFirst : L^(-D)*M ≤ Real.exp L*L^(-A) := by
    calc
      _ ≤ L^(-D)*(Real.exp L*L^parityOriginalW1PolylogExponent434*L^16) :=
        mul_le_mul_of_nonneg_left hMass hD0
      _ = Real.exp L*(L^parityOriginalW1PolylogExponent434*L^16*L^(-D)) := by ring
      _ = Real.exp L*L^(-A) := by
        have h := parity_original_B590_arithmetic_fourier_power_cancel434 L A hLp
        change L^parityOriginalW1PolylogExponent434*L^16*L^(-D) = L^(-A) at h
        rw [h]
  have hSecond : V*B ≤ Real.exp L*L^(-A) := by
    calc
      _ ≤ V*(Real.exp L*L^(-R)) := mul_le_mul_of_nonneg_left hDiscardBound hVnonneg
      _ ≤ L^parityOriginalB590FixedFourierPolynomialExponent434 *
          (Real.exp L*L^(-R)) :=
        mul_le_mul_of_nonneg_right hV
          (mul_nonneg (Real.exp_nonneg _) hR0)
      _ = Real.exp L*(L^parityOriginalB590FixedFourierPolynomialExponent434*
          L^(-R)) := by ring
      _ = Real.exp L*L^(-A) := by
        rw [parity_original_outside_e_discarded_power_cancel434 L A hLp]
  have hPreBound := hPre.2.2 E hE hEcap Psi hSupport hPsi0 hPsi1
    band hb slot K J α β Acoef Bcoef hA hB hα hβ signed rho
  have hAB : 0 ≤ Acoef*Bcoef := mul_nonneg hA hB
  calc
    _ ≤ (Acoef*Bcoef)*(L^(-D)*M+V*B) := hPreBound
    _ ≤ (Acoef*Bcoef)*((Real.exp L*L^(-A))+(Real.exp L*L^(-A))) :=
      mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) hAB
    _ = 2*Acoef*Bcoef*Real.exp L*L^(-A) := by ring
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 17000000
/-- The actual independent ε=1/E original signed unsmoothed SOURCE
with nonzero Mellin rho, full 20! factorial Q/P W1, real Ψ and
true h=-2 alpha_m beta_n mn=4*u+1. This includes u=0 literally. -/
def parityOriginalShiftTwoSignedBilinearMellinSource434Four
    (d : ℕ) (L : ℝ) (Psi : ℝ → ℝ)
    (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (Y+1),
    (sourceOriginalPureMellinPhase434 rho u *
      (((parityOriginalSignedSourceA434 d L signed u *
        Psi ((u:ℝ)/Real.exp L):ℝ):ℂ))) *
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α z.1*β z.2)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 17000000
/-- True original signed physical B590 buffered source with
nonzero Mellin rho and original h=-2 alpha beta arithmetic. -/
def parityOriginalShiftTwoSignedBilinearMellinB590Allocated434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (Y+1),
    (sourceOriginalPureMellinPhase434 rho u *
      (((parityOriginalSignedBufferedAAtU434 d L E band slot signed u *
        Psi ((u:ℝ)/Real.exp L)):ℝ):ℂ)) *
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α z.1*β z.2)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 17000000
/-- Exact original ε=1/E signed SOURCE minus its actual B590
f0/f1 total-allocation descendant equals the true signed factorial
Q buffer defect, at arbitrary rho on u=mn-2. The equality does NOT
assume that the signed ε=E source is nonnegative, nor that the
f0/f1 allocation forms a pointwise partition outside compact support.
-/
theorem parity_original_signed_mellin_source_minus_B590_exact434_four
    (d : ℕ) (L E : ℝ)
    (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) :
    parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi K J α β signed rho Y -
    parityOriginalShiftTwoSignedBilinearMellinB590Allocated434Four
      d L E band slot Psi K J α β signed rho Y =
    parityOriginalSignedShiftTwoBilinearMellinBufferError434Four
      d L E band slot Psi K J α β signed rho Y := by
  unfold parityOriginalShiftTwoSignedBilinearMellinSource434Four
    parityOriginalShiftTwoSignedBilinearMellinB590Allocated434Four
    parityOriginalSignedShiftTwoBilinearMellinBufferError434Four
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  have hA : parityOriginalSignedSourceA434 d L signed u -
      parityOriginalSignedBufferedAAtU434 d L E band slot signed u =
      parityOriginalSignedFullQBufferDefectAtU434 d L E band slot signed u := by
    unfold parityOriginalSignedSourceA434
      parityOriginalSignedBufferedAAtU434
      parityOriginalSignedFullQBufferDefectAtU434
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f hf
    ring
  calc
    _ = (sourceOriginalPureMellinPhase434 rho u *
      (((parityOriginalSignedSourceA434 d L signed u -
         parityOriginalSignedBufferedAAtU434 d L E band slot signed u) *
         Psi ((u:ℝ)/Real.exp L):ℝ):ℂ)) *
       (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
         α z.1*β z.2) := by push_cast; ring
    _ = _ := by rw [hA]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 17000000
/-- Independently for ε=1 and ε=E, TRUE original unsmoothed h=-2
SOURCE with arbitrary Mellin rho and original full Q/P factorial
arithmetic differs from its legitimate B590 buffered real-source
descendant by at most `Acoef Bcoef expL L^-A` for every requested
A, under the original beta/4 retained Pcap, true reserved-Q cap,
Psi support and complete shifted-divisor Rankin; this is not merely
a bound on their odd half-difference. -/
theorem parity_eventually_original_signed_mellin_source_to_B590_allocated_all_log434_four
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
       parityOriginalShiftTwoSignedBilinearMellinB590Allocated434Four
        (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi K J α β signed rho ⌊2*Real.exp L⌋₊‖ ≤
        Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_hminus2_signed_mellin_buffer_all_log434_four
    betaP A hbetaP jQ hBand] with L h
  refine ⟨h.1,h.2.1,?_⟩
  intro band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  rw [parity_original_signed_mellin_source_minus_B590_exact434_four]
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
/-- The TRUE signed original h=-2 B590 arithmetic Fourier source
for the selected-e Parity (4.5) window, including Ψ(u/x), real Mellin
rho, independent signed original Q/P W1/E, and actual mn=4*u+1
complex alpha_m beta_n. -/
def parityOriginalShiftTwoSignedBilinearMellinInsideEBox434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) : ℂ :=
  ∑ u ∈ Finset.Ioc 0 Y,
    (sourceOriginalPureMellinPhase434 rho u *
      parityOriginalSignedB590InsideEAtU434 d L E u signed band slot T *
      (Psi ((u:ℝ)/Real.exp L):ℂ)) *
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α z.1*β z.2)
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
/-- Both real signed B590 Fourier sources split EXACTLY into
selected-e and outside-e, independent of the odd projector.
This identity still includes the original signed multiplicity parity
and an arbitrary Mellin rho before Cauchy. -/
theorem parity_original_signed_hminus2_mellin_box_eq_inside_plus_outside434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) :
    parityOriginalShiftTwoSignedBilinearMellinFourierBox434Four
      d L E band slot Psi K J α β signed rho Y T =
    parityOriginalShiftTwoSignedBilinearMellinInsideEBox434Four
      d L E band slot Psi K J α β signed rho Y T +
    parityOriginalShiftTwoSignedBilinearMellinOutsideEBox434Four
      d L E band slot Psi K J α β signed rho Y T := by
  unfold parityOriginalShiftTwoSignedBilinearMellinFourierBox434Four
    parityOriginalShiftTwoSignedBilinearMellinInsideEBox434Four
    parityOriginalShiftTwoSignedBilinearMellinOutsideEBox434Four
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [parity_original_signed_B590_box_eq_inside_plus_outside434]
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
set_option maxHeartbeats 18000000
/-- The actually proved signed physical H_0(vStar) Fourier source
has exactly the original selected e-window plus the separately
bounded outside-e Fourier contribution, with all true factorials,
source Ψ(u/x), arbitrary rho and h=-2 alpha beta.
Only reserved sigma=0 is asserted, as sourced by real B590. -/
theorem parity_original_signed_H_box_eq_inside_e_plus_outside434_four
    (d : ℕ) (L E : ℝ) (hL : 0 < L)
    (hd : d = sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) :
    parityOriginalShiftTwoSignedBilinearMellinHBox434Four
      d L E band slot Psi K J α β signed rho Y T =
    parityOriginalShiftTwoSignedBilinearMellinInsideEBox434Four
      d L E band slot Psi K J α β signed rho Y T +
    parityOriginalShiftTwoSignedBilinearMellinOutsideEBox434Four
      d L E band slot Psi K J α β signed rho Y T := by
  rw [←parity_original_hminus2_signed_bilinear_mellin_fourier_box_eq_source_H434_four
    d L E hL hd band slot Psi K J α β signed rho Y T]
  exact parity_original_signed_hminus2_mellin_box_eq_inside_plus_outside434_four
    d L E band slot Psi K J α β signed rho Y T
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 18000000
/-- Individual signed Parity ε=1/E full original B590 f0/f1
allocation model summed over actual positive source u and the
original shifted mn=4*u+1 alpha beta pairs, with arbitrary Mellin
rho and literal Psi. The B590 mass is the exact signed full
Q 20! factorial allocation mass, not the old odd projector. -/
def parityOriginalShiftTwoSignedBilinearFullMellinAllocated434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) : ℂ :=
  ∑ u ∈ Finset.Ioc 0 Y,
    (sourceOriginalPureMellinPhase434 rho u *
      ((parityOriginalSignedBufferedAAtU434 d L E band slot signed u:ℝ):ℂ) *
      (Psi ((u:ℝ)/Real.exp L):ℂ)) *
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α z.1*β z.2)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 18000000
/-- For BOTH true independently signed Parity ε=1/E original h=-2
source full-vs-box physical B590 Fourier forms, the complex error
before Cauchy is ≤Acoef Bcoef ΣW1(P,u)τ(4*u+1) × real f0/f1 Fourier
tail allδ,i, uniformly in signed choice and nonzero Mellin rho.
This uses signed Q factorial total variation, not odd positivity.
-/
theorem parity_original_hminus2_signed_mellin_full_minus_box_le_arithmetic_tail434_four
    (d : ℕ) (L E : ℝ) (hL : 0 < L)
    (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (hPsiPos : ∀ x, 0 ≤ Psi x)
    (hPsiLe : ∀ x, Psi x ≤ 1)
    (K J : Finset ℕ) (α β : ℕ → ℂ)
    (Acoef Bcoef : ℝ) (hA : 0 ≤ Acoef) (hB : 0 ≤ Bcoef)
    (hα : ∀ m ∈ K, ‖α m‖ ≤ Acoef)
    (hβ : ∀ n ∈ J, ‖β n‖ ≤ Bcoef)
    (signed : Bool) (rho : ℝ) (Y : ℕ) (T : ℝ) :
    ‖parityOriginalShiftTwoSignedBilinearFullMellinAllocated434Four d L E band slot
        Psi K J α β signed rho Y -
      parityOriginalShiftTwoSignedBilinearMellinFourierBox434Four d L E band slot
        Psi K J α β signed rho Y T‖ ≤
    (Acoef*Bcoef) *
      (∑ u ∈ Finset.Ioc 0 Y,
        sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
        ((4*u+1).divisors.card:ℝ)) *
      (∑ δ : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
        ∑ i : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length,
          parityOriginalB590OneCoordinateFourierTail434 δ i T) := by
  let N := (sourceOrderedLabels 20 (sourceActualSortedScales 20 d L) band slot).length
  let tail : ℝ := ∑ δ : Fin N → Bool, ∑ i : Fin N,
    parityOriginalB590OneCoordinateFourierTail434 δ i T
  let w := fun u => sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u
  let D : ℕ → ℂ := fun u =>
    ((parityOriginalSignedBufferedAAtU434 d L E band slot signed u:ℝ):ℂ) -
      parityOriginalSignedPhysicalABoxAtU434 d L E u signed band slot T
  let B : ℕ → ℂ := fun u =>
    ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u, α z.1*β z.2
  let P : ℕ → ℂ := fun u => sourceOriginalPureMellinPhase434 rho u
  let S : ℕ → ℂ := fun u => (Psi ((u:ℝ)/Real.exp L):ℂ)
  have ht : 0 ≤ tail := by
    apply Finset.sum_nonneg
    intro δ hd
    apply Finset.sum_nonneg
    intro i hi
    unfold parityOriginalB590OneCoordinateFourierTail434
    exact mul_nonneg
      (setIntegral_nonneg measurableSet_Icc.compl (fun ξ _ => norm_nonneg _))
      (Finset.prod_nonneg (by intro j hj; exact integral_nonneg (fun ξ => norm_nonneg _)))
  have hw (u : ℕ) : 0 ≤ w u := source_original_W1_nonneg _ _
  have hD (u : ℕ) : ‖D u‖ ≤ w u*tail :=
    parity_original_signed_B590_allocated_minus_box_le_W1_tail434
      d L E hL u band slot signed T
  have hB (u : ℕ) : ‖B u‖ ≤ ((4*u+1).divisors.card:ℝ)*Acoef*Bcoef :=
    parity_original_shift_two_bilinear_fibre_norm_le_tau434_four K J u
      α β Acoef Bcoef hA hB hα hβ
  have hTerm (u : ℕ) :
      ‖(P u*D u*S u)*B u‖ ≤
      (Acoef*Bcoef)*(w u*((4*u+1).divisors.card:ℝ))*tail := by
    rw [norm_mul,norm_mul,norm_mul]
    have hphase : ‖P u‖ = 1 := source_original_pure_mellin_phase_norm_one434 _ _
    have hΨpos : 0 ≤ Psi ((u:ℝ)/Real.exp L) := hPsiPos _
    have hΨle : Psi ((u:ℝ)/Real.exp L) ≤ 1 := hPsiLe _
    have hΨ : ‖S u‖ = Psi ((u:ℝ)/Real.exp L) := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hΨpos]
    rw [hphase,one_mul,hΨ]
    have hWt : 0 ≤ w u*tail := mul_nonneg (hw u) ht
    have hB0 : 0 ≤ ((4*u+1).divisors.card:ℝ)*Acoef*Bcoef := by positivity
    calc
      _ ≤ ((w u*tail)*Psi ((u:ℝ)/Real.exp L))*
          (((4*u+1).divisors.card:ℝ)*Acoef*Bcoef) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (hD u) hΨpos)
          (hB u) (norm_nonneg _) (mul_nonneg hWt hΨpos)
      _ ≤ (w u*tail)*(((4*u+1).divisors.card:ℝ)*Acoef*Bcoef) :=
        mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hWt hΨle) hB0
      _ = _ := by ring
  unfold parityOriginalShiftTwoSignedBilinearFullMellinAllocated434Four
    parityOriginalShiftTwoSignedBilinearMellinFourierBox434Four
  rw [←Finset.sum_sub_distrib]
  have hDiff :
      (∑ u ∈ Finset.Ioc 0 Y,
        ((P u*((parityOriginalSignedBufferedAAtU434 d L E band slot signed u:ℝ):ℂ)*S u)*B u -
          (P u*parityOriginalSignedPhysicalABoxAtU434 d L E u signed band slot T*S u)*B u)) =
      ∑ u ∈ Finset.Ioc 0 Y, (P u*D u*S u)*B u := by
    apply Finset.sum_congr rfl
    intro u hu
    dsimp [D]
    ring
  rw [hDiff]
  calc
    _ ≤ ∑ u ∈ Finset.Ioc 0 Y, ‖(P u*D u*S u)*B u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ Finset.Ioc 0 Y,
        (Acoef*Bcoef)*(w u*((4*u+1).divisors.card:ℝ))*tail := by
      apply Finset.sum_le_sum
      intro u hu
      exact hTerm u
    _ = (Acoef*Bcoef) *
        (∑ u ∈ Finset.Ioc 0 Y, w u*((4*u+1).divisors.card:ℝ))*tail := by
      rw [←Finset.sum_mul,←Finset.mul_sum]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 15500000
/-- Individually signed ε=1/E ORIGINAL full B590 source-minus-real
N-dimensional Fourier BOX h=-2 alpha-beta discrepancy has arbitrary
inverse-log accuracy `Acoef Bcoef exp(L)L^-A`, UNIFORMLY for any
Mellin rho and either signed choice, using native W1(P,u)τ(4*u+1)
weighted fourth-divisor moment and signed Q factorial total
variation. Neither signed branch requires positivity. -/
theorem parity_eventually_original_hminus2_signed_mellin_full_minus_box_all_log434_four
    (A : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      0 < L ∧
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)) (slot : Fin 20)
        (E rho : ℝ) (signed : Bool) (Psi : ℝ → ℝ),
        (∀ t, 0 ≤ Psi t) → (∀ t, Psi t ≤ 1) →
      ∀ (K J : Finset ℕ) (α β : ℕ → ℂ)
        (Acoef Bcoef : ℝ), 0 ≤ Acoef → 0 ≤ Bcoef →
        (∀ m ∈ K, ‖α m‖ ≤ Acoef) →
        (∀ n ∈ J, ‖β n‖ ≤ Bcoef) →
      ‖parityOriginalShiftTwoSignedBilinearFullMellinAllocated434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi K J α β signed rho ⌊2*Real.exp L⌋₊ -
        parityOriginalShiftTwoSignedBilinearMellinFourierBox434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi K J α β signed rho ⌊2*Real.exp L⌋₊ L‖ ≤
        Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_B590_arithmetic_fourier_tail_all_log434_four A,
    eventually_gt_atTop (0:ℝ)] with L hBudget hLp
  refine ⟨hLp,?_⟩
  intro band slot E rho signed Psi hPsiPos hPsiLe K J α β
    Acoef Bcoef hA hB hα hβ
  let d := sourceOriginalLiteralDepth 20 L
  let Y := ⌊2*Real.exp L⌋₊
  let M : ℝ := ∑ u ∈ Finset.Ioc 0 Y,
    sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
      ((4*u+1).divisors.card:ℝ)
  let T : ℝ := ∑ δ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → Bool,
    ∑ i : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length,
      parityOriginalB590OneCoordinateFourierTail434 δ i L
  have hNorm := parity_original_hminus2_signed_mellin_full_minus_box_le_arithmetic_tail434_four
    d L E hLp band slot Psi hPsiPos hPsiLe
    K J α β Acoef Bcoef hA hB hα hβ signed rho Y L
  have hTail := hBudget band slot
  have hAB : 0 ≤ Acoef*Bcoef := mul_nonneg hA hB
  calc
    _ ≤ (Acoef*Bcoef)*M*T := hNorm
    _ = (Acoef*Bcoef)*(M*T) := by ring
    _ ≤ (Acoef*Bcoef)*(Real.exp L*L^(-A)) :=
      mul_le_mul_of_nonneg_left hTail hAB
    _ = Acoef*Bcoef*Real.exp L*L^(-A) := by ring
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 16000000
/-- The actual signed source B590 buffered h=-2 sum over [0,Y]
reduces to the positive original source (0,Y] without discarding
any genuine contribution: Psi(0)=0 kills exactly the u=0 term,
including for the independent negative ε=E branch and all rho. -/
theorem parity_original_signed_B590_allocated_range_eq_positive434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ) (hPsi0 : Psi 0=0)
    (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) :
    parityOriginalShiftTwoSignedBilinearMellinB590Allocated434Four
      d L E band slot Psi K J α β signed rho Y =
    parityOriginalShiftTwoSignedBilinearFullMellinAllocated434Four
      d L E band slot Psi K J α β signed rho Y := by
  unfold parityOriginalShiftTwoSignedBilinearMellinB590Allocated434Four
    parityOriginalShiftTwoSignedBilinearFullMellinAllocated434Four
  rw [parity_original_sum_range_eq_Ioc_of_zero434]
  · apply Finset.sum_congr rfl
    intro u hu
    push_cast
    ring
  · simp [hPsi0]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 16000000
/-- Each independent ORIGINAL signed Parity ε=1 or ε=E full 20!
Q-factorial source with arbitrary Mellin rho has a genuine
SOURCE-to-physical-H Fourier-box approximation, individually:

‖S_ε,rho - B_H,ε,rho‖ ≤ 2 Acoef Bcoef exp(L) L^-A.

The TRUE signed Rankin SOURCE→full real B590 buffer error costs
AB exp(L)L^-A, and the separately signed real B590→Fourier BOX
Schwartz cutoff error costs the same. Exact signed SOURCE Fourier
Fubini gives physical e^(i rho)×v^(i rho) W1(P,v)ε(v)H_0(vStar).
This is not inferred from the smallness of their odd HALF
DIFFERENCE; BOTH errors are independently proved at source level.
No Parity(4.17) signed correlation bound is asserted. -/
theorem parity_eventually_original_signed_hminus2_source_mellin_to_H_box_all_log434_four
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
        parityOriginalShiftTwoSignedBilinearMellinHBox434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi K J α β signed rho ⌊2*Real.exp L⌋₊ L‖ ≤
        2*Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_signed_mellin_source_to_B590_allocated_all_log434_four
      betaP A hbetaP jQ hBand,
    parity_eventually_original_hminus2_signed_mellin_full_minus_box_all_log434_four A]
    with L hSource hBox
  refine ⟨hSource.1,hSource.2.1,?_⟩
  intro band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  let d := sourceOriginalLiteralDepth 20 L
  let Y := ⌊2*Real.exp L⌋₊
  let S : ℂ := parityOriginalShiftTwoSignedBilinearMellinSource434Four
    d L Psi K J α β signed rho Y
  let P : ℂ := parityOriginalShiftTwoSignedBilinearFullMellinAllocated434Four
    d L E band slot Psi K J α β signed rho Y
  let B : ℂ := parityOriginalShiftTwoSignedBilinearMellinHBox434Four
    d L E band slot Psi K J α β signed rho Y L
  have hPsi0 : Psi 0=0 := parity_original_Psi_support_zero434 Psi hSupport
  have hRange : parityOriginalShiftTwoSignedBilinearMellinB590Allocated434Four
      d L E band slot Psi K J α β signed rho Y = P :=
    parity_original_signed_B590_allocated_range_eq_positive434_four
      d L E band slot Psi hPsi0 K J α β signed rho Y
  have hHbox : parityOriginalShiftTwoSignedBilinearMellinFourierBox434Four
      d L E band slot Psi K J α β signed rho Y L = B :=
    parity_original_hminus2_signed_bilinear_mellin_fourier_box_eq_source_H434_four
      d L E (by nlinarith [hSource.1]) rfl band slot
      Psi K J α β signed rho Y L
  have hFirst : ‖S-P‖ ≤ Acoef*Bcoef*Real.exp L*L^(-A) := by
    rw [←hRange]
    exact hSource.2.2 band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
      slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  have hSecond : ‖P-B‖ ≤ Acoef*Bcoef*Real.exp L*L^(-A) := by
    rw [←hHbox]
    exact hBox.2 band slot E rho signed Psi hPsiPos hPsiLe
      K J α β Acoef Bcoef hAcoef hBcoef hα hβ
  change ‖S-B‖ ≤ 2*Acoef*Bcoef*Real.exp L*L^(-A)
  calc
    _ = ‖(S-P)+(P-B)‖ := by ring
    _ ≤ ‖S-P‖+‖P-B‖ := norm_add_le _ _
    _ ≤ (Acoef*Bcoef*Real.exp L*L^(-A)) +
      (Acoef*Bcoef*Real.exp L*L^(-A)) := add_le_add hFirst hSecond
    _ = _ := by ring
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
/-- Exact ORIGINAL two independently signed Parity epsilon=1/E
source-original factorial 20! h=-2 bilinear to historical Parity (4.5)
selected e-window Fourier source, at arbitrary genuine Mellin rho:
‖S_epsilon(rho) - B_inside_e_epsilon(rho)‖ <=
  4 Acoef Bcoef exp(L) L^-A.
The first 2AB comes from TRUE signed SOURCE to physical H_0 Fourier
box (actual buffer beta/4 Rankin + full Fourier Schwartz tails);
the second 2AB is true independent signed outside-e Fourier leakage
(retained beta/4 and discarded Ppart Rankin).
This is a real SOURCE pre-Cauchy error, not half-difference projector,
nor an imported universal E theorem 4.1, and does not yet supply
the full Parity (4.7) post-integrated nonzero sigma coefficient identity. -/
theorem parity_eventually_original_signed_hminus2_source_to_inside_e_box_all_log434_four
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
        parityOriginalShiftTwoSignedBilinearMellinInsideEBox434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi K J α β signed rho ⌊2*Real.exp L⌋₊ L‖ ≤
        4*Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_signed_hminus2_source_mellin_to_H_box_all_log434_four
      betaP A hbetaP jQ hBand,
    parity_eventually_original_signed_hminus2_mellin_outside_e_fourier_box_all_log434_four
      betaP A hbetaP jQ hBand] with L hSource hOutside
  refine ⟨hSource.1,hSource.2.1,?_⟩
  intro band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  let d := sourceOriginalLiteralDepth 20 L
  let Y := ⌊2*Real.exp L⌋₊
  let S : ℂ := parityOriginalShiftTwoSignedBilinearMellinSource434Four
    d L Psi K J α β signed rho Y
  let H : ℂ := parityOriginalShiftTwoSignedBilinearMellinHBox434Four
    d L E band slot Psi K J α β signed rho Y L
  let I : ℂ := parityOriginalShiftTwoSignedBilinearMellinInsideEBox434Four
    d L E band slot Psi K J α β signed rho Y L
  let O : ℂ := parityOriginalShiftTwoSignedBilinearMellinOutsideEBox434Four
    d L E band slot Psi K J α β signed rho Y L
  have hSourceBound : ‖S-H‖ ≤
      2*Acoef*Bcoef*Real.exp L*L^(-A) :=
    hSource.2.2 band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
      slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  have hOut : ‖O‖ ≤ 2*Acoef*Bcoef*Real.exp L*L^(-A) :=
    hOutside.2.2 E hElo hEhi Psi hSupport hPsiPos hPsiLe
      band hb slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed rho
  have hSplit : H = I+O :=
    parity_original_signed_H_box_eq_inside_e_plus_outside434_four
      d L E (by nlinarith [hSource.1]) rfl band slot
      Psi K J α β signed rho Y L
  have hDiff : H-I = O := by rw [hSplit]; ring
  change ‖S-I‖ ≤ 4*Acoef*Bcoef*Real.exp L*L^(-A)
  calc
    _ = ‖(S-H)+(H-I)‖ := by ring
    _ ≤ ‖S-H‖+‖H-I‖ := norm_add_le _ _
    _ = ‖S-H‖+‖O‖ := by rw [hDiff]
    _ ≤ 2*Acoef*Bcoef*Real.exp L*L^(-A) +
       2*Acoef*Bcoef*Real.exp L*L^(-A) :=
      add_le_add hSourceBound hOut
    _ = _ := by ring
end Green64Analytic.Parity
end
end
