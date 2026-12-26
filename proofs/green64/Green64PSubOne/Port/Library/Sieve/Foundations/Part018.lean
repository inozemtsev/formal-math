module

public import Green64.Library.Sieve.Foundations.Part018
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part017

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part018` to the shift 4u+1.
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
set_option maxHeartbeats 19000000
/-- Original signed e-window Parity (4.7) *post-Ψ-Mellin* h=-2 physical
B' at ONE true original f0/f1 Fourier frequency ξ. Selected e is
outermost; Ψ has been removed from the inner e,n,m,v convolution and
replaced by its actual smooth logarithmic Fourier transform at rho=2πs.
No unproved sigma in H0 and no character square estimate. -/
def parityOriginalSignedWindowPsiMellinBilinearAtXi434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) : ℂ :=
  ∫ s : ℝ, parityOriginalSignedWindowPsiMellinKernel434
    L Psi hSmooth hSupport s *
      (∑ e ∈ parityOriginalSignedWindowHEFirstSupport434 d L E band slot,
        ∑ u ∈ Finset.Ioc 0 Y,
          parityOriginalSignedWindowHAtE434 d L E u signed
            band slot K α 1 (1 : DirichletCharacter ℂ 1) 0 0
            (2*Real.pi*s) ξ e *
          (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
            α z.1*β z.2))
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
set_option maxHeartbeats 19000000
/-- TRUE signed original Parity Ψ(u/x) Mellin Fubini for the COMPLETE
h=-2 α_mβ_n bilinear SOURCE with historical selected-e and physical
H0(vStar), at every original fixed ξ. Full source 20! Q/P labels,
W1 ε sign, actual u=mn-2, and exact 2π convention survive.

The sole analytic requirements are actual smooth compact-supported Ψ;
finite h=-2 factors are not smoothed or replaced, and Schwartz
integrability is explicitly proved uniformly in each finite term. -/
theorem parity_original_signed_window_psi_mellin_hminus2_e_first_exact434_four
    (d : ℕ) (L E : ℝ) (hL : 0 < L)
    (hd : d = sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) :
    (∑ u ∈ Finset.Ioc 0 Y,
      (parityOriginalSignedWindowSourceMellinHAtU434 d L E u signed
        band slot K α 1 (1 : DirichletCharacter ℂ 1) 0 0 0 ξ *
        (Psi ((u:ℝ)/Real.exp L):ℂ)) *
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α z.1*β z.2)) =
    parityOriginalSignedWindowPsiMellinBilinearAtXi434Four
      d L E band slot ξ Psi hSmooth hSupport K J α β signed Y := by
  let U := Finset.Ioc 0 Y
  let fhat : ℝ → ℂ := fun s =>
    parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s
  let H : ℕ → ℝ → ℂ := fun u rho =>
    parityOriginalSignedWindowSourceMellinHAtU434
      d L E u signed band slot K α 1 (1 : DirichletCharacter ℂ 1) 0 0 rho ξ
  let M := parityOriginalSignedWindowHEFirstSupport434 d L E band slot
  let F : ℕ → ℕ → ℝ → ℂ := fun e u rho =>
    parityOriginalSignedWindowHAtE434 d L E u signed band slot
      K α 1 (1 : DirichletCharacter ℂ 1) 0 0 rho ξ e
  let B : ℕ → ℂ := fun u =>
    ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u, α z.1*β z.2
  have hPos (u : ℕ) (hu : u ∈ U) : 0 < u := (Finset.mem_Ioc.mp hu).1
  have hInt (u : ℕ) (hu : u ∈ U) : Integrable
      (fun s : ℝ => (fhat s * H u (2*Real.pi*s))*B u) :=
    (parity_original_signed_window_Psi_Mellin_H_integrable434
      d L E hL hd u (hPos u hu) signed band slot K α 1
      (1 : DirichletCharacter ℂ 1) 0 0 ξ Psi hSmooth hSupport).mul_const _
  have hEq (u : ℕ) (hu : u ∈ U) :
      ((H u 0 * (Psi ((u:ℝ)/Real.exp L):ℂ))*B u) =
      (∫ s : ℝ, fhat s * H u (2*Real.pi*s)) * B u := by
    have h := parity_original_signed_window_Psi_Mellin_H_exact434
      d L E hL hd u (hPos u hu) signed band slot K α 1
      (1 : DirichletCharacter ℂ 1) 0 0 ξ Psi hSmooth hSupport
    change ((Psi ((u:ℝ)/Real.exp L):ℂ)*H u 0) =
      ∫ s : ℝ, fhat s * H u (2*Real.pi*s) at h
    rw [mul_comm (H u 0),h]
  have hPoint (s : ℝ) :
      (∑ u ∈ U, (fhat s * H u (2*Real.pi*s))*B u) =
        fhat s * (∑ e ∈ M, ∑ u ∈ U, F e u (2*Real.pi*s)*B u) := by
    calc
      _ = fhat s * (∑ u ∈ U, H u (2*Real.pi*s)*B u) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        ring
      _ = fhat s * (∑ u ∈ U,
            (∑ e ∈ M, F e u (2*Real.pi*s))*B u) := by
        congr 1
        apply Finset.sum_congr rfl
        intro u hu
        exact congrArg (fun c : ℂ => c * B u)
          (parity_original_signed_window_H_integrand_eq_e_first434
            d L E u signed band slot K α 1 (1 : DirichletCharacter ℂ 1)
            0 0 (2*Real.pi*s) ξ)
      _ = fhat s * (∑ u ∈ U, ∑ e ∈ M,
            F e u (2*Real.pi*s)*B u) := by
        congr 1
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_mul]
      _ = _ := by rw [Finset.sum_comm]
  unfold parityOriginalSignedWindowPsiMellinBilinearAtXi434Four
  change (∑ u ∈ U, (H u 0 * (Psi ((u:ℝ)/Real.exp L):ℂ))*B u) =
      ∫ s : ℝ, fhat s *
        (∑ e ∈ M, ∑ u ∈ U, F e u (2*Real.pi*s)*B u)
  calc
    _ = ∑ u ∈ U, (∫ s : ℝ, fhat s * H u (2*Real.pi*s))*B u := by
      exact Finset.sum_congr rfl hEq
    _ = ∑ u ∈ U, ∫ s : ℝ, (fhat s * H u (2*Real.pi*s))*B u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [integral_mul_const]
    _ = ∫ s : ℝ, ∑ u ∈ U, (fhat s * H u (2*Real.pi*s))*B u :=
      (integral_finsetSum U hInt).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with s
      exact hPoint s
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
set_option maxHeartbeats 18000000
/-- Actual original Parity (4.7) post-Ψ-Mellin signed physical B':
REAL outer B590 f0/f1 N-dimensional Lebesgue Fourier BOX, REAL
inner Schwartz Mellin s integral with EXACT 2π normalization;
inside lies selected e-FIRST, complete native labelled Q/P factorial,
ε=1/E parity and physical v-side W1(v)H_0(vStar) h=-2 alpha-beta.
The original Ψ has been fully removed from the B' inner sum. -/
def parityOriginalSignedWindowPsiPostIntegrated434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) : ℂ :=
  ∫ ξ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ,
    parityOriginalSignedWindowPsiMellinBilinearAtXi434Four
      d L E band slot ξ Psi hSmooth hSupport K J α β signed Y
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
set_option maxHeartbeats 18000000
/-- Full SOURCE actual original signed e-first Parity (4.7) Ψ Mellin
reduction through BOTH real Lebesgue integrations, at rho=0 on the
untransformed source: after the genuine logarithmic Mellin inversion,
Ψ(u/x) disappears from the e-first B' inner sum and becomes exactly
its Schwartz Fourier kernel at rho=2πs, with no extra normalization,
no change of full Q/P factorial or source physical H0. -/
theorem parity_original_signed_window_e_first_H_box_eq_post_Psi_Mellin434_four
    (d : ℕ) (L E : ℝ) (hL : 0 < L)
    (hd : d = sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) :
    parityOriginalShiftTwoSignedBilinearMellinWindowHEFirst434Four
      d L E band slot Psi K J α β signed 0 Y T =
    parityOriginalSignedWindowPsiPostIntegrated434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T := by
  have hEfirst := parity_original_signed_selected_e_H_box_eq_e_first434_four
    d L E band slot Psi K J α β signed 0 Y T
  rw [←hEfirst]
  unfold parityOriginalShiftTwoSignedBilinearMellinSelectedEHBox434Four
    parityOriginalSignedWindowPsiPostIntegrated434Four
  apply integral_congr_ae
  filter_upwards [] with ξ
  exact parity_original_signed_window_psi_mellin_hminus2_e_first_exact434_four
    d L E hL hd band slot ξ Psi hSmooth hSupport K J α β signed Y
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
set_option maxHeartbeats 18000000
/-- ORIGINAL full 20!-labelled Parity SOURCE alpha_m beta_n signed
ε=1 or ε=E h=-2 (mn=4*u+1) sum is O_A(x L^-A)-close to the EXACT
post-Ψ-Mellin Parity (4.7) e-FIRST B' physical integral, individually.

This includes: historical E L^-88 <= e <= E, every true B590 f0/f1
Fourier history, actual Q/P factorial and native B509 reserved H_0,
true W1(P,v)epsilon(v), full smooth Ψ(u/x), exact Fourier 2π,
two real Lebesgue integrals and all actual source alpha-beta bounds.
Neither the odd-projector difference nor a fixed P cap is used to
infer either signed branch. The original SOURCE reserved sigma is
still zero. This is not the all-character Parity (4.17) bound, full Type II,
proxy/sieve or Green64. -/
theorem parity_eventually_original_signed_hminus2_source_to_post_Psi_Mellin_Bprime_all_log434_four
    (betaP A : ℝ) (hbetaP : 0 < betaP)
    (jQ : ℕ)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ ≤ betaP/4) :
    ∀ᶠ L : ℝ in atTop,
      (3:ℝ)^16 ≤ L ∧ jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
      ∀ (E : ℝ), 1 ≤ E → E ≤ Real.exp ((1-betaP)*L) →
      ∀ (Psi : ℝ → ℝ) (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
        (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ))),
        (∀ t, 0 ≤ Psi t) → (∀ t, Psi t ≤ 1) →
      ∀ (slot : Fin 20) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (Acoef Bcoef : ℝ), 0 ≤ Acoef → 0 ≤ Bcoef →
        (∀ m ∈ K, ‖α m‖ ≤ Acoef) →
        (∀ n ∈ J, ‖β n‖ ≤ Bcoef) →
      ∀ (signed : Bool),
      ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
          (sourceOriginalLiteralDepth 20 L) L Psi K J α β signed 0
          ⌊2*Real.exp L⌋₊ -
        parityOriginalSignedWindowPsiPostIntegrated434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi hSmooth (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
          K J α β signed ⌊2*Real.exp L⌋₊ L‖ ≤
        4*Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_signed_hminus2_source_to_e_first_physical_H_box_all_log434_four
    betaP A hbetaP jQ hBand] with L h
  refine ⟨h.1,h.2.1,?_⟩
  intro band hb E hElo hEhi Psi hSupport hSmooth hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed
  have hSchwartzSupport := parity_original_Psi_window_to_Schwartz_support434
    Psi hSupport
  have hEq := parity_original_signed_window_e_first_H_box_eq_post_Psi_Mellin434_four
    (sourceOriginalLiteralDepth 20 L) L E (by nlinarith [h.1]) rfl
    band slot Psi hSmooth hSchwartzSupport K J α β signed
    ⌊2*Real.exp L⌋₊ L
  rw [←hEq]
  exact h.2.2 band hb E hElo hEhi Psi hSupport hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed 0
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
set_option maxHeartbeats 20000000
/-- Genuine historical B'(4.7) for both independently signed branches,
at fixed original multi-Fourier frequency ξ, AFTER the true Ψ(u/x)
logarithmic Fourier/Mellin inversion. Its internal a_v is the intrinsic
alpha-independent W1(v) epsilon(v) H_0(vStar), while a_e(e) is outside
the original e-fibre. Every original r20 Q/P source factorial survives. -/
def parityOriginalSignedIntrinsicPsiBprimeAtXi434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) : ℂ :=
  ∫ s : ℝ, parityOriginalSignedWindowPsiMellinKernel434
    L Psi hSmooth hSupport s *
      (∑ u ∈ Finset.Ioc 0 Y,
        parityOriginalSignedIntrinsicEFirstFullAtU434
          d L E u signed band slot (2*Real.pi*s) ξ *
        (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
          α z.1*β z.2))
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
set_option maxHeartbeats 20000000
/-- Fully postintegrated ORIGINAL Parity B' with a_e(e) physically
independent of v and a_v(v) independent of α_m and β_n. Both
Lebesgue integrals are real, the actual Mellin rho is 2πs, the
original reserved sigma remains the source-derived 0. -/
def parityOriginalSignedIntrinsicPsiPostIntegrated434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) : ℂ :=
  ∫ ξ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ,
    parityOriginalSignedIntrinsicPsiBprimeAtXi434Four
      d L E band slot ξ Psi hSmooth hSupport K J α β signed Y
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
set_option maxHeartbeats 20000000
/-- Exact compatibility of the independently proven historical Ψ
Mellin Fubini with the new intrinsic a_e × a_v source identity.
Importantly this preserves the original 2π Fourier convention and does
not push a nonzero phase onto the reserved prime without a source proof. -/
theorem parity_original_signed_intrinsic_Psi_Bprime_eq_source_postintegrated434_four
    (d : ℕ) (L E : ℝ) (hL : 0 < L)
    (hd : d = sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) :
    parityOriginalSignedWindowPsiPostIntegrated434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T =
    parityOriginalSignedIntrinsicPsiPostIntegrated434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T := by
  unfold parityOriginalSignedWindowPsiPostIntegrated434Four
    parityOriginalSignedIntrinsicPsiPostIntegrated434Four
  apply integral_congr_ae
  filter_upwards [] with ξ
  unfold parityOriginalSignedWindowPsiMellinBilinearAtXi434Four
    parityOriginalSignedIntrinsicPsiBprimeAtXi434Four
  apply integral_congr_ae
  filter_upwards [] with s
  congr 1
  let M := parityOriginalSignedWindowHEFirstSupport434 d L E band slot
  let U := Finset.Ioc 0 Y
  let F : ℕ → ℕ → ℂ := fun e u =>
    parityOriginalSignedWindowHAtE434 d L E u signed band slot K α 1
      (1 : DirichletCharacter ℂ 1) 0 0 (2*Real.pi*s) ξ e
  let B : ℕ → ℂ := fun u =>
    ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
      α z.1*β z.2
  have hOne (u : ℕ) (hu : u ∈ U) :
      (∑ e ∈ M, F e u) =
      parityOriginalSignedIntrinsicEFirstFullAtU434
        d L E u signed band slot (2*Real.pi*s) ξ := by
    have huPos : u ≠ 0 := (Finset.mem_Ioc.mp hu).1.ne'
    calc
      _ = parityOriginalSignedWindowSourceMellinHAtU434
            d L E u signed band slot K α 1 (1 : DirichletCharacter ℂ 1)
            0 0 (2*Real.pi*s) ξ :=
        (parity_original_signed_window_H_integrand_eq_e_first434
          d L E u signed band slot K α 1 (1 : DirichletCharacter ℂ 1)
          0 0 (2*Real.pi*s) ξ).symm
      _ = _ := parity_original_signed_window_mellin_H_eq_intrinsic_e_first434
        d L E hL hd u huPos signed band slot K α 1
        (1 : DirichletCharacter ℂ 1) 0 0 (2*Real.pi*s) ξ
  change (∑ e ∈ M, ∑ u ∈ U, F e u * B u) =
      ∑ u ∈ U,
        parityOriginalSignedIntrinsicEFirstFullAtU434
          d L E u signed band slot (2*Real.pi*s) ξ * B u
  calc
    _ = ∑ u ∈ U, ∑ e ∈ M, F e u * B u := Finset.sum_comm
    _ = ∑ u ∈ U, (∑ e ∈ M, F e u) * B u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hOne u hu]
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
set_option maxHeartbeats 18000000
/-- TRUE source-facing signed ε=1/E Parity(4.7) post-Ψ-Mellin
intrinsic B' all-log estimate: the actual original 20! labelled
h=-2 α_mβ_n sum, with the original full P/W1/E parity, true E-window,
beta/4 physical Rankin and complete B590 Fourier tail, differs by
O_A(exp(L)L^-A) from the full real 2π Mellin and B590 BOX integrals
of e-FIRST a_e(e) times the intrinsic physical a_v(v), independent of
α,β and χ. BOTH signs are quantified before squaring. This proves
no TypeII 4.2 without the separate signed Parity 4.17 correlations. -/
theorem parity_eventually_original_signed_source_to_intrinsic_Psi_Bprime_all_log434_four
    (betaP A : ℝ) (hbetaP : 0 < betaP)
    (jQ : ℕ)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ ≤ betaP/4) :
    ∀ᶠ L : ℝ in atTop,
      (3:ℝ)^16 ≤ L ∧ jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
      ∀ (E : ℝ), 1 ≤ E → E ≤ Real.exp ((1-betaP)*L) →
      ∀ (Psi : ℝ → ℝ) (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
        (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ))),
        (∀ t, 0 ≤ Psi t) → (∀ t, Psi t ≤ 1) →
      ∀ (slot : Fin 20) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (Acoef Bcoef : ℝ), 0 ≤ Acoef → 0 ≤ Bcoef →
        (∀ m ∈ K, ‖α m‖ ≤ Acoef) →
        (∀ n ∈ J, ‖β n‖ ≤ Bcoef) →
      ∀ (signed : Bool),
      ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
          (sourceOriginalLiteralDepth 20 L) L Psi K J α β signed 0
          ⌊2*Real.exp L⌋₊ -
        parityOriginalSignedIntrinsicPsiPostIntegrated434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi hSmooth (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
          K J α β signed ⌊2*Real.exp L⌋₊ L‖ ≤
        4*Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_signed_hminus2_source_to_post_Psi_Mellin_Bprime_all_log434_four
    betaP A hbetaP jQ hBand] with L h
  refine ⟨h.1,h.2.1,?_⟩
  intro band hb E hElo hEhi Psi hSupport hSmooth hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed
  have hBound := h.2.2 band hb E hElo hEhi Psi hSupport hSmooth
    hPsiPos hPsiLe slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed
  have hL : 0 < L := by nlinarith [h.1]
  rw [parity_original_signed_intrinsic_Psi_Bprime_eq_source_postintegrated434_four
    (sourceOriginalLiteralDepth 20 L) L E hL rfl
    band slot Psi hSmooth
    (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
    K J α β signed ⌊2*Real.exp L⌋₊ L] at hBound
  exact hBound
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
set_option maxHeartbeats 18000000
/-- Original source Parity B' at a fixed Fourier ξ, after the true one-
dimensional Ψ Mellin inversion. Source selected e and full physical
vStar support are genuinely independent for EACH actual δ assignment,
not merely for a fixed u. The entire h=-2 alpha-beta convolution and
rho=2πs are unchanged. -/
def parityOriginalSignedCartesianPsiBprimeAtXi434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) : ℂ :=
  ∫ s : ℝ, parityOriginalSignedWindowPsiMellinKernel434
    L Psi hSmooth hSupport s *
    (∑ δ : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
      ∑ e ∈ parityOriginalReservedCartesianESupport434 d L band slot δ,
        parityOriginalSelectedEGateMellinCoefficient434
          d L E band slot δ ξ (2*Real.pi*s) e *
        (∑ u ∈ Finset.Ioc 0 Y,
          (∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
            parityOriginalIntrinsicEVStarAtU434 d L E u signed
              band slot δ ξ (2*Real.pi*s) (e,vStar)) *
          (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
            α w.1*β w.2)))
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
set_option maxHeartbeats 18000000
/-- Full two real Lebesgue integrations of Parity's actual Ψ Mellin and
B590 Fourier BOX, with genuinely independent original source selected
Q e and skipped/reserved physical vStar supports. -/
def parityOriginalSignedCartesianPsiBprime434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) : ℂ :=
  ∫ ξ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ,
    parityOriginalSignedCartesianPsiBprimeAtXi434Four
      d L E band slot ξ Psi hSmooth hSupport K J α β signed Y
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
set_option maxHeartbeats 18000000
/-- Exact REAL post-Psi Mellin source Parity (4.7): the original e-outer
representation now has an independent source-support vStar, preserving
ALL factorials and physical Ppart(u) gate. This is not a conjectural
Cartesian extension: proved by the actual dependent Q Pi equivalence. -/
theorem parity_original_signed_intrinsic_Psi_post_eq_cartesian434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) :
    parityOriginalSignedIntrinsicPsiPostIntegrated434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T =
    parityOriginalSignedCartesianPsiBprime434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T := by
  unfold parityOriginalSignedIntrinsicPsiPostIntegrated434Four
    parityOriginalSignedCartesianPsiBprime434Four
  apply integral_congr_ae
  filter_upwards [] with ξ
  unfold parityOriginalSignedIntrinsicPsiBprimeAtXi434Four
    parityOriginalSignedCartesianPsiBprimeAtXi434Four
  apply integral_congr_ae
  filter_upwards [] with s
  congr 1
  let N := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length
  let ESource : (Fin N → Bool) → Finset ℕ := fun δ =>
    parityOriginalReservedCartesianESupport434 d L band slot δ
  let A : (Fin N → Bool) → ℕ → ℂ := fun δ e =>
    parityOriginalSelectedEGateMellinCoefficient434 d L E band slot
      δ ξ (2*Real.pi*s) e
  let V : (Fin N → Bool) → ℕ → ℕ → ℂ := fun δ e u =>
    ∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
      parityOriginalIntrinsicEVStarAtU434 d L E u signed band slot δ
        ξ (2*Real.pi*s) (e,vStar)
  let R : ℕ → ℂ := fun u =>
    ∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u, α w.1*β w.2
  have hSource (u : ℕ) :
      parityOriginalSignedIntrinsicEFirstFullAtU434
        d L E u signed band slot (2*Real.pi*s) ξ =
      ∑ δ : Fin N → Bool, ∑ e ∈ ESource δ, A δ e * V δ e u := by
    unfold parityOriginalSignedIntrinsicEFirstFullAtU434
    apply Finset.sum_congr rfl
    intro δ hδ
    exact parity_original_signed_intrinsic_delta_e_outer_independent_vStar_support434
      d L E u signed band slot δ ξ (2*Real.pi*s)
  change (∑ u ∈ Finset.Ioc 0 Y,
    parityOriginalSignedIntrinsicEFirstFullAtU434
      d L E u signed band slot (2*Real.pi*s) ξ * R u) =
    ∑ δ : Fin N → Bool, ∑ e ∈ ESource δ,
      A δ e * (∑ u ∈ Finset.Ioc 0 Y, V δ e u * R u)
  calc
    _ = ∑ u ∈ Finset.Ioc 0 Y,
          (∑ δ : Fin N → Bool, ∑ e ∈ ESource δ,
            A δ e * V δ e u) * R u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hSource u]
    _ = _ := parity_original_intrinsic_e_outer_finite_reindex434
      (Finset.Ioc 0 Y) ESource A V R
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
set_option maxHeartbeats 19000000
/-- Genuine original Parity(4.7) r20 full signed h=-2 SOURCE is
O_A(exp(L)L^-A) close to post-Psi Mellin B' with TRUE independent
selected e and reserved/skipped-Q vStar SOURCE supports. Every original
20! factorial, 2π Mellin frequency, original B590 f0/f1 Schwartz
Fourier box, full Ppart W1 parity and original E L^-88≤e≤E gate
survive, separately for each epsilon=1 and epsilon=E. The positive
physical vStar coefficient is independent of selected e and outer alpha.
The original β/4 Rankin and outside-e Fourier errors were already paid
BEFORE Cauchy, with no change to source stage. Full TypeII 4.2 still
needs Cauchy square, diagonal/offdiagonal and summation. -/
theorem parity_eventually_original_signed_source_to_cartesian_Psi_Bprime_all_log434_four
    (betaP A : ℝ) (hbetaP : 0 < betaP)
    (jQ : ℕ)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ ≤ betaP/4) :
    ∀ᶠ L : ℝ in atTop,
      (3:ℝ)^16 ≤ L ∧ jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
      ∀ (E : ℝ), 1 ≤ E → E ≤ Real.exp ((1-betaP)*L) →
      ∀ (Psi : ℝ → ℝ) (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
        (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ))),
        (∀ t, 0 ≤ Psi t) → (∀ t, Psi t ≤ 1) →
      ∀ (slot : Fin 20) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (Acoef Bcoef : ℝ), 0 ≤ Acoef → 0 ≤ Bcoef →
        (∀ m ∈ K, ‖α m‖ ≤ Acoef) →
        (∀ n ∈ J, ‖β n‖ ≤ Bcoef) →
      ∀ (signed : Bool),
      ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
          (sourceOriginalLiteralDepth 20 L) L Psi K J α β signed 0
          ⌊2*Real.exp L⌋₊ -
        parityOriginalSignedCartesianPsiBprime434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi hSmooth (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
          K J α β signed ⌊2*Real.exp L⌋₊ L‖ ≤
        4*Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_signed_source_to_intrinsic_Psi_Bprime_all_log434_four
    betaP A hbetaP jQ hBand] with L h
  refine ⟨h.1,h.2.1,?_⟩
  intro band hb E hElo hEhi Psi hSupport hSmooth hPsiPos hPsiLe
    slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed
  have hBound := h.2.2 band hb E hElo hEhi Psi hSupport hSmooth
    hPsiPos hPsiLe slot K J α β Acoef Bcoef hAcoef hBcoef hα hβ signed
  rw [parity_original_signed_intrinsic_Psi_post_eq_cartesian434_four
    (sourceOriginalLiteralDepth 20 L) L E band slot Psi hSmooth
    (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
    K J α β signed ⌊2*Real.exp L⌋₊ L] at hBound
  exact hBound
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
set_option maxHeartbeats 19000000
/-- Fully historical e-first Parity (4.7) integrand after genuine Ψ(u/x)
logarithmic Mellin inversion, source coefficient a_e(e) INCLUDES
historical E L^-88≤e≤E, and the genuine v-side H_0(vStar), W1(v),
epsilon(v), and exact ordinary/Q product gate are OUTSIDE the e-window.
Both original signed branches and h=-2 alpha beta K,J remain unchanged. -/
def parityOriginalSignedHistoricalAEPsiBprimeAtXi434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) : ℂ :=
  ∫ s : ℝ, parityOriginalSignedWindowPsiMellinKernel434
    L Psi hSmooth hSupport s *
    (∑ δ : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
      ∑ e ∈ parityOriginalReservedCartesianESupport434 d L band slot δ,
        parityOriginalHistoricalWindowAE434 d L E band slot δ ξ (2*Real.pi*s) e *
        (∑ u ∈ Finset.Ioc 0 Y,
          (∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
            parityOriginalIntrinsicUnwindowedEVStarAtU434 d L u signed
              band slot δ ξ (2*Real.pi*s) e vStar) *
          (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
            α w.1*β w.2)))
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
set_option maxHeartbeats 19000000
/-- The actual completed B' across BOTH source Lebesgue integrations,
with historical E L^-88≤e≤E inside a_e and the physical H(vStar)
independent of all source e/Fourier coefficient parameters. -/
def parityOriginalSignedHistoricalAEPsiBprime434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) : ℂ :=
  ∫ ξ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ,
    parityOriginalSignedHistoricalAEPsiBprimeAtXi434Four
      d L E band slot ξ Psi hSmooth hSupport K J α β signed Y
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
set_option maxHeartbeats 19000000
/-- SOURCE-true finite e FIRST / u NEXT historical Fourier e-window
moves solely into independent a_e(e), for any signed epsilon and true
original source Q cartesian e and vStar supports. It never changes the
external alpha beta h=-2 pair fibre. -/
theorem parity_original_historical_AE_window_e_outer_bilinear_exact434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (Y : ℕ)
    (K J : Finset ℕ) (α β : ℕ → ℂ) :
    (∑ e ∈ parityOriginalReservedCartesianESupport434 d L band slot δ,
      parityOriginalSelectedEGateMellinCoefficient434 d L E band slot δ ξ rho e *
      (∑ u ∈ Finset.Ioc 0 Y,
        (∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
          parityOriginalIntrinsicEVStarAtU434 d L E u signed
            band slot δ ξ rho (e,vStar)) *
        (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
          α w.1*β w.2))) =
    ∑ e ∈ parityOriginalReservedCartesianESupport434 d L band slot δ,
      parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho e *
      (∑ u ∈ Finset.Ioc 0 Y,
        (∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
          parityOriginalIntrinsicUnwindowedEVStarAtU434 d L u signed
            band slot δ ξ rho e vStar) *
        (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
          α w.1*β w.2)) := by
  apply Finset.sum_congr rfl
  intro e he
  by_cases hWin : parityOriginalHistoricalEWindow434 L E e
  · simp only [parityOriginalHistoricalWindowAE434, if_pos hWin]
    apply congrArg (fun t : ℂ =>
      parityOriginalSelectedEGateMellinCoefficient434 d L E band slot δ ξ rho e * t)
    apply Finset.sum_congr rfl
    intro u hu
    apply congrArg (fun t : ℂ =>
      t * (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u, α w.1*β w.2))
    apply Finset.sum_congr rfl
    intro vStar hvStar
    rw [parity_original_historical_e_window_separated_from_physical_AV434]
    simp [hWin]
  · simp only [parityOriginalHistoricalWindowAE434, if_neg hWin,zero_mul]
    have hZeroU : (∑ u ∈ Finset.Ioc 0 Y,
      (∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
          parityOriginalIntrinsicEVStarAtU434 d L E u signed band slot δ ξ rho
            (e,vStar)) *
        (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
          α w.1*β w.2)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hZeroV : (∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434
          d L band slot δ,
        parityOriginalIntrinsicEVStarAtU434 d L E u signed band slot δ ξ rho
          (e,vStar)) = 0 := by
        apply Finset.sum_eq_zero
        intro vStar hvStar
        rw [parity_original_historical_e_window_separated_from_physical_AV434]
        simp [hWin]
      rw [hZeroV,zero_mul]
    rw [hZeroU,mul_zero]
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
set_option maxHeartbeats 19000000
/-- Original independently signed B590+Ψ Fourier/Mellin source B'
equals the historical a_e-windowed e-first expression under TWO real
Lebesgue integrations. The actual a_e is now independent of v and
carries the complete original selected Q factorial/Fourier multiplier,
while the true physical a_v contains H_0, W1 and multiplicity E sign. -/
theorem parity_original_signed_cartesian_Bprime_eq_historical_AE434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) :
    parityOriginalSignedCartesianPsiBprime434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T =
    parityOriginalSignedHistoricalAEPsiBprime434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T := by
  unfold parityOriginalSignedCartesianPsiBprime434Four
    parityOriginalSignedHistoricalAEPsiBprime434Four
  apply integral_congr_ae
  filter_upwards [] with ξ
  unfold parityOriginalSignedCartesianPsiBprimeAtXi434Four
    parityOriginalSignedHistoricalAEPsiBprimeAtXi434Four
  apply integral_congr_ae
  filter_upwards [] with s
  congr 1
  apply Finset.sum_congr rfl
  intro δ hδ
  exact parity_original_historical_AE_window_e_outer_bilinear_exact434_four
    d L E band slot δ ξ (2*Real.pi*s) signed Y K J α β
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
set_option maxHeartbeats 18000000
/-- The REAL original Parity h=-2 e,n,m fibre after changing the order
of finite sums. Unlike an abstract Cauchy kernel, this uses precisely
the physical source u and the actual e*vStar=ordinary(P,u) condition
inside the intrinsic H_0(vStar) source. -/
def parityOriginalHistoricalCauchyPhysicalAtENM434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (Y e n m : ℕ) : ℂ :=
  ∑ u ∈ Finset.Ioc 0 Y,
    if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then
      ∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
        parityOriginalIntrinsicUnwindowedEVStarAtU434
          d L u signed band slot δ ξ rho e vStar
    else 0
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
set_option maxHeartbeats 18000000
/-- The EXACT complete historical signed e,n Cauchy amplitude at one
real original f0/f1 B590 Fourier allocation and Ψ Mellin frequency.
Every source a_e(e), beta_n, alpha_m, original positive h=-2
m*n=4*u+1 fibre, source physical vStar and H_0, W1 and parity is
retained. The e,n pair is OUTERMOST, with the true original e-support
and actual J-beta support; not a hypothetical smooth majorant. -/
def parityOriginalHistoricalCauchyAtDelta434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) : ℂ :=
  ∑ e ∈ parityOriginalReservedCartesianESupport434 d L band slot δ,
    ∑ n ∈ J,
      (parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho e * β n) *
        (∑ m ∈ K, α m *
          parityOriginalHistoricalCauchyPhysicalAtENM434Four
            d L band slot δ ξ rho signed Y e n m)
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
set_option maxHeartbeats 18000000
/-- Exact integer h=-2 bilinear finite Fubini: the original genuine
`(m,n)` pairs satisfying `m*n=4*u+1` regroup with n OUTER, m INSIDE,
without dropping positivity or altering any arbitrary physical u
coefficient and outer complex alpha,beta. This is a precise identity,
not a Cauchy majorant or a hypothetical cofactor replacement. -/
theorem parity_original_shift_two_u_mn_to_n_m_u434_four
    (U K J : Finset ℕ) (α β : ℕ → ℂ) (V : ℕ → ℂ) :
    (∑ u ∈ U,
      V u * (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α w.1 * β w.2)) =
    ∑ n ∈ J, β n * (∑ m ∈ K, α m *
      (∑ u ∈ U, if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then V u else 0)) := by
  classical
  have hFibre (u : ℕ) :
      (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        α w.1 * β w.2) =
      ∑ m ∈ K, ∑ n ∈ J,
        if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then α m * β n else 0 := by
    unfold parityOriginalShiftTwoPositivePairFibre434Four
    rw [Finset.sum_filter]
    exact Finset.sum_product K J (fun z : ℕ × ℕ =>
      if 0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2=4*u+1 then α z.1 * β z.2 else 0)
  calc
    _ = ∑ u ∈ U, V u * (∑ m ∈ K, ∑ n ∈ J,
          if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then α m * β n else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hFibre u]
    _ = ∑ u ∈ U, ∑ m ∈ K, ∑ n ∈ J,
          V u * (if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then α m * β n else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
    _ = ∑ m ∈ K, ∑ u ∈ U, ∑ n ∈ J,
          V u * (if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then α m * β n else 0) :=
        Finset.sum_comm
    _ = ∑ m ∈ K, ∑ n ∈ J, ∑ u ∈ U,
          V u * (if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then α m * β n else 0) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact Finset.sum_comm
    _ = ∑ n ∈ J, ∑ m ∈ K, ∑ u ∈ U,
          V u * (if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then α m * β n else 0) :=
        Finset.sum_comm
    _ = ∑ n ∈ J, β n * (∑ m ∈ K, α m *
          (∑ u ∈ U, if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then V u else 0)) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      calc
        (∑ u ∈ U, V u *
          (if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then α m * β n else 0)) =
        ∑ u ∈ U, β n *
          (α m * (if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then V u else 0)) := by
            apply Finset.sum_congr rfl
            intro u hu
            by_cases h : 0 < m ∧ 0 < n ∧ m*n = 4*u+1
            · simp [h]
              ring
            · simp [h]
        _ = β n * (∑ u ∈ U, α m *
          (if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then V u else 0)) := by
            rw [Finset.mul_sum]
        _ = β n * (α m * (∑ u ∈ U,
          if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then V u else 0)) := by
            have hDist :
                (∑ u ∈ U, α m *
                  (if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then V u else 0)) =
                α m * (∑ u ∈ U,
                  if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then V u else 0) := by
              rw [Finset.mul_sum]
            exact congrArg (fun z : ℂ => β n * z) hDist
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
set_option maxHeartbeats 18000000
/-- The actual source historical (4.7) e-first physical B' at fixed
δ,ξ,rho is LITERALLY the original e,n-outer Parity(4.10) Cauchy
bilinear sum, with full α_m, β_n, h=-2, B509 residual and both
separate eps signs. This equality is BEFORE taking any square. -/
theorem parity_original_historical_e_first_eq_actual_e_n_cauchy434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    (∑ e ∈ parityOriginalReservedCartesianESupport434 d L band slot δ,
      parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho e *
        (∑ u ∈ Finset.Ioc 0 Y,
          (∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
            parityOriginalIntrinsicUnwindowedEVStarAtU434
              d L u signed band slot δ ξ rho e vStar) *
          (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
            α w.1*β w.2))) =
    parityOriginalHistoricalCauchyAtDelta434Four d L E band slot δ ξ rho
      K J α β signed Y := by
  unfold parityOriginalHistoricalCauchyAtDelta434Four
  apply Finset.sum_congr rfl
  intro e he
  let V : ℕ → ℂ := fun u =>
    ∑ vStar ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
      parityOriginalIntrinsicUnwindowedEVStarAtU434 d L u signed band slot δ ξ rho e vStar
  have hReindex := parity_original_shift_two_u_mn_to_n_m_u434_four
    (Finset.Ioc 0 Y) K J α β V
  change parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho e *
      (∑ u ∈ Finset.Ioc 0 Y,
        V u * (∑ w ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
          α w.1*β w.2)) =
    ∑ n ∈ J, (parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho e * β n) *
      (∑ m ∈ K, α m * (∑ u ∈ Finset.Ioc 0 Y,
        if (0 < m ∧ 0 < n ∧ m*n = 4*u+1) then V u else 0))
  rw [hReindex, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 17000000
/-- The selected e's contributing NONZERO source Parity(4.7) coefficient
really lie in the historical finite E-window: exact source e-n Cauchy
sum can be RESTRICTED to the true valid e support without changing its
value. This avoids overpaying for all 20! Q configurations. -/
theorem parity_original_historical_cauchy_e_window_restrict_exact434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    parityOriginalHistoricalCauchyAtDelta434Four d L E band slot δ ξ rho
      K J α β signed Y =
    ∑ e ∈ parityOriginalHistoricalCauchyActiveESupport434
        d L E band slot δ,
      ∑ n ∈ J,
        (parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho e * β n) *
          (∑ m ∈ K, α m *
            parityOriginalHistoricalCauchyPhysicalAtENM434Four
              d L band slot δ ξ rho signed Y e n m) := by
  unfold parityOriginalHistoricalCauchyAtDelta434Four
    parityOriginalHistoricalCauchyActiveESupport434
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hwin : parityOriginalHistoricalEWindow434 L E e
  · simp only [if_pos hwin]
  · have hAE0 := parity_original_historical_AE_zero_outside_window434
      d L E band slot δ ξ rho e hwin
    simp only [if_neg hwin, hAE0,zero_mul, Finset.sum_const_zero]
end Green64Analytic.Parity
end
end
