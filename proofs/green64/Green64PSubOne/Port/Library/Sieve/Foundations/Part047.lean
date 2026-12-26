module

public import Green64.Library.Sieve.Foundations.Part047
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part046

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part047` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 1900000
/-- Exact positive shifted m*n=u+2 physical u support for genuine
source beta dyads V≤n≤2V, including the right endpoint n=2V.
No lower UV bound, no strict upper beta assumption and no fake Y0≤Ybox. -/
theorem parity_original_TypeII_true_physical_u_le_Ybox_nclosed434_four
    (U V : ℝ) (m n u : ℕ)
    (hU : 0<U) (hV : 0<V)
    (hm : (m:ℝ)<2*U) (hn : (n:ℝ)≤2*V)
    (hEq : m*n=4*u+1) :
    u ≤ Nat.ceil (6*U*V) := by
  have hm0 : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hProd : (m:ℝ)*(n:ℝ) ≤ (2*U)*(2*V) := by
    calc
      _ ≤ (2*U)*(n:ℝ) :=
        mul_le_mul_of_nonneg_right hm.le hn0
      _ ≤ (2*U)*(2*V) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
  have heq : (m:ℝ)*(n:ℝ)=4*(u:ℝ)+1 := by exact_mod_cast hEq
  have hCeil : 6*U*V≤((Nat.ceil (6*U*V)):ℝ) := Nat.le_ceil _
  have hUV : 0<U*V := mul_pos hU hV
  have hu : (u:ℝ)≤((Nat.ceil (6*U*V)):ℝ) := by
    nlinarith [hProd,heq,hCeil,hUV]
  exact_mod_cast hu
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 1900000
theorem parity_original_positive_pair_fibre_zero_beyond_true_Ybox_nclosed434_four
    (U V : ℝ) (K J : Finset ℕ) (alpha beta : ℕ → ℂ) (u : ℕ)
    (hU : 0<U) (hV : 0<V)
    (hK : ∀m∈K,(m:ℝ)<2*U)
    (hJ : ∀n∈J,(n:ℝ)≤2*V)
    (hFar : Nat.ceil (6*U*V)<u) :
    (∑z∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
      alpha z.1*beta z.2)=0 := by
  apply Finset.sum_eq_zero
  intro z hz
  have h := Finset.mem_filter.mp hz
  have hmem := Finset.mem_product.mp h.1
  rcases h.2 with ⟨hm,hn,heq⟩
  have hY := parity_original_TypeII_true_physical_u_le_Ybox_nclosed434_four
    U V z.1 z.2 u hU hV (hK z.1 hmem.1) (hJ z.2 hmem.2) heq
  omega
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 1900000
/-- General original Ψ-weighted physical bilinear sum, with any
extra complex weight H(u) (e.g., actual post-Mellin e-first source),
is EXACTLY invariant under Y0↔Ybox. Neither a fabricated Y0⊆Ybox
nor any assumption on the unphysical H source is inserted. -/
theorem parity_original_weighted_Psi_physical_Ybox_eq_Y0_nclosed434_four
    (L U V : ℝ) (Psi : ℝ → ℝ)
    (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ) (H : ℕ → ℂ)
    (hU : 0<U) (hV : 0<V)
    (hK : ∀m∈K,(m:ℝ)<2*U)
    (hJ : ∀n∈J,(n:ℝ)≤2*V) :
    (∑u∈Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
      (((Psi ((u:ℝ)/Real.exp L):ℝ):ℂ)*H u) *
        (∑z∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
          alpha z.1*beta z.2)) =
    (∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
      (((Psi ((u:ℝ)/Real.exp L):ℝ):ℂ)*H u) *
        (∑z∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
          alpha z.1*beta z.2)) := by
  classical
  let Y0 := ⌊2*Real.exp L⌋₊
  let Ybox := Nat.ceil (6*U*V)
  let W : ℕ → ℂ := fun u =>
    (((Psi ((u:ℝ)/Real.exp L):ℝ):ℂ)*H u) *
      (∑z∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
        alpha z.1*beta z.2)
  have hY0 (u : ℕ) (hu : Y0<u) : W u=0 := by
    have hPsiZero : Psi ((u:ℝ)/Real.exp L)=0 := by
      by_contra hh
      have h := parity_original_TypeII_psi_nonzero_u_le_old_Y0_434
        L Psi hPsi u hh
      omega
    simp [W,hPsiZero]
  have hYbox (u : ℕ) (hu : Ybox<u) : W u=0 := by
    have hFibre := parity_original_positive_pair_fibre_zero_beyond_true_Ybox_nclosed434_four
      U V K J alpha beta u hU hV hK hJ hu
    simp [W,hFibre]
  have hLeft : (∑u∈Finset.Ioc 0 Y0,W u) =
      ∑u∈Finset.Ioc 0 (min Y0 Ybox),W u := by
    symm
    apply Finset.sum_subset
    · intro u hu
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hu).1,
        (Finset.mem_Ioc.mp hu).2.trans (min_le_left _ _)⟩
    · intro u hu huNot
      have huBeyond : Ybox<u := by
        have huY0 := (Finset.mem_Ioc.mp hu).2
        have hNot : ¬u ≤ min Y0 Ybox := by
          intro h
          exact huNot (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hu).1,h⟩)
        omega
      exact hYbox u huBeyond
  have hRight : (∑u∈Finset.Ioc 0 Ybox,W u) =
      ∑u∈Finset.Ioc 0 (min Ybox Y0),W u := by
    symm
    apply Finset.sum_subset
    · intro u hu
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hu).1,
        (Finset.mem_Ioc.mp hu).2.trans (min_le_left _ _)⟩
    · intro u hu huNot
      have huBeyond : Y0<u := by
        have huYbox := (Finset.mem_Ioc.mp hu).2
        have hNot : ¬u ≤ min Ybox Y0 := by
          intro h
          exact huNot (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hu).1,h⟩)
        omega
      exact hY0 u huBeyond
  change (∑u∈Finset.Ioc 0 Y0,W u) =
    (∑u∈Finset.Ioc 0 Ybox,W u)
  calc
    _ = ∑u∈Finset.Ioc 0 (min Y0 Ybox),W u := hLeft
    _ = ∑u∈Finset.Ioc 0 (min Ybox Y0),W u := by rw [min_comm]
    _ = _ := hRight.symm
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
set_option maxHeartbeats 2300000
/-- Exact original e-first Psi Mellin and full Q-box after the
physical n≤2V BETA endpoint, preserving same L and actual Ybox. -/
theorem parity_original_true_physical_e_first_Psi_Mellin_Ybox_eq_Y0_nclosed434_four
    (d : ℕ) (L E U V : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (hU : 0<U) (hV : 0<V)
    (signed : Bool) (band : Fin (d+1)) (slot : Fin 20)
    (xi : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSource : Function.support Psi ⊆ Set.Icc 1 2)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (hK : ∀m∈K,(m:ℝ)<2*U)
    (hJ : ∀n∈J,(n:ℝ)≤2*V) :
    (∫ s : ℝ, parityOriginalSignedWindowPsiMellinKernel434
      L Psi hSmooth hSupport s *
      (∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
        parityOriginalSignedIntrinsicEFirstFullAtU434
          d L E u signed band slot (2*Real.pi*s) xi *
        (∑z∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
          alpha z.1*beta z.2))) =
    (∫ s : ℝ, parityOriginalSignedWindowPsiMellinKernel434
      L Psi hSmooth hSupport s *
      (∑u∈Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
        parityOriginalSignedIntrinsicEFirstFullAtU434
          d L E u signed band slot (2*Real.pi*s) xi *
        (∑z∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
          alpha z.1*beta z.2))) := by
  let W : ℕ → ℂ := fun u =>
    ∑z∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
      alpha z.1*beta z.2
  have hPos (Y : ℕ) : ∀u∈Finset.Ioc 0 Y,0<u := by
    intro u hu
    exact (Finset.mem_Ioc.mp hu).1
  have hFubini (Y : ℕ) :=
    parity_original_intrinsic_e_first_Psi_Mellin_finite_u_fubini434
      d L E hL hd (Finset.Ioc 0 Y) (hPos Y) signed band slot xi
      Psi hSmooth hSupport W
  rw [hFubini (Nat.ceil (6*U*V)),
      hFubini ⌊2*Real.exp L⌋₊]
  have hCut := parity_original_weighted_Psi_physical_Ybox_eq_Y0_nclosed434_four
    L U V Psi hPsiSource K J alpha beta
      (fun u => parityOriginalSignedIntrinsicEFirstFullAtU434
        d L E u signed band slot 0 xi)
    hU hV hK hJ
  dsimp only [W] at hCut ⊢
  calc
    _ = ∑u∈Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
      (((Psi ((u:ℝ)/Real.exp L):ℝ):ℂ) *
       parityOriginalSignedIntrinsicEFirstFullAtU434 d L E u signed band slot 0 xi) *
      (∑z∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
        alpha z.1*beta z.2) := hCut.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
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
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 2300000
/-- Source-exact original whole real Q-box transport under genuine
K/J physical support, with no fake cutoff inclusion and no UV lower
bound. Same original Mellin, Q frequencies, selected e and epsilon. -/
theorem parity_original_true_physical_historical_Cauchy_QBox_Ybox_eq_Y0_nclosed434_four
    (d : ℕ) (L E U V : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (hU : 0<U) (hV : 0<V)
    (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSource : Function.support Psi ⊆ Set.Icc 1 2)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (hK : ∀m∈K,(m:ℝ)<2*U)
    (hJ : ∀n∈J,(n:ℝ)≤2*V)
    (signed : Bool) (T : ℝ) :
    parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
      d L E band slot Psi hSmooth hSupport K J alpha beta signed
      (Nat.ceil (6*U*V)) T =
    parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
      d L E band slot Psi hSmooth hSupport K J alpha beta signed
      ⌊2*Real.exp L⌋₊ T := by
  have hEq (Y : ℕ) :
      parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
        d L E band slot Psi hSmooth hSupport K J alpha beta signed Y T =
      parityOriginalSignedIntrinsicPsiPostIntegrated434Four
        d L E band slot Psi hSmooth hSupport K J alpha beta signed Y T := by
    rw [←parity_original_actual_historical_Psi_Bprime_QBox_eq_Cauchy_Mellin434_four]
    rw [←parity_original_signed_cartesian_Bprime_eq_historical_AE434_four]
    exact (parity_original_signed_intrinsic_Psi_post_eq_cartesian434_four
      d L E band slot Psi hSmooth hSupport K J alpha beta signed Y T).symm
  rw [hEq (Nat.ceil (6*U*V)),hEq ⌊2*Real.exp L⌋₊]
  unfold parityOriginalSignedIntrinsicPsiPostIntegrated434Four
  apply integral_congr_ae
  filter_upwards [] with xi
  unfold parityOriginalSignedIntrinsicPsiBprimeAtXi434Four
  exact parity_original_true_physical_e_first_Psi_Mellin_Ybox_eq_Y0_nclosed434_four
    d L E U V hL hd hU hV signed band slot xi Psi hSmooth hSupport
    hPsiSource K J alpha beta hK hJ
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
set_option maxHeartbeats 14000000
/-- Original signed source pre-Cauchy real Psi plus Q-box comparison
with genuine full physical beta n≤2V endpoint and expL≤4UV,
using source exact Ybox↔Y0 after Mellin, no false numeric inclusion. -/
theorem parity_eventually_original_signed_source_to_actual_capfree_Psi_Mellin_Bprime_quarter434_four
    (betaP A : ℝ) (hbetaP : 0<betaP)
    (jQ : ℕ)
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ ≤ betaP/4) :
    ∀ᶠ L : ℝ in atTop,
      (3:ℝ)^16 ≤ L ∧ jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
      ∀ (E U V : ℝ), 1≤E → E≤Real.exp ((1-betaP)*L) →
        0<U → 0<V → Real.exp L≤4*U*V →
      ∀ (Psi : ℝ → ℝ) (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
        (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ))),
        (∀t,0≤Psi t) → (∀t,Psi t≤1) →
      ∀ (slot : Fin 20) (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
        (Acoef Bcoef : ℝ), 0≤Acoef → 0≤Bcoef →
        (∀m∈K, ‖alpha m‖≤Acoef) → (∀n∈J, ‖beta n‖≤Bcoef) →
        (∀m∈K,(m:ℝ)<2*U) → (∀n∈J,(n:ℝ)≤2*V) →
      ∀ (signed : Bool),
      ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
          (sourceOriginalLiteralDepth 20 L) L Psi K J alpha beta signed 0
          ⌊2*Real.exp L⌋₊ -
        parityOriginalActualPsiMellinCapfreeBprimeQBox434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi hSmooth (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
          K J alpha beta signed L‖ ≤
        4*Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_signed_source_to_historical_Psi_Mellin_Cauchy_QBox_all_log434_four
    betaP A hbetaP jQ hBand,
    parity_eventually_original_cartesian_selected_e_odd_unit434,
    parity_eventually_odd_carrier434_four] with L hOld hOdd hOddC
  refine ⟨hOld.1,hOld.2.1,?_⟩
  intro band hb E U V hE hEhi hU hV hUV Psi hSupport hSmooth
    hPsiPos hPsiLe slot K J alpha beta Acoef Bcoef hAcoef hBcoef
    hAlpha hBeta hK hJ signed
  have hSelected :
      ∀ (δ : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → Bool),
      ∀e∈parityOriginalHistoricalCauchyActiveESupport434
        (sourceOriginalLiteralDepth 20 L) L E band slot δ,0<e := by
    intro δ e he
    have he0 : e∈parityOriginalReservedCartesianESupport434
        (sourceOriginalLiteralDepth 20 L) L band slot δ :=
      (Finset.mem_filter.mp he).1
    exact (hOdd.2 band slot δ e he0).2.1
  have hL : 0<L := by nlinarith [hOld.1]
  have hCut := parity_original_true_physical_historical_Cauchy_QBox_Ybox_eq_Y0_nclosed434_four
    (sourceOriginalLiteralDepth 20 L) L E U V hL rfl hU hV
    band slot Psi hSmooth
    (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
    hSupport K J alpha beta hK hJ signed L
  have hEq := parity_original_actual_historical_Psi_Mellin_Ybox_eq_capfree434_four
    (sourceOriginalLiteralDepth 20 L) L E U V hL hU.le hV.le
    band slot hSelected hOddC K J
    (by intro m hm; exact (hK m hm).le)
    (by intro n hn; linarith [(hJ n hn)])
    Psi hSmooth (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
    alpha beta signed L
  have hBound := hOld.2.2 band hb E hE hEhi Psi hSupport hSmooth
    hPsiPos hPsiLe slot K J alpha beta Acoef Bcoef hAcoef hBcoef
    hAlpha hBeta signed
  rw [←hCut,hEq] at hBound
  exact hBound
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
set_option maxHeartbeats 2000000
/-- The original shifted-divisor quadratic moment is uniformly
polynomial at the ACTUAL cap-free Parity(4.10) cutoff
Ybox=ceil(6UV), for all physical positive U,V with UV<=Cbox exp L, no lower bound on UV.
No extension by pointwise s cutoff: this is an independent
POSITIVE arithmetic estimate from the genuine fourth divisor moment.
Its exponent 16 is fixed before TypeII precision; Cbox affects only
the eventual lower threshold for L. -/
theorem parity_eventually_original_true_Ybox_shifted_tau_square_polylog_noUVlower434_four
    (Cbox : ℝ) (hCbox : 1≤Cbox) :
    ∀ᶠ L : ℝ in atTop,
      1≤L ∧ ∀ (U V : ℝ),
      0<U → 0<V → U*V≤Cbox*Real.exp L →
      let Y := Nat.ceil (6*U*V)
      (∑u∈Finset.Ioc 0 Y, (((4*u+1).divisors.card:ℝ)^2)) ≤
        Real.exp L*L^16 := by
  let D : ℝ := 24*Cbox+5
  have hD : 0<D := by dsimp [D]; linarith
  have hT : 1≤(3:ℝ)^15 := by norm_num
  filter_upwards [eventually_ge_atTop (max 1 (D*(3:ℝ)^15))]
    with L hL
  have hLone : 1≤L := (le_max_left _ _).trans hL
  have hLD : D≤L := by
    have hh := mul_le_mul_of_nonneg_left hT hD.le
    have hLpow := (le_max_right (1:ℝ) (D*(3:ℝ)^15)).trans hL
    nlinarith
  refine ⟨hLone,?_⟩
  intro U V hU hV hUVhi
  let Y := Nat.ceil (6*U*V)
  have hExp : 0<Real.exp L := Real.exp_pos _
  have hExpOne : 1≤Real.exp L := by
    have hh := Real.add_one_le_exp L
    linarith
  have hY0 : 0≤6*U*V := by positivity
  have hCeil : (Y:ℝ)<6*U*V+1 := Nat.ceil_lt_add_one hY0
  have hYhigh : ((4*Y+1:ℕ):ℝ)≤D*Real.exp L := by
    dsimp [D]
    push_cast
    nlinarith [hCeil,hUVhi,hExpOne]
  have hYpos : 0<((4*Y+1:ℕ):ℝ) := by
    exact_mod_cast (show 0<4*Y+1 by omega)
  have hYone : 1≤((4*Y+1:ℕ):ℝ) := by
    exact_mod_cast (show 1≤4*Y+1 by omega)
  have hLogUpper : Real.log ((4*Y+1:ℕ):ℝ) ≤ Real.log D+L := by
    have hh := Real.log_le_log hYpos hYhigh
    rw [Real.log_mul hD.ne' (Real.exp_ne_zero L),Real.log_exp] at hh
    exact hh
  have hLogD : Real.log D≤D-1 := Real.log_le_sub_one_of_pos hD
  have hLogLow : 0≤1+Real.log ((4*Y+1:ℕ):ℝ) := by
    have hh := Real.log_nonneg hYone
    linarith
  have hLogHigh : 1+Real.log ((4*Y+1:ℕ):ℝ)≤3*L := by
    linarith [hLogUpper,hLogD,hLD,hLone]
  have hDivMoment := parity_original_shift_two_divisor_square_moment434_four Y
  have hPower : (3*L)^15=(3:ℝ)^15*L^15 := by ring
  calc
    (∑u∈Finset.Ioc 0 Y, (((4*u+1).divisors.card:ℝ)^2)) ≤
      ((4*Y+1:ℕ):ℝ)*(1+Real.log ((4*Y+1:ℕ):ℝ))^15 := hDivMoment
    _ ≤ (D*Real.exp L)*(3*L)^15 :=
      mul_le_mul hYhigh (pow_le_pow_left₀ hLogLow hLogHigh 15)
        (pow_nonneg (by positivity) _) (by positivity)
    _ = (D*(3:ℝ)^15)*Real.exp L*L^15 := by rw [hPower]; ring
    _ ≤ L*Real.exp L*L^15 := by
      have hDpow : D*(3:ℝ)^15≤L :=
        (le_max_right (1:ℝ) (D*(3:ℝ)^15)).trans hL
      have hPositive : 0≤Real.exp L*L^15 :=
        mul_nonneg hExp.le (pow_nonneg (by linarith : 0≤L) 15)
      convert (mul_le_mul_of_nonneg_right hDpow hPositive) using 1 <;> ring
    _ = Real.exp L*L^16 := by ring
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
set_option maxHeartbeats 2000000
/-- The entire ORIGINAL moving P-group W1(P,u) times shifted
τ(u+2) source factorization mass is uniformly polylog at the
ACTUAL cap-free Ybox=ceil(6UV), not only old Y0=floor(2x).
No bounded-u restriction is suppressed at fixed Mellin frequency.
The bound remains exp(L)L^(C_W1+16), for every FIXED Cbox≥1,
with exactly the original all-P group divisor weight. -/
theorem parity_eventually_original_true_Ybox_W1_shifted_tau_polylog_noUVlower434_four
    (Cbox : ℝ) (hCbox : 1≤Cbox) :
    ∀ᶠ L : ℝ in atTop,
      1≤L ∧ ∀ (U V : ℝ),
      0<U → 0<V → U*V≤Cbox*Real.exp L →
      let Y := Nat.ceil (6*U*V)
      (∑u∈Finset.Ioc 0 Y,
        sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
          ((4*u+1).divisors.card:ℝ)) ≤
        Real.exp L*L^parityOriginalW1PolylogExponent434*L^16 := by
  filter_upwards [parity_eventually_original_true_Ybox_shifted_tau_square_polylog_noUVlower434_four
      Cbox hCbox,
    parity_eventually_original_actual_W1_pointwise_polylog434]
    with L hMoment hW1
  refine ⟨hMoment.1,?_⟩
  intro U V hU hV hUVhi
  let Y := Nat.ceil (6*U*V)
  have hL : 0<L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hMoment.1
  have hWpos : 0≤L^parityOriginalW1PolylogExponent434 := by positivity
  have hFirst := parity_original_shift_two_tau_first_le_second_moment434_four Y
  have hSecond := hMoment.2 U V hU hV hUVhi
  calc
    (∑u∈Finset.Ioc 0 Y,
      sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
        ((4*u+1).divisors.card:ℝ)) ≤
      (∑u∈Finset.Ioc 0 Y,
        L^parityOriginalW1PolylogExponent434 * ((4*u+1).divisors.card:ℝ)) := by
          apply Finset.sum_le_sum
          intro u hu
          exact mul_le_mul_of_nonneg_right (hW1 u) (Nat.cast_nonneg _)
    _ = L^parityOriginalW1PolylogExponent434 *
      (∑u∈Finset.Ioc 0 Y, ((4*u+1).divisors.card:ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ L^parityOriginalW1PolylogExponent434 *
      (∑u∈Finset.Ioc 0 Y, (((4*u+1).divisors.card:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left hFirst hWpos
    _ ≤ L^parityOriginalW1PolylogExponent434 * (Real.exp L*L^16) :=
      mul_le_mul_of_nonneg_left hSecond hWpos
    _ = Real.exp L*L^parityOriginalW1PolylogExponent434*L^16 := by ring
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
set_option maxHeartbeats 3200000
/-- TRUE expanded Parity(4.10) cap-free physical Ybox=ceil(6UV)
shifted-divisor τ(u+2) / B590 Fourier source mass, integrated over
ALL its original Q frequency cubes, Boolean allocations and all
20 reserved slots. This is an independent POSITIVE enlarged-carrier
estimate, valid already at fixed real Mellin rho, not a fabricated
pointwise equality of the Y0 and Ybox e/n source sums. The original
factorial and Q selected/skipped prime information stays INSIDE W1;
no extra Q Fourier gate or L^S fine-cell loss. Cbox>=1 fixed first;
precision-independent log exponent CW1+16+CF unchanged. -/
theorem parity_eventually_original_true_Ybox_signed_fullQ_tau_allslots_polylog_noUVlower434_four
    (Cbox : ℝ) (hCbox : 1≤Cbox) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (U V : ℝ), 0<U → 0<V →
        U*V≤Cbox*Real.exp L →
      ∀ (E : ℝ) (signed : Bool)
        (band : Fin (sourceOriginalLiteralDepth 20 L+1)),
      (∑slot : Fin 20,
        ∑delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool,
          ∫xi in parityOriginalActualFullQFrequencyCube434 L,
            ∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
              ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
                (sourceOriginalLiteralDepth 20 L) L E u signed band slot delta xi‖ *
              ((4*u+1).divisors.card:ℝ)) ≤
        20*Real.exp L*L^parityOriginalW1PolylogExponent434*L^16*
          L^parityOriginalB590FixedFourierPolynomialExponent434 := by
  filter_upwards [parity_eventually_original_true_Ybox_W1_shifted_tau_polylog_noUVlower434_four
      Cbox hCbox,
    parity_eventually_original_actual_post_cauchy_Q_gate_L1_polylog434]
    with L hTau hGate
  refine ⟨hTau.1,?_⟩
  intro U V hU hV hUVhi E signed band
  have hL : 0<L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hTau.1
  let d := sourceOriginalLiteralDepth 20 L
  let Y := Nat.ceil (6*U*V)
  let Mass := ∑u∈Finset.Ioc 0 Y,
    sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
      ((4*u+1).divisors.card:ℝ)
  let B := Real.exp L*L^parityOriginalW1PolylogExponent434*L^16
  let C := L^parityOriginalB590FixedFourierPolynomialExponent434
  have hMass : 0≤Mass := by
    dsimp [Mass]
    apply Finset.sum_nonneg
    intro u hu
    exact mul_nonneg (source_original_W1_nonneg _ _) (Nat.cast_nonneg _)
  have hMassB : Mass≤B := hTau.2 U V hU hV hUVhi
  have hB : 0≤B := by dsimp [B]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hSlot (slot : Fin 20) :
      (∑delta : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → Bool,
          ∫xi in parityOriginalActualFullQFrequencyCube434 L,
            ∑u∈Finset.Ioc 0 Y,
              ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
                d L E u signed band slot delta xi‖ *
              ((4*u+1).divisors.card:ℝ)) ≤ B*C := by
    let n := (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length
    have hOne (delta : Fin n → Bool) :
        (∫xi in parityOriginalActualFullQFrequencyCube434 L,
            ∑u∈Finset.Ioc 0 Y,
              ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
                d L E u signed band slot delta xi‖ *
              ((4*u+1).divisors.card:ℝ)) ≤
        Mass*(∫xi : Fin n → ℝ,
          ‖parityOriginalActualPostCauchyQGate434 E
            (sourceActualSortedFrequencyScales 20 d L band slot) xi delta‖) :=
      parity_original_signed_fullQ_tau_Qcube_integral_le_W1_L1434_four
        d L E L hL signed band slot delta Y
    have hGateOne := hGate band slot E
    dsimp only at hGateOne
    calc
      _ ≤ ∑delta : Fin n → Bool,
        Mass*(∫xi : Fin n → ℝ,
          ‖parityOriginalActualPostCauchyQGate434 E
            (sourceActualSortedFrequencyScales 20 d L band slot) xi delta‖) := by
          apply Finset.sum_le_sum
          intro delta hdelta
          exact hOne delta
      _ = Mass*(∑delta : Fin n → Bool,
          ∫xi : Fin n → ℝ,
            ‖parityOriginalActualPostCauchyQGate434 E
              (sourceActualSortedFrequencyScales 20 d L band slot) xi delta‖) := by
          rw [Finset.mul_sum]
      _ ≤ Mass*C := mul_le_mul_of_nonneg_left hGateOne hMass
      _ ≤ B*C := mul_le_mul_of_nonneg_right hMassB hC
  have hAll :
      (∑slot : Fin 20,
        ∑delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool,
          ∫xi in parityOriginalActualFullQFrequencyCube434 L,
            ∑u∈Finset.Ioc 0 Y,
              ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
                d L E u signed band slot delta xi‖ *
              ((4*u+1).divisors.card:ℝ)) ≤ 20*(B*C) := by
    calc
      _ ≤ ∑_slot : Fin 20, B*C := by
        apply Finset.sum_le_sum
        intro slot hslot
        exact hSlot slot
      _ = 20*(B*C) := by simp
  calc
    _ ≤ 20*(B*C) := by simpa only [d,Y] using hAll
    _ = 20*Real.exp L*L^parityOriginalW1PolylogExponent434*L^16*
        L^parityOriginalB590FixedFourierPolynomialExponent434 := by
          dsimp [B,C]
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
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 1800000
/-- The complete ACTUAL extended Parity(4.10) Ybox=ceil6UV
20-slot original Q-integrated B590 shifted tau(u+2) mass, times
the genuine source Psi-Schwartz high-s Mellin moment R^-H M_H,
has arbitrary O_A(exp L L^-A) saving uniformly in physical U,V.
The Schwarz order H depends on A and C0, and is fixed before L;
Cbox>=1 is fixed first. This is an arithmetic budget statement,
NOT an equality Y0=Ybox for each fixed Mellin s and NOT by itself
a complex high-tail norm bound. -/
theorem parity_eventually_original_true_Ybox_signed_tau_Schwartz_moment_paid_noUVlower434_four
    (Cbox A C0 : ℝ) (hCbox : 1≤Cbox) (hC0 : 0<C0)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64) :
    ∃ H : ℕ, ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (U V : ℝ), 0<U → 0<V →
        U*V≤Cbox*Real.exp L →
      ∀ (E : ℝ) (signed : Bool)
        (band : Fin (sourceOriginalLiteralDepth 20 L+1)),
      let M_H := ∫s : ℝ, ‖s‖^H *
        ‖(𝓕 (parityOriginalLogCutoff434
          (fun t : ℝ => (Psi t : ℂ)) hSmooth hSupport) : 𝓢(ℝ,ℂ)) s‖
      (((L^C0/(2*Real.pi))^H)⁻¹ * M_H) *
        (∑slot : Fin 20,
          ∑delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
              band slot).length → Bool,
            ∫xi in parityOriginalActualFullQFrequencyCube434 L,
              ∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
                ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
                  (sourceOriginalLiteralDepth 20 L) L E u signed band slot delta xi‖ *
                ((4*u+1).divisors.card:ℝ)) ≤
      (20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-A) := by
  let Cmass : ℝ := parityOriginalW1PolylogExponent434+16+
    parityOriginalB590FixedFourierPolynomialExponent434
  obtain ⟨H,hPrecision⟩ :=
    parity_original_true_mellin_moment_order_exists434 A Cmass C0 hC0
  refine ⟨H,?_⟩
  filter_upwards [parity_eventually_original_true_Ybox_signed_fullQ_tau_allslots_polylog_noUVlower434_four
      Cbox hCbox] with L hSource
  refine ⟨hSource.1,?_⟩
  intro U V hU hV hUVhi E signed band
  have hL : 1≤L := hSource.1
  let M_H : ℝ := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hSmooth hSupport) : 𝓢(ℝ,ℂ)) s‖
  have hM : 0≤M_H := by
    dsimp [M_H]
    apply integral_nonneg
    intro s
    positivity
  have hLp : 0<L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hL
  have hR : 0<L^C0/(2*Real.pi) :=
    div_pos (Real.rpow_pos_of_pos hLp _) (by positivity)
  have hCoeff : 0≤((L^C0/(2*Real.pi))^H)⁻¹*M_H := by positivity
  have hMass := hSource.2 U V hU hV hUVhi E signed band
  have hPrec : Cmass+A≤C0*(H:ℝ) := by linarith [hPrecision]
  have hPower := parity_original_true_mellin_tail_source_mass_absorption434
    L C0 A Cmass M_H H hL hM hPrec
  have hRPow :
      L^parityOriginalW1PolylogExponent434*L^16*
        L^parityOriginalB590FixedFourierPolynomialExponent434 = L^Cmass := by
    dsimp [Cmass]
    rw [Real.rpow_add hLp,Real.rpow_add hLp]
    rw [←Real.rpow_natCast]
    ring
  dsimp only at hMass ⊢
  calc
    _ ≤ (((L^C0/(2*Real.pi))^H)⁻¹*M_H) *
          (20*Real.exp L*L^Cmass) := by
          apply mul_le_mul_of_nonneg_left _ hCoeff
          calc
            _ ≤ 20*Real.exp L*L^parityOriginalW1PolylogExponent434*L^16*
                  L^parityOriginalB590FixedFourierPolynomialExponent434 := hMass
            _ = 20*Real.exp L*L^Cmass := by
              rw [←hRPow]
              ring
    _ ≤ (20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-A) := hPower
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
set_option maxHeartbeats 2000000
/-- The original Parity(4.7) **ONE reserved Q slot** cap-free Bprime
HIGH-Ψ-Mellin complex integral has arbitrary O_A(exp L L^-A) saving
uniformly in expL<=UV<=Cbox expL. Its own positive weighted τ source
mass is bounded using `single_le_sum` BEFORE multiplication by the
Schwartz moment. This does NOT use the invalid |one complex slot|≤
|sum of complex slots| comparison. It is SOURCE-correct for the
specific reserved slot used by the original pre-Cauchy approximation.
The true Ybox=ceil6UV, original 2πs, full Q allocations and
selected-e positivity/cofactor K,J supports are retained.
H is chosen before L. Not yet general TypeII(4.2). -/
theorem parity_eventually_original_true_Ybox_capfree_single_slot_high_anylog_noUVlower434_four
    (Cbox goal C0 : ℝ) (hCbox : 1≤Cbox) (hC0 : 0<C0)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64) :
    ∃ H : ℕ, ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (U V : ℝ), 0<U → 0<V →
        U*V≤Cbox*Real.exp L →
      ∀ (E : ℝ) (signed : Bool)
        (band : Fin (sourceOriginalLiteralDepth 20 L+1))
        (slot : Fin 20)
        (K J : Finset ℕ) (alpha beta : ℕ → ℂ),
        (∀ (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
              band slot).length → Bool),
          ∀e∈parityOriginalHistoricalCauchyActiveESupport434
            (sourceOriginalLiteralDepth 20 L) L E band slot delta,0<e) →
        (∀m∈K,(m:ℝ)≤2*U) →
        (∀n∈J,(n:ℝ)≤3*V) →
        (∀m∈K,‖alpha m‖≤1) →
        (∀n∈J,‖beta n‖≤1) →
      let d := sourceOriginalLiteralDepth 20 L
      let R := L^C0/(2*Real.pi)
      let M_H := ∫s : ℝ, ‖s‖^H *
        ‖(𝓕 (parityOriginalLogCutoff434
          (fun t : ℝ => (Psi t : ℂ)) hSmooth hSupport) : 𝓢(ℝ,ℂ)) s‖
      ‖∫s in {s : ℝ | R≤‖s‖},
        parityOriginalSignedWindowPsiMellinKernel434 L Psi hSmooth hSupport s *
        (∑delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool,
          ∫xi in parityOriginalActualFullQFrequencyCube434 L,
            parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
              d L E band slot delta xi (2*Real.pi*s)
              K J alpha beta signed)‖ ≤
        (20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal) := by
  obtain ⟨H,hSource⟩ :=
    parity_eventually_original_true_Ybox_signed_tau_Schwartz_moment_paid_noUVlower434_four
      Cbox goal C0 hCbox hC0 Psi hSmooth hSupport
  refine ⟨H,?_⟩
  filter_upwards [hSource, parity_eventually_odd_carrier434_four] with L hSourceL hOddC
  refine ⟨hSourceL.1,?_⟩
  intro U V hU hV hUVhi E signed band slot K J alpha beta
    hSelected hK hJ hAlpha hBeta
  let d := sourceOriginalLiteralDepth 20 L
  let Ybox := Nat.ceil (6*U*V)
  let R := L^C0/(2*Real.pi)
  let M_H := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hSmooth hSupport) : 𝓢(ℝ,ℂ)) s‖
  let SlotMass : ℝ := ∑delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool,
    ∫xi in parityOriginalActualFullQFrequencyCube434 L,
      ∑u∈Finset.Ioc 0 Ybox,
        ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
          d L E u signed band slot delta xi‖ *
        ((4*u+1).divisors.card:ℝ)
  let AllMass : ℝ := ∑slot0 : Fin 20,
    ∑delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot0).length → Bool,
      ∫xi in parityOriginalActualFullQFrequencyCube434 L,
        ∑u∈Finset.Ioc 0 Ybox,
          ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
            d L E u signed band slot0 delta xi‖ *
          ((4*u+1).divisors.card:ℝ)
  have hLp : 0<L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hSourceL.1
  have hR : 0<R := by
    dsimp [R]
    exact div_pos (Real.rpow_pos_of_pos hLp _) (by positivity)
  have hM : 0≤M_H := by
    dsimp [M_H]
    apply integral_nonneg
    intro s
    positivity
  have hCoefficient : 0≤(R^H)⁻¹*M_H := by positivity
  have hSingle := parity_original_true_Ybox_single_slot_tau_le_allslots434_four
    d L E U V signed band slot L
  have hMassLe : SlotMass≤AllMass := by
    simpa only [SlotMass,AllMass,d,Ybox] using hSingle
  have hBudget := hSourceL.2 U V hU hV hUVhi E signed band
  have hHistory := parity_original_historical_single_slot_high_Psi_Mellin_Q_tau_bound434_four
    d L E hLp rfl band slot K J alpha beta signed Ybox 1 1
    (by norm_num) (by norm_num) hAlpha hBeta Psi hSmooth hSupport
    R hR H L
  have hEq := parity_original_true_Ybox_single_slot_high_hist_eq_capfree434_four
    d L E U V hLp hU.le hV.le band slot hSelected hOddC K J hK hJ
    alpha beta signed Psi hSmooth hSupport R L
  rw [hEq] at hHistory
  dsimp only at hHistory ⊢
  calc
    _ ≤ ((1:ℝ)*1*SlotMass)*((R^H)⁻¹*M_H) := by
      simpa only [SlotMass,R,M_H,d,Ybox,mul_assoc] using hHistory
    _ = ((R^H)⁻¹*M_H)*SlotMass := by ring
    _ ≤ ((R^H)⁻¹*M_H)*AllMass :=
      mul_le_mul_of_nonneg_left hMassLe hCoefficient
    _ ≤ (20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal) := by
      simpa only [AllMass,R,M_H,d,Ybox] using hBudget
end Green64Analytic.Parity
end
end
