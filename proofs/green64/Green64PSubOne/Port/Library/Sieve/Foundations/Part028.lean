module

public import Green64.Library.Sieve.Foundations.Part028
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part027

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part028` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 20000000
/-- The 4u+1 Type II carrier is odd: L ≥ 1 (so no P-group prime is 2)
and every actual Q-band prime is at least 4. Every reserved vStar and
every selected e is then odd, and so is every u whose ordinary part is. -/
def parityOriginalOddCarrier434Four (d : ℕ) (L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ (q : Fin (d+1)) (p : ℕ),
    p ∈ sourceOriginalQActualBands 20 d L q → p.Prime ∧ 4 ≤ p

/-- The actual depth satisfies the odd-carrier condition eventually. -/
theorem parity_eventually_odd_carrier434_four :
    ∀ᶠ L : ℝ in atTop,
      parityOriginalOddCarrier434Four (sourceOriginalLiteralDepth 20 L) L := by
  filter_upwards [source_original_literal_depth_properties_eventually 20 (by norm_num),
    eventually_ge_atTop (4 : ℝ)] with L hDepth hL
  refine ⟨by linarith,?_⟩
  intro q p hq
  let d := sourceOriginalLiteralDepth 20 L
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hscale : 20*Real.log L ≤ sourceOriginalQActualExponent 20 q.val*L :=
    b635_admissible_all_scales434 20 d q.val L (by norm_num) hLp.le hDepth.1 (by omega)
  have hs : sourceOriginalQActualExponent 20 q.val*L =
      sourceOriginalPGroupScale 20 L q.val :=
    source_original_Q_actual_scale_eq_P_scale 20 q.val L (by norm_num)
  have hRange := (source_original_Q_actual_prime_range 20 d L (by norm_num) q p hq).1
  have hlog : Real.exp (20*Real.log L) = L^20 := by
    simpa only [Nat.cast_ofNat, Real.exp_log hLp] using (Real.exp_nat_mul (Real.log L) 20)
  have hLower : L^20 ≤ (p:ℝ) := by
    calc
      L^20 = Real.exp (20*Real.log L) := hlog.symm
      _ ≤ Real.exp (sourceOriginalQActualExponent 20 q.val*L) := Real.exp_le_exp.mpr hscale
      _ = Real.exp (sourceOriginalPGroupScale 20 L q.val) := by rw [hs]
      _ ≤ (p:ℝ) := hRange
  have hFour : (4:ℝ) ≤ L^20 := by
    calc
      (4:ℝ) ≤ L := hL
      _ = L*1 := by ring
      _ ≤ L*L^19 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) hLp.le
      _ = L^20 := by ring
  exact ⟨source_original_Q_actual_prime 20 d L q p hq,
    by exact_mod_cast (hFour.trans hLower)⟩

/-- No P-group prime equals 2 once L ≥ 1. -/
theorem parity_odd_carrier_P_ne_two434_four {d : ℕ} {L : ℝ}
    (hC : parityOriginalOddCarrier434Four d L) :
    ∀ p ∈ Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L), p ≠ 2 := by
  intro p hp h2
  obtain ⟨g,-,hg⟩ := Finset.mem_biUnion.mp hp
  have hRange := (source_original_P_closed_range
    ((3/2:ℝ)*sourceOriginalPGroupScale 20 L g.val) p hg).1
  have hLow := source_original_P_all_actual_band_lower 20 L hC.1 g
  have h1 : (1:ℝ) ≤ L^(1/10:ℝ) := Real.one_le_rpow hC.1 (by norm_num)
  have hE : Real.exp 1 ≤ (p:ℝ) :=
    (Real.exp_le_exp.mpr (h1.trans hLow)).trans hRange
  have he := Real.exp_one_gt_d9
  rw [h2] at hE
  norm_num at hE
  linarith

/-- Every reserved vStar = p * (skipped Q product) is odd. -/
theorem parity_odd_carrier_vstar_odd434_four {d : ℕ} {L : ℝ}
    (hC : parityOriginalOddCarrier434Four d L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (vs : ℕ)
    (hvs : vs ∈ parityOriginalReservedCartesianVStarSupport434 d L band slot δ) :
    Odd vs := by
  unfold parityOriginalReservedCartesianVStarSupport434 at hvs
  obtain ⟨a,-,rfl⟩ := Finset.mem_image.mp hvs
  have hp := hC.2 band a.1.val a.1.property
  have hpOdd : Odd a.1.val := hp.1.odd_of_ne_two (by have := hp.2; omega)
  have hSkip : Odd (orderedSkipProduct a.2) := by
    unfold orderedSkipProduct
    apply Finset.prod_induction (p := Odd)
    · intro x y hx hy
      exact hx.mul hy
    · decide
    · intro i hi
      let q := (sourceSortedLabelEquiv 20 (sourceActualSortedScales 20 d L)
        band slot i.val).val.1
      have hq : (a.2 i).val ∈ sourceOriginalQActualBands 20 d L q := by
        exact (a.2 i).property
      have hqp := hC.2 q (a.2 i).val hq
      exact hqp.1.odd_of_ne_two (by have := hqp.2; omega)
  exact hpOdd.mul hSkip

/-- Every selected e is odd. -/
theorem parity_odd_carrier_e_odd434_four {d : ℕ} {L : ℝ}
    (hC : parityOriginalOddCarrier434Four d L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (e : ℕ)
    (he : e ∈ parityOriginalReservedCartesianESupport434 d L band slot δ) :
    Odd e := by
  refine parity_original_cartesian_selected_e_odd_of_prime_slots434
    (Q := sourceActualSortedQ 20 d L band slot) δ ?_ e he
  intro i q hq
  let qq := (sourceSortedLabelEquiv 20 (sourceActualSortedScales 20 d L)
    band slot i).val.1
  have hq' : q ∈ sourceOriginalQActualBands 20 d L qq := by exact hq
  exact hC.2 qq q hq'

/-- If 2 is not removed, an odd ordinary part forces an odd number. -/
theorem parity_odd_of_ordinary_part_odd434_four (P : Finset ℕ) (w : ℕ)
    (hw : w ≠ 0) (h2 : ∀ p ∈ P, p ≠ 2)
    (hodd : Odd (sourceOriginalOrdinaryPart P w)) : Odd w := by
  by_contra hEven
  have h2w : 2 ∣ w := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hEven)
  have hmem : 2 ∈ w.primeFactors \ P :=
    Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2w,hw⟩,
      fun h => h2 2 h rfl⟩
  have hfac : 0 < w.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hw h2w
  have hdvd : 2 ∣ sourceOriginalOrdinaryPart P w := by
    unfold sourceOriginalOrdinaryPart
    exact (dvd_pow_self 2 hfac.ne').trans
      (Finset.dvd_prod_of_mem (fun p => p^w.factorization p) hmem)
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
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
set_option maxHeartbeats 20000000
/-- Original Parity(4.10) UNGATED physical e,n,m coefficient:
its physical u=m*n-2, source u≤Y and reserved H0 support are
unmodified, but it treats an arbitrary e|u using v=u/e and
vStar=ordinary_P(v), not the P-free allocation shortcut.
It can therefore be nonzero for e containing P-group primes,
unlike the original allocated-e coefficient. -/
def parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (Y e n m : ℕ) : ℂ :=
  ∑ u ∈ Finset.Ioc 0 Y,
    if (0 < m ∧ 0 < n ∧ m*n=4*u+1 ∧ Odd u) then
      ∑vStar∈parityOriginalReservedCartesianVStarSupport434 d L band slot δ,
        parityOriginalHistoricalUngatedEVStarAtU434
          d L u signed band slot δ ξ rho e vStar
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
set_option maxHeartbeats 20000000
/-- Original selected-Q e and any genuine fixed n,m source:
NEW ungated 4.10 physical coefficient equals the ORIGINAL
P-free-gated B509 source one, on the nose. This is the main safe
interface to enlarge the NONNEGATIVE Cauchy square to an honest
ungated all-odd e domain BEFORE Gram, and then derive Parity(4.17)
without the artificial source-image subset in the old expansion. -/
theorem parity_original_historical_Pfree_e_Cauchy_physical_eq_ungated434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (Y e n m : ℕ)
    (he : 0<e)
    (hFree : ∀p∈Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L),
      ¬p∣e)
    (hC : parityOriginalOddCarrier434Four d L) (heOdd : Odd e) :
    parityOriginalHistoricalCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m =
    parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m := by
  unfold parityOriginalHistoricalCauchyPhysicalAtENM434Four
    parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
  apply Finset.sum_congr rfl
  intro u hu
  have huPos : 0<u := (Finset.mem_Ioc.mp hu).1
  by_cases hmn : 0 < m ∧ 0 < n ∧ m*n=4*u+1
  · by_cases hOdd : Odd u
    · have hmn' : 0 < m ∧ 0 < n ∧ m*n=4*u+1 ∧ Odd u :=
        ⟨hmn.1,hmn.2.1,hmn.2.2,hOdd⟩
      simp only [if_pos hmn,if_pos hmn']
      apply Finset.sum_congr rfl
      intro vs hvs
      exact parity_original_historical_Pfree_source_AV_eq_ungated434
        d L band slot δ ξ rho signed u e vs huPos he hFree
    · have hmn' : ¬(0 < m ∧ 0 < n ∧ m*n=4*u+1 ∧ Odd u) :=
        fun h => hOdd h.2.2.2
      simp only [if_pos hmn,if_neg hmn']
      apply Finset.sum_eq_zero
      intro vs hvs
      unfold parityOriginalIntrinsicUnwindowedEVStarAtU434
      have hne : e*vs≠sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) u := by
        intro h
        have hvsOdd := parity_odd_carrier_vstar_odd434_four hC band slot δ vs hvs
        have hOrdOdd : Odd (sourceOriginalOrdinaryPart
            (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) u) := by
          rw [← h]
          exact heOdd.mul hvsOdd
        exact hOdd (parity_odd_of_ordinary_part_odd434_four _ u huPos.ne'
          (parity_odd_carrier_P_ne_two434_four hC) hOrdOdd)
      simp only [if_neg hne]
  · have hmn' : ¬(0 < m ∧ 0 < n ∧ m*n=4*u+1 ∧ Odd u) :=
      fun h => hmn ⟨h.1,h.2.1,h.2.2.1⟩
    simp only [if_neg hmn,if_neg hmn']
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
set_option maxHeartbeats 21000000
/-- New corrected true historical h=-2 Cauchy bilinear amplitude
with original SELECTED-Q e coefficient only outside, but the
physical coefficient INSIDE is now the UNGATED natural a_v(u/e),
which is well-defined for arbitrary e|u, including e divisible
by original group P-primes. This is precisely the form needed
to enlarge the positive Cauchy square legitimately to all odd e
before seeking the FULL Parity(4.17) spectral correlation. -/
def parityOriginalHistoricalUngatedCauchyAtDelta434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) : ℂ :=
  ∑e∈parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ,
    ∑n∈J,
      (parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho e * β n) *
      (∑m∈K, α m *
        parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m)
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
set_option maxHeartbeats 21000000
/-- The original Parity(4.7) Cauchy amplitude is EXACTLY the
ungated natural e|u, vStar=ordinary_P(u/e) physical Cauchy
on every TRUE selected-Q e support: the old allocated gate
and natural a_v agree because the true original selected e is
P-free. No β, α, Fourier, H0 or ε data are changed.
This identity requires only source e positivity on the selected
support, not any *ungated* estimate as an assumption. -/
theorem parity_original_historical_selected_Cauchy_eq_ungated434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (Y : ℕ)
    (hePos : ∀e∈parityOriginalHistoricalCauchyActiveESupport434
      d L E band slot δ,0<e)
    (hC : parityOriginalOddCarrier434Four d L) :
    parityOriginalHistoricalCauchyAtDelta434Four
      d L E band slot δ ξ rho K J α β signed Y =
    parityOriginalHistoricalUngatedCauchyAtDelta434Four
      d L E band slot δ ξ rho K J α β signed Y := by
  rw [parity_original_historical_cauchy_e_window_restrict_exact434_four]
  unfold parityOriginalHistoricalUngatedCauchyAtDelta434Four
  apply Finset.sum_congr rfl
  intro e he
  have hFree := parity_original_historical_actual_selected_e_P_free434
    d L hL band slot δ e (Finset.mem_filter.mp he).1
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [parity_original_historical_Pfree_e_Cauchy_physical_eq_ungated434_four
    d L band slot δ ξ rho signed Y e n m (hePos e he) hFree hC
    (parity_odd_carrier_e_odd434_four hC band slot δ e (Finset.mem_filter.mp he).1)]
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
set_option maxHeartbeats 21000000
/-- ORIGINAL source Cauchy nonnegative square on the true selected
Q e,n pair, using the natural UNGATED Parity(4.10) a_v(u/e) coefficient.
This is equal to the old selected-e Cauchy quadratic form whenever
original e is Q-selected/P-free. -/
def parityOriginalHistoricalUngatedWeightedActiveSquare434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑e∈parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ,
    ∑n∈J, w e n * ‖∑m∈K, α m *
      parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m‖^2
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
set_option maxHeartbeats 21000000
/-- Corrected original Parity(4.10) NONNEGATIVE full odd-e/n square,
using the physically natural a_v(u/e), not the SOURCE-selected-Q
P-free shortcut. When e contains original group P primes, this
new square can include real terms missing from the previous
P-gated square. We do NOT assume any spectral/cancellation saving. -/
def parityOriginalHistoricalUngatedWeightedExtendedSquare434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑e∈Eenv,∑n∈Nenv,w e n * ‖∑m∈K,α m *
      parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m‖^2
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
set_option maxHeartbeats 21000000
/-- True original selected-Q P-free e source square is exactly the
new natural UNGATED a_v(v) Cauchy square on the historical e,n
support. The two squares must only be equated BEFORE any extension
of e into the full odd interval; for P-bad e they may differ.
All factorial B509 residuals and full h=-2 source signs survive. -/
theorem parity_original_historical_selected_gated_square_eq_ungated434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ)
    (hPos : ∀e∈parityOriginalHistoricalCauchyActiveESupport434
      d L E band slot δ,0<e)
    (hC : parityOriginalOddCarrier434Four d L) :
    parityOriginalHistoricalWeightedActiveCauchySquare434Four
      d L E band slot δ ξ rho K J α signed Y w =
    parityOriginalHistoricalUngatedWeightedActiveSquare434Four
      d L E band slot δ ξ rho K J α signed Y w := by
  unfold parityOriginalHistoricalWeightedActiveCauchySquare434Four
    parityOriginalHistoricalUngatedWeightedActiveSquare434Four
  apply Finset.sum_congr rfl
  intro e he
  have hPFree := parity_original_historical_actual_selected_e_P_free434
    d L hL band slot δ e (Finset.mem_filter.mp he).1
  apply Finset.sum_congr rfl
  intro n hn
  have hInner :
      (∑m∈K,α m*parityOriginalHistoricalCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m) =
      ∑m∈K,α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [parity_original_historical_Pfree_e_Cauchy_physical_eq_ungated434_four
      d L band slot δ ξ rho signed Y e n m (hPos e he) hPFree hC
      (parity_odd_carrier_e_odd434_four hC band slot δ e (Finset.mem_filter.mp he).1)]
  rw [hInner]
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
set_option maxHeartbeats 21000000
/-- The correct Parity(4.10) UNGATED nonnegative Cauchy square may be
extended from true sparse selected-Q source e,n to ANY finite
superset Eenv×Nenv, with no inequality asserted for complex
signed offdiagonal subsets. The proof is the actual positivity
of w(e,n)·||Σm α_m a_v(u/e)||². -/
theorem parity_original_historical_ungated_positive_carrier_enlarge434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ)
    (hEsub : parityOriginalHistoricalCauchyActiveESupport434
      d L E band slot δ ⊆ Eenv)
    (hNsub : J ⊆ Nenv)
    (hw : ∀e∈Eenv,∀n∈Nenv,0≤w e n) :
    parityOriginalHistoricalUngatedWeightedActiveSquare434Four
      d L E band slot δ ξ rho K J α signed Y w ≤
    parityOriginalHistoricalUngatedWeightedExtendedSquare434Four
      d L band slot δ ξ rho K Eenv Nenv α signed Y w := by
  let Q := parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ
  let A : ℕ×ℕ → ℝ := fun en => w en.1 en.2 *
    ‖∑m∈K,α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y en.1 en.2 m‖^2
  have hProd : Q.product J ⊆ Eenv.product Nenv := by
    intro p hp
    obtain ⟨he,hn⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨hEsub he,hNsub hn⟩
  have hPos : ∀p∈Eenv.product Nenv,0≤A p := by
    intro p hp
    obtain ⟨he,hn⟩ := Finset.mem_product.mp hp
    exact mul_nonneg (hw p.1 he p.2 hn) (sq_nonneg _)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hProd
    (fun en hen hnot => hPos en hen)
  unfold parityOriginalHistoricalUngatedWeightedActiveSquare434Four
    parityOriginalHistoricalUngatedWeightedExtendedSquare434Four
  change (∑e∈Q,∑n∈J,A (e,n)) ≤ ∑e∈Eenv,∑n∈Nenv,A (e,n)
  rw [←Finset.sum_product,←Finset.sum_product]
  exact hh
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
set_option maxHeartbeats 21000000
/-- **NEW ACTUALLY UNGATED SOURCE Parity(4.10) Cauchy bound**:
the original signed Q-allocated bilinear source is controlled by
a positive quadratic form whose physical inner coefficient is the
natural Parity a_v(u/e) for EVERY e divisor, not e*vStar=ordinary_P(u).
This removes a mathematical barrier to invoking the whole Parity(4.17)
prime-slot correlation after the pre-Gram domain enlargement.
The SOURCE original sparse selected-Q e Pfree equality is proven
and the extension is valid only because the square is nonnegative.
No bound for the NEW UNGATED offdiagonal is assumed. -/
theorem parity_original_historical_ungated_source_Cauchy_enlarge434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J Eenv Nenv : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ)
    (hPos : ∀e∈parityOriginalHistoricalCauchyActiveESupport434
      d L E band slot δ,0<e)
    (hOne : ∀e∈parityOriginalHistoricalCauchyActiveESupport434
      d L E band slot δ,∀n∈J,1≤w e n)
    (hEsub : parityOriginalHistoricalCauchyActiveESupport434
      d L E band slot δ ⊆ Eenv)
    (hNsub : J ⊆ Nenv)
    (hw : ∀e∈Eenv,∀n∈Nenv,0≤w e n)
    (hC : parityOriginalOddCarrier434Four d L) :
    ‖parityOriginalHistoricalCauchyAtDelta434Four
      d L E band slot δ ξ rho K J α β signed Y‖^2 ≤
    (∑e∈parityOriginalHistoricalCauchyActiveESupport434
      d L E band slot δ,∑n∈J,
      ‖parityOriginalHistoricalWindowAE434
        d L E band slot δ ξ rho e*β n‖^2) *
    parityOriginalHistoricalUngatedWeightedExtendedSquare434Four
      d L band slot δ ξ rho K Eenv Nenv α signed Y w := by
  have hOld := parity_original_historical_signed_weighted_active_Cauchy434_four
    d L E band slot δ ξ rho K J α β signed Y w hOne
  have hEq := parity_original_historical_selected_gated_square_eq_ungated434_four
    d L E hL band slot δ ξ rho K J α signed Y w hPos hC
  rw [hEq] at hOld
  have hSub := parity_original_historical_ungated_positive_carrier_enlarge434_four
    d L E band slot δ ξ rho K J Eenv Nenv α signed Y w
    hEsub hNsub hw
  have hMass : 0≤(∑e∈parityOriginalHistoricalCauchyActiveESupport434
      d L E band slot δ,∑n∈J,
      ‖parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho e*β n‖^2) := by
    apply Finset.sum_nonneg
    intro e he
    apply Finset.sum_nonneg
    intro n hn
    exact sq_nonneg _
  exact hOld.trans (mul_le_mul_of_nonneg_left hSub hMass)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 22000000
/-- The REAL original Parity(4.10) *UNGATED* positive Cauchy square,
with actual source moving η_e,L and fixed η_n, over the WHOLE
permitted odd-e and n intervals, not a P-prime-free artificially
restricted image:

  |B'_source|² ≤ (Σoriginal selected-Q e,n |a_e β_n|²) *
    Σ_{all odd e≤floor(2E),0≤n≤floor(3V)}
       η_e(e/E)η_n(n/V) · |Σ_m α_m a_v((mn-2)/e)|²,

where a_v(v) is the authentic original B509 reserved-prime
H0(v_*), v_*=ordinary_P(v), with both signed ε choices and W1.
The original source selected e was proved Pfree, so the old
allocated-e coefficient equals the ungated one *before* Cauchy.
The enlarged nonnegative form includes P-bad e terms correctly.

This fixes the source-to-Parity(4.17) mask problem left by the
previous P-gated full-odd source expansion. It does NOT yet bound
the NEW ungated positive diagonal or signed low-frequency 4.17,
so unconditional original TypeII(4.2) is NOT claimed. -/
theorem parity_eventually_original_real_410_ungated_full_odd_eta_Cauchy434_four :
    ∀ᶠ L : ℝ in atTop,8≤L ∧
      ∀ (hLw : 8≤L)
        (band : Fin (sourceOriginalLiteralDepth 20 L+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → ℝ)
        (E V rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (signed : Bool) (Y : ℕ),
      0<E → 0<V →
      (∀n∈J,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) →
      let Efull := parityOriginalHistoricalFullOddEEnvelope434 E
      let Nfull := parityOriginalHistoricalFullNEnvelope434 V
      let w := parityOriginalHistoricalDyadicEtaWeight434 L E V hLw
      ‖parityOriginalHistoricalCauchyAtDelta434Four
        (sourceOriginalLiteralDepth 20 L) L E band slot δ ξ rho
        K J α β signed Y‖^2 ≤
      (∑e∈parityOriginalHistoricalCauchyActiveESupport434
        (sourceOriginalLiteralDepth 20 L) L E band slot δ,
        ∑n∈J,‖parityOriginalHistoricalWindowAE434
          (sourceOriginalLiteralDepth 20 L) L E band slot δ ξ rho e*β n‖^2) *
      parityOriginalHistoricalUngatedWeightedExtendedSquare434Four
        (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho
        K Efull Nfull α signed Y w := by
  filter_upwards [parity_eventually_original_cartesian_selected_e_odd_unit434,
    eventually_ge_atTop (8:ℝ), parity_eventually_odd_carrier434_four] with L hOdd hL8 hC
  refine ⟨hL8,?_⟩
  intro hLw band slot δ ξ E V rho K J α β signed Y hE hV hnRange
  dsimp only
  have hActiveOdd : ∀e∈parityOriginalHistoricalCauchyActiveESupport434
       (sourceOriginalLiteralDepth 20 L) L E band slot δ,Odd e := by
    intro e he
    exact (hOdd.2 band slot δ e (Finset.mem_filter.mp he).1).1
  have hPositive : ∀e∈parityOriginalHistoricalCauchyActiveESupport434
       (sourceOriginalLiteralDepth 20 L) L E band slot δ,0<e := by
    intro e he
    exact (hActiveOdd e he).pos
  have hEsub := parity_original_historical_active_selected_e_sub_full_odd434
    (sourceOriginalLiteralDepth 20 L) L E hE.le band slot δ hActiveOdd
  have hNsub := parity_original_historical_actual_n_dyad_sub_full_envelope434
    V hV.le J hnRange
  have hOne : ∀e∈parityOriginalHistoricalCauchyActiveESupport434
       (sourceOriginalLiteralDepth 20 L) L E band slot δ,
       ∀n∈J,1≤parityOriginalHistoricalDyadicEtaWeight434 L E V hLw e n := by
    intro e he n hn
    exact parity_original_historical_dyadic_eta_weight_source_ge_one434
      L E V hLw hE hV e n (Finset.mem_filter.mp he).2
      (hnRange n hn).1 (hnRange n hn).2
  have hW : ∀e∈parityOriginalHistoricalFullOddEEnvelope434 E,
       ∀n∈parityOriginalHistoricalFullNEnvelope434 V,
         0≤parityOriginalHistoricalDyadicEtaWeight434 L E V hLw e n := by
    intro e he n hn
    exact (parity_original_historical_dyadic_eta_weight_polylog434
      L E V hLw e n).1
  exact parity_original_historical_ungated_source_Cauchy_enlarge434_four
    (sourceOriginalLiteralDepth 20 L) L E (by linarith)
    band slot δ ξ rho K J
    (parityOriginalHistoricalFullOddEEnvelope434 E)
    (parityOriginalHistoricalFullNEnvelope434 V)
    α β signed Y (parityOriginalHistoricalDyadicEtaWeight434 L E V hLw)
    hPositive hOne hEsub hNsub hW hC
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
set_option maxHeartbeats 26000000
/-- Native finite COMPLEX Gram at one genuine source (e,n), with
the correctly UNGATED a_v(u/e) physical source. This is the full
unrestricted odd e result, not the former artificially Pfree-e
offdiagonal. -/
theorem parity_original_historical_ungated_e_n_square_diag_offdiag434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y e n : ℕ) :
    (((‖∑ m ∈ K, α m * parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
       d L band slot δ ξ rho signed Y e n m‖^2 : ℝ):ℂ)) =
      ((∑ m ∈ K,
        ‖α m * parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m‖^2 : ℝ) : ℂ) +
      (∑ m ∈ K, ∑ mp ∈ K.erase m,
        (α m * parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m) *
        star (α mp * parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n mp)) := by
  let F : ℕ → ℂ := fun m =>
    α m * parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m
  calc
    _ = (∑ m ∈ K, ∑ mp ∈ K, F m * star (F mp)) :=
      parity_original_complex_cauchy_gram434 K F
    _ = (∑ m ∈ K, F m * star (F m)) +
          (∑ m ∈ K, ∑ mp ∈ K.erase m, F m * star (F mp)) := by
      calc
        _ = ∑ m ∈ K, (F m * star (F m) +
              ∑ mp ∈ K.erase m, F m * star (F mp)) := by
          apply Finset.sum_congr rfl
          intro m hm
          have hh := Finset.sum_erase_add K
            (fun mp => F m * star (F mp)) hm
          simpa only [add_comm] using hh.symm
        _ = _ := Finset.sum_add_distrib
    _ = ((∑ m ∈ K, ‖F m‖^2 : ℝ) : ℂ) +
          (∑ m ∈ K, ∑ mp ∈ K.erase m, F m * star (F mp)) := by
      rw [parity_original_complex_cauchy_gram_diagonal_norm434]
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
set_option maxHeartbeats 26000000
/-- Original full-odd-e Parity (4.10) NATURAL UNGATED positive
Cauchy square = true positive diagonal + COMPLEX signed offdiag,
with both original Q/P/B509 prime-slot sources and multiplicities.
This is proved *after* legally expanding the positive square to
include P-bad e, avoiding the previous false equivalence between a
strict complex subset and the full Parity(4.17) correlation. -/
def parityOriginalHistoricalUngatedWeightedExtendedDiagonal434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ e∈Eenv,
    ∑ n∈Nenv,w e n *
      ∑ m∈K,‖α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m‖^2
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
set_option maxHeartbeats 26000000
/-- Exact ORIGINAL smooth-weighted complex signed Parity (4.13)
OFFDIAGONAL, with η_e(e/E)η_n(n/V) outside the genuine m,m' pair.
Critically it is NOT assumed nonnegative, bounded by the raw
unweighted offdiagonal, or equal to the ungated physical source. -/
def parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ) : ℂ :=
  ∑ e∈Eenv,
    ∑ n∈Nenv,((w e n:ℝ):ℂ) *
      (∑ m∈K,∑ mp∈K.erase m,
        (α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m) *
        star (α mp*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n mp))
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
set_option maxHeartbeats 26000000
/-- TRUE original Parity(4.10) weighted Gram identity. The smooth
majorant weights are introduced on the positive Cauchy square BEFORE
splitting into m=m' diagonal and m≠m' complex offdiagonal.
Every source h=-2 signed H0 coefficient is kept exact, even for
weights >1. This prevents invalid signed-offdiagonal monotonicity. -/
theorem parity_original_historical_ungated_weighted_extended_square_diag_offdiag434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ) :
    ((parityOriginalHistoricalUngatedWeightedExtendedSquare434Four
      d L band slot δ ξ rho K Eenv Nenv α signed Y w:ℝ):ℂ) =
    ((parityOriginalHistoricalUngatedWeightedExtendedDiagonal434Four
      d L band slot δ ξ rho K Eenv Nenv α signed Y w:ℝ):ℂ) +
      parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
        d L band slot δ ξ rho K Eenv Nenv α signed Y w := by
  let Q := Eenv
  let F : ℕ → ℕ → ℕ → ℂ := fun e n m =>
    α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m
  have hOne (e n : ℕ) :
      ((‖∑m∈K,F e n m‖^2:ℝ):ℂ) =
      ((∑m∈K,‖F e n m‖^2:ℝ):ℂ) +
        ∑m∈K,∑mp∈K.erase m,F e n m*star (F e n mp) :=
    parity_original_historical_ungated_e_n_square_diag_offdiag434_four
      d L band slot δ ξ rho K α signed Y e n
  unfold parityOriginalHistoricalUngatedWeightedExtendedSquare434Four
    parityOriginalHistoricalUngatedWeightedExtendedDiagonal434Four
    parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
  change ((∑e∈Q,∑n∈Nenv,w e n*‖∑m∈K,F e n m‖^2:ℝ):ℂ) =
    ((∑e∈Q,∑n∈Nenv,w e n*(∑m∈K,‖F e n m‖^2):ℝ):ℂ) +
      (∑e∈Q,∑n∈Nenv,((w e n:ℝ):ℂ)*
        (∑m∈K,∑mp∈K.erase m,F e n m*star (F e n mp)))
  have hCastL : ((∑e∈Q,∑n∈Nenv,w e n*‖∑m∈K,F e n m‖^2:ℝ):ℂ) =
      ∑e∈Q,∑n∈Nenv,((w e n*‖∑m∈K,F e n m‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [Complex.ofReal_sum]
  have hCastD : ((∑e∈Q,∑n∈Nenv,w e n*(∑m∈K,‖F e n m‖^2):ℝ):ℂ) =
      ∑e∈Q,∑n∈Nenv,((w e n*(∑m∈K,‖F e n m‖^2):ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [Complex.ofReal_sum]
  rw [hCastL,hCastD]
  calc
    _ = ∑e∈Q,∑n∈Nenv,
      (((w e n*(∑m∈K,‖F e n m‖^2):ℝ):ℂ) +
        ((w e n:ℝ):ℂ)*(∑m∈K,∑mp∈K.erase m,F e n m*star (F e n mp))) := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro n hn
      calc
        ((w e n*‖∑m∈K,F e n m‖^2:ℝ):ℂ) =
          ((w e n:ℝ):ℂ)*((‖∑m∈K,F e n m‖^2:ℝ):ℂ) := by push_cast; rfl
        _ = ((w e n:ℝ):ℂ) *
          (((∑m∈K,‖F e n m‖^2:ℝ):ℂ) +
            (∑m∈K,∑mp∈K.erase m,F e n m*star (F e n mp))) := by
              rw [hOne e n]
        _ = (((w e n*(∑m∈K,‖F e n m‖^2):ℝ):ℂ) +
          ((w e n:ℝ):ℂ)*(∑m∈K,∑mp∈K.erase m,F e n m*star (F e n mp))) := by
            push_cast
            ring
    _ = _ := by simp_rw [Finset.sum_add_distrib]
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
/-- Native exact original h=-2 Cauchy coefficient with NATURAL
a_v(u/e) at arbitrary e|u, no Pfree-e restriction: its true
u=m*n-2 is a singleton source fibre with the original B509 H0. -/
theorem parity_original_historical_ungated_Cauchy_ENM_eq_fixed_EU434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (Y e n m : ℕ) :
    parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m =
    ∑ u ∈ parityOriginalHistoricalFixedMNUSupport434Four Y m n,
      parityOriginalHistoricalUngatedFixedEU434 d L band slot δ ξ rho signed e u := by
  unfold parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
    parityOriginalHistoricalFixedMNUSupport434Four
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases h : 0 < m ∧ 0 < n ∧ m*n=4*u+1 ∧ Odd u
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h]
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
theorem parity_original_historical_ungated_ENM_norm_sq_eq_U434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (Y e n m : ℕ) :
    ‖parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m‖^2 =
    ∑ u ∈ parityOriginalHistoricalFixedMNUSupport434Four Y m n,
      ‖parityOriginalHistoricalUngatedFixedEU434 d L band slot δ ξ rho signed e u‖^2 := by
  rw [parity_original_historical_ungated_Cauchy_ENM_eq_fixed_EU434_four]
  exact parity_original_complex_singleton_sum_norm_sq434 _ _
    (parity_original_historical_fixed_MN_source_u_card_le_one434_four Y m n)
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
set_option maxHeartbeats 23000000
/-- Genuine original Parity(4.10) positive diagonal for ANY odd-e
full Cauchy envelope, using the natural ungated a_v(u/e) source.
This includes e having a P-group prime factor, unlike the earlier
allocated-e positive diagonal. All original H0, W1, signs and
prime-power multiplicities remain physical. -/
def parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) : ℝ :=
  ∑e∈Eenv,∑n∈Nenv,∑m∈K,
    ‖α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m‖^2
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
set_option maxHeartbeats 23000000
/-- Exact original *UNGATED* Parity(4.11) diagonal upper bound over
arbitrary expanded finite e and n domains by the genuine shifted
τ(u)^3 τ(u+2) moment. The source H0 norm bound is now valid for
ALL e|u, not only original selected-Q P-free e.
No factor #e or #K and no unsupported spectral cancellation. -/
theorem parity_original_historical_ungated_extended_diagonal_finite_tau_moment434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (A C : ℝ)
    (hA : 0≤A) (hC : 0≤C)
    (hα : ∀m∈K,‖α m‖≤A)
    (hPhysical : ∀ e u : ℕ, 0<u → 0<e →
      ‖parityOriginalHistoricalUngatedFixedEU434 d L band slot δ ξ rho signed e u‖ ≤
        C*(u.divisors.card:ℝ)) :
    parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
      d L band slot δ ξ rho K Eenv Nenv α signed Y ≤
      A^2*C^2*(∑u∈Finset.Ioc 0 Y,
        (u.divisors.card:ℝ)^3*((4*u+1).divisors.card:ℝ)) := by
  let Q := Eenv
  let U := Finset.Ioc 0 Y
  let w : ℕ → ℝ := fun u => A^2*C^2*(u.divisors.card:ℝ)^2
  have hw (u : ℕ) (hu : u∈U) : 0≤w u := by
    dsimp [w]
    positivity
  have hEach (e n m : ℕ) (hm : m∈K) :
      ‖α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m‖^2 ≤
      ∑u∈parityOriginalHistoricalFixedMNUSupport434Four Y m n,
        if e∣u then w u else 0 := by
    rw [norm_mul, mul_pow]
    rw [parity_original_historical_ungated_ENM_norm_sq_eq_U434_four]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    have huPos : 0<u :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
    by_cases hdiv : e∣u
    · have hePos : 0<e := by
        rcases hdiv with ⟨t,ht⟩
        by_contra hn
        have he0 : e=0 := Nat.eq_zero_of_not_pos hn
        rw [he0,zero_mul] at ht
        omega
      have hv := hPhysical e u huPos hePos
      have hASq : ‖α m‖^2 ≤ A^2 :=
        (sq_le_sq₀ (norm_nonneg _) hA).mpr (hα m hm)
      have hCSq : ‖parityOriginalHistoricalUngatedFixedEU434
          d L band slot δ ξ rho signed e u‖^2 ≤
          (C*(u.divisors.card:ℝ))^2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Nat.cast_nonneg _))).mpr hv
      simp only [if_pos hdiv]
      calc
        _ ≤ A^2*(C*(u.divisors.card:ℝ))^2 :=
          mul_le_mul hASq hCSq (sq_nonneg _) (sq_nonneg _)
        _ = w u := by dsimp [w]; ring
    · have hz := parity_original_historical_ungated_fixedEU_zero_unless_divisor434
        d L band slot δ ξ rho signed e u hdiv
      simp [hz,hdiv]
  unfold parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
  change (∑ e∈Q,∑ n∈Nenv,∑ m∈K,
    ‖α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m‖^2) ≤ _
  calc
    _ ≤ ∑e∈Q,∑n∈Nenv,∑m∈K,
      ∑u∈parityOriginalHistoricalFixedMNUSupport434Four Y m n,
        if e∣u then w u else 0 := by
          apply Finset.sum_le_sum
          intro e he
          apply Finset.sum_le_sum
          intro n hn
          apply Finset.sum_le_sum
          intro m hm
          exact hEach e n m hm
    _ = ∑u∈U,∑e∈Q,
      ∑z∈parityOriginalShiftTwoPositivePairFibre434Four K Nenv u,
        if e∣u then (if Odd u then w u else 0) else 0 :=
      parity_original_historical_diagonal_ENM_u_reindex434_four Q K Nenv Y w
    _ ≤ ∑u∈U,((u.divisors.card:ℝ)*((4*u+1).divisors.card:ℝ))*
          (if Odd u then w u else 0) :=
      parity_original_historical_actual_e_and_pair_divisor_count434_four Q K Nenv Y
        (fun u => if Odd u then w u else 0)
        (fun u hu => by
          split_ifs
          · exact hw u hu
          · exact le_refl 0)
    _ ≤ ∑u∈U,((u.divisors.card:ℝ)*((4*u+1).divisors.card:ℝ))*w u := by
      apply Finset.sum_le_sum
      intro u hu
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      split_ifs
      · exact le_refl _
      · exact hw u hu
    _ = A^2*C^2*(∑u∈U,
      (u.divisors.card:ℝ)^3*((4*u+1).divisors.card:ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        dsimp [w]
        ring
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
set_option maxHeartbeats 23000000
/-- True ungated original Parity(4.10)--(4.11) full odd-e/n
positive diagonal is bounded for arbitrary e including all P-bad
e whose a_v(u/e) remains a valid natural prime-slot coefficient.
This comparison is real and NONNEGATIVE, never a signed subset. -/
theorem parity_original_historical_ungated_extended_diagonal_weight_le434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ) (C : ℝ)
    (hw : ∀e∈Eenv,∀n∈Nenv,w e n ≤ C) :
    parityOriginalHistoricalUngatedWeightedExtendedDiagonal434Four
      d L band slot δ ξ rho K Eenv Nenv α signed Y w ≤
    C*parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
      d L band slot δ ξ rho K Eenv Nenv α signed Y := by
  let F : ℕ → ℕ → ℝ := fun e n =>
    ∑m∈K,‖α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m‖^2
  have hF : ∀e n, 0≤F e n := by
    intro e n
    apply Finset.sum_nonneg
    intro m hm
    exact sq_nonneg _
  have hS : (∑e∈Eenv,∑n∈Nenv,w e n*F e n) ≤
      ∑e∈Eenv,∑n∈Nenv,C*F e n := by
    apply Finset.sum_le_sum
    intro e he
    apply Finset.sum_le_sum
    intro n hn
    exact mul_le_mul_of_nonneg_right (hw e he n hn) (hF e n)
  unfold parityOriginalHistoricalUngatedWeightedExtendedDiagonal434Four
    parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
  change (∑e∈Eenv,∑n∈Nenv,w e n*F e n) ≤
    C*(∑e∈Eenv,∑n∈Nenv,F e n)
  calc
    _ ≤ ∑e∈Eenv,∑n∈Nenv,C*F e n := hS
    _ = C*(∑e∈Eenv,∑n∈Nenv,F e n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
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
set_option maxHeartbeats 18000000
/-- ORIGINAL Parity(4.13) key arithmetical fact on the CORRECTED
UNGATED post-Cauchy domain: e is odd and m*n=e*v+2, so
  gcd(e,n)=1.
This does NOT need e to be prime, Q-selected or free of P-group
primes; the shift b=2 supplies the necessary coprimality.
It is the precise Euclidean input to recover the source k from
all legitimate ungated original (e,n,m,m') pairs. -/
theorem parity_original_historical_ungated_odd_e_coprime_shared_n434_four
    (e n m v : ℕ) (he : Odd e)
    (hMN : m*n=4*(e*v)+1) : e.Coprime n := by
  let g := Nat.gcd e n
  have hGE : g∣e := Nat.gcd_dvd_left e n
  have hGN : g∣n := Nat.gcd_dvd_right e n
  have hA : g∣m*n := dvd_mul_of_dvd_right hGN m
  have hB : g∣4*(e*v) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hGE v) 4
  have h1 : g∣1 := by
    have hD := Nat.dvd_sub hA hB
    have hEq : m*n-4*(e*v)=1 := by omega
    rwa [hEq] at hD
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp h1)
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
set_option maxHeartbeats 20000000
/-- EXACT ORIGINAL Parity (4.13) UNGATED arithmetic parametrization:
At both h=-2 physical endpoints, assume only odd e>0 and the
natural ungated factor identities
   m*n=e*v+2,   m'*n=e*v'+2.

Then e and n are automatically coprime. Thus e divides the
SIGNED integer m'-m, producing a UNIQUE integer k with
  m'-m=e*k,  v'-v=k*n,  m'*v+2*k=m*v'.

In particular, no artificial requirement that e be free of the
original P-group primes enters the genuine Cauchy offdiagonal
parametrization. This is the required first step toward the FULL
Parity(4.17) pair-domain equivalence from the honest ungated (4.10)
positive square. The original shared n and shift h=-2 are literal.
No Fourier or cancellation estimate is assumed. -/
theorem parity_original_historical_ungated_two_endpoint_signed_k_exists434_four
    (e n m mp v vp : ℕ) (he : Odd e) (hv : Odd v) (hvp : Odd vp)
    (hMN : m*n=4*(e*v)+1) (hMpN : mp*n=4*(e*vp)+1) :
    ∃k : ℤ,
      (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k) ∧
      (vp:ℤ)-(v:ℤ)=(2*k)*(n:ℤ) ∧
      (mp:ℤ)*(v:ℤ)+2*k=(m:ℤ)*(vp:ℤ) := by
  by_cases hne : m = mp
  · subst hne
    have hvv : v = vp := by
      have he0 : 0 < e := he.pos
      have h4' : e*v = e*vp := by omega
      exact Nat.eq_of_mul_eq_mul_left he0 h4'
    subst hvv
    exact ⟨0,by ring,by ring,by ring⟩
  · obtain ⟨k,-,hk,hvrel,hdet⟩ := parity_shift_two_original_forward_bilinear434_four
      e m mp n v vp he hv hvp hMN hMpN hne
    exact ⟨k,hk,hvrel,by linear_combination -hdet⟩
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
set_option maxHeartbeats 20000000
/-- The original signed canonical integer k is not zero when the
two genuine cofactor rows m,m' differ. This is now established on
the actual newly UNGATED source for all odd e, without a P-free
or selected-Q assumption, including physical shifted negative k. -/
theorem parity_original_historical_ungated_two_endpoint_nonzero_k434_four
    (e n m mp v vp : ℕ) (he : Odd e) (hv : Odd v) (hvp : Odd vp)
    (hne : m≠mp)
    (hMN : m*n=4*(e*v)+1) (hMpN : mp*n=4*(e*vp)+1) :
    ∃k : ℤ, k≠0 ∧
      (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k) ∧
      (vp:ℤ)-(v:ℤ)=(2*k)*(n:ℤ) ∧
      (mp:ℤ)*(v:ℤ)+2*k=(m:ℤ)*(vp:ℤ) := by
  obtain ⟨k,hk,hDet,hVp,hdet⟩ := parity_shift_two_original_forward_bilinear434_four
    e m mp n v vp he hv hvp hMN hMpN hne
  exact ⟨k,hk,hDet,hVp,by linear_combination -hdet⟩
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
set_option maxHeartbeats 22000000
/-- FORWARD ORIGINAL Parity (4.13)--(4.17) true source n-to-two-core
arithmetic under the CORRECTED ungated all-odd-e physical source.
If the real h=-2 endpoints have m*n=e*v+2,m'*n=e*v'+2,
cofactors m,m' free of original P-group primes, and m≠m', then
there is a nonzero signed k with m'-m=e*k and z=m'v,
z+2k=mv'. The two B633 ordinary-part divisor cores are EXACT:

 ordinary_P(z)=m'*ordinary_P(v),
 ordinary_P(z+2k)=m*ordinary_P(v').

This theorem DOES NOT require e to be P-group-prime-free; in
particular it covers the legitimate extra e terms included by
extending the new positive UNGATED Parity(4.10) square.
No source spectral saving or H0 coefficient support assumed. -/
theorem parity_original_historical_ungated_two_core_forward434_four
    (P : Finset ℕ) (e n m mp v vp : ℕ)
    (he : Odd e) (hne : m≠mp)
    (hm : 0 < m) (hmp : 0 < mp) (hv : 0 < v) (hvp : 0 < vp)
    (hMFree : ∀p∈P,¬p∣m) (hMpFree : ∀p∈P,¬p∣mp)
    (hMN : m*n=4*(e*v)+1) (hMpN : mp*n=4*(e*vp)+1)
    (hvOdd : Odd v) (hvpOdd : Odd vp) :
    ∃k : ℤ,
      k≠0 ∧ (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k) ∧
      ((mp*v:ℕ):ℤ)+2*k=(m*vp:ℕ) ∧
      sourceOriginalOrdinaryPart P (mp*v)=mp*sourceOriginalOrdinaryPart P v ∧
      sourceOriginalOrdinaryPart P (m*vp)=m*sourceOriginalOrdinaryPart P vp ∧
      mp ∈ (sourceOriginalOrdinaryPart P (mp*v)).divisors ∧
      m ∈ (sourceOriginalOrdinaryPart P (m*vp)).divisors := by
  obtain ⟨k,hk,hDet,hShiftV,hShift⟩ :=
    parity_original_historical_ungated_two_endpoint_nonzero_k434_four
      e n m mp v vp he hvOdd hvpOdd hne hMN hMpN
  have hOrdZ := parity_original_ordinary_part_mul_prime_free434
    P mp v hmp.ne' hv.ne' hMpFree
  have hOrdZp := parity_original_ordinary_part_mul_prime_free434
    P m vp hm.ne' hvp.ne' hMFree
  have hOrdZ0 : sourceOriginalOrdinaryPart P (mp*v)≠0 :=
    parity_original_ordinary_part_nonzero434 P (mp*v) (Nat.mul_ne_zero hmp.ne' hv.ne')
  have hOrdZp0 : sourceOriginalOrdinaryPart P (m*vp)≠0 :=
    parity_original_ordinary_part_nonzero434 P (m*vp) (Nat.mul_ne_zero hm.ne' hvp.ne')
  have hDivZ : mp∈(sourceOriginalOrdinaryPart P (mp*v)).divisors :=
    Nat.mem_divisors.mpr ⟨by rw [hOrdZ]; exact dvd_mul_right _ _,hOrdZ0⟩
  have hDivZp : m∈(sourceOriginalOrdinaryPart P (m*vp)).divisors :=
    Nat.mem_divisors.mpr ⟨by rw [hOrdZp]; exact dvd_mul_right _ _,hOrdZp0⟩
  have hShiftNat : ((mp*v:ℕ):ℤ)+2*k=(m*vp:ℕ) := by
    simpa only [Nat.cast_mul] using hShift
  exact ⟨k,hk,hDet,hShiftNat,hOrdZ,hOrdZp,hDivZ,hDivZp⟩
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
set_option maxHeartbeats 23000000
/-- True NEW ungated h=-2 Parity4.10 physical pair carrier at one
full-odd e, shared n, and cofactor m,m'. Both original positive
u=m*n-2 and u'=m'*n-2 lie in the actual u≤Y source range,
and e divides both, while the NATURAL a_v(v) reserved B509 source
prime-slot values ordinary_P(u/e),ordinary_P(u'/e) belong to the
actual original native H0 carrier. No e Pfree group restriction.
This is the physically correct finite support after expanding the
natural ungated Cauchy square, not the old source Q-allocation gate. -/
def parityOriginalHistoricalUngatedPhysicalValidN434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) : Prop :=
  let P := Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)
  let V := parityOriginalReservedCartesianVStarSupport434 d L band slot δ
  ∃u∈parityOriginalHistoricalFixedMNUSupport434Four Y m n,
    ∃up∈parityOriginalHistoricalFixedMNUSupport434Four Y mp n,
      e∣u ∧ e∣up ∧
      sourceOriginalOrdinaryPart P (u/e)∈V ∧
      sourceOriginalOrdinaryPart P (up/e)∈V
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
set_option maxHeartbeats 23000000
/-- A REAL original full-odd-e post-Cauchy source event in the
correct UNGATED carrier has positive natural v=u/e, v'=u'/e,
with exact original h=-2 endpoints m*n=e*v+2 and m'*n=e*v'+2.
No Pprime-free condition on e. The reserved original H0 arguments
vs=ordinary_P(v),vps=ordinary_P(v') are truly in their B509 slots.
This is the exact source hypothesis needed for Parity4.13 signed k and
the original B633 two prime-slot convolution at z=m'v. -/
theorem parity_original_historical_ungated_physical_valid_n_real_endpoints434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) (he : 0 < e)
    (hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n) :
    ∃v vp vs vps : ℕ,
      0 < v ∧ 0 < vp ∧
      m*n=4*(e*v)+1 ∧ mp*n=4*(e*vp)+1 ∧
      vs=sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) v ∧
      vps=sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) vp ∧
      vs∈parityOriginalReservedCartesianVStarSupport434 d L band slot δ ∧
      vps∈parityOriginalReservedCartesianVStarSupport434 d L band slot δ ∧
      Odd v ∧ Odd vp := by
  obtain ⟨u,hu,up,hup,hDiv,hDivp,hVS,hVPS⟩ := hValid
  let P := Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)
  let v := u/e
  let vp := up/e
  let vs := sourceOriginalOrdinaryPart P v
  let vps := sourceOriginalOrdinaryPart P vp
  have huPos : 0 < u := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
  have hupPos : 0 < up := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hup).1).1
  have hMN0 : m*n=4*u+1 := (Finset.mem_filter.mp hu).2.2.2.1
  have hMpN0 : mp*n=4*up+1 := (Finset.mem_filter.mp hup).2.2.2.1
  have huOdd : Odd u := (Finset.mem_filter.mp hu).2.2.2.2
  have hupOdd : Odd up := (Finset.mem_filter.mp hup).2.2.2.2
  have hUEq : u=e*v := by
    dsimp [v]
    exact (Nat.mul_div_cancel_left' hDiv).symm
  have hUPEq : up=e*vp := by
    dsimp [vp]
    exact (Nat.mul_div_cancel_left' hDivp).symm
  have hv : 0 < v := by
    have hh := huPos
    rw [hUEq] at hh
    exact Nat.pos_of_mul_pos_left hh
  have hvp : 0 < vp := by
    have hh := hupPos
    rw [hUPEq] at hh
    exact Nat.pos_of_mul_pos_left hh
  have hMN : m*n=4*(e*v)+1 := by rw [hMN0,hUEq]
  have hMpN : mp*n=4*(e*vp)+1 := by rw [hMpN0,hUPEq]
  have hEV : Odd (e*v) := by rw [← hUEq]; exact huOdd
  have hEVp : Odd (e*vp) := by rw [← hUPEq]; exact hupOdd
  exact ⟨v,vp,vs,vps,hv,hvp,hMN,hMpN,rfl,rfl,hVS,hVPS,
    Nat.Odd.of_mul_right hEV,Nat.Odd.of_mul_right hEVp⟩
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
set_option maxHeartbeats 23000000
/-- The true CORRECTED natural ungated original Cauchy (4.10)
physical source two-endpoint event has EXACT canonical nonzero
signed Parity (4.13) k=(m'-m)/e, with actual z=m'(mn-2)/e>0,
positive z+2k=m*(m'n-2)/e, both original B509 vStars, and
NO requirement that e have no original P-group factors.
This bridges the newly source-correct Cauchy event to the real
unrestricted Parity(4.17) pair arithmetic, without yet asserting
the low-frequency analytic correlation saving. -/
theorem parity_original_historical_ungated_physical_valid_k_z434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) (he : Odd e) (hne : m≠mp)
    (hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n) :
    let k := parityOriginalHistoricalOffdiagK434Four e m mp
    let z := parityOriginalHistoricalCanonicalZ434Four e m mp n
    let zp := ((z:ℤ)+2*k).toNat
    k≠0 ∧ 0 < z ∧ 0 < zp ∧
      (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k) ∧
      (z:ℤ)+2*k=(zp:ℤ) := by
  dsimp only
  obtain ⟨v,vp,vs,vps,hv,hvp,hMN,hMpN,hvs,hvps,hS,hSp,hvOdd,hvpOdd⟩ :=
    parity_original_historical_ungated_physical_valid_n_real_endpoints434_four
      d L band slot δ Y e m mp n he.pos hValid
  have hK := parity_original_historical_ungated_two_endpoint_nonzero_k434_four
    e n m mp v vp he hvOdd hvpOdd hne hMN hMpN
  obtain ⟨k,hk,hDet,hVShift,hShift⟩ := hK
  have hKCan := parity_original_historical_physical_k_eq_quotient434_four
    e m mp he.pos k hDet
  have hU : m*n-1=(4*e)*v := by rw [hMN]; ring_nf; omega
  have hV : parityOriginalHistoricalCanonicalV434Four e m n=v := by
    unfold parityOriginalHistoricalCanonicalV434Four
    rw [hU]
    exact Nat.mul_div_cancel_left v (by have := he.pos; omega)
  have hz : parityOriginalHistoricalCanonicalZ434Four e m mp n=mp*v := by
    unfold parityOriginalHistoricalCanonicalZ434Four
    rw [hV]
  have hmppos : 0 < mp := by
    obtain ⟨u,hu,up,hup,hdiv,hdivp,hvs,hvps⟩ := hValid
    exact (Finset.mem_filter.mp hup).2.1
  have hmpos : 0 < m := by
    obtain ⟨u,hu,up,hup,hdiv,hdivp,hvs,hvps⟩ := hValid
    exact (Finset.mem_filter.mp hu).2.1
  have hzpos : 0 < parityOriginalHistoricalCanonicalZ434Four e m mp n := by
    rw [hz]
    exact Nat.mul_pos hmppos hv
  have hzp : ((parityOriginalHistoricalCanonicalZ434Four e m mp n:ℤ)+
      2*parityOriginalHistoricalOffdiagK434Four e m mp).toNat=m*vp := by
    rw [hz,hKCan]
    have hh : ((mp*v:ℕ):ℤ)+2*k=((m*vp:ℕ):ℤ) := by
      simpa only [Nat.cast_mul] using hShift
    have hhToNat := congrArg Int.toNat hh
    simpa only [← Nat.cast_mul,Int.toNat_natCast] using hhToNat
  have hzpPos : 0 < ((parityOriginalHistoricalCanonicalZ434Four e m mp n:ℤ)+
      2*parityOriginalHistoricalOffdiagK434Four e m mp).toNat := by
    rw [hzp]
    exact Nat.mul_pos hmpos hvp
  refine ⟨?_,hzpos,hzpPos,?_,?_⟩
  · rw [hKCan]
    exact hk
  · rw [hKCan]
    exact hDet
  · calc
      (parityOriginalHistoricalCanonicalZ434Four e m mp n:ℤ)+
          2*parityOriginalHistoricalOffdiagK434Four e m mp =
          ((mp*v:ℕ):ℤ)+2*k := by rw [hz,hKCan]
      _ = ((m*vp:ℕ):ℤ) := by simpa only [Nat.cast_mul] using hShift
      _ = (((parityOriginalHistoricalCanonicalZ434Four e m mp n:ℤ)+
          2*parityOriginalHistoricalOffdiagK434Four e m mp).toNat:ℤ) :=
            (congrArg (fun t:ℕ => (t:ℤ)) hzp).symm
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
set_option maxHeartbeats 22000000
/-- A populated true h=-2 endpoint (u=m*n-2), e|u and
vStar=ordinary_P(u/e) present in ACTUAL original B509 carrier,
collapses the FULL natural ungated Cauchy e,n,m physical sum into
that literal original 4.7 signed a_v(v), with v=u/e.
Unlike old e*vStar source gate this remains valid even when e
contains a group P prime. -/
theorem parity_original_historical_ungated_Cauchy_ENM_eq_physical_AV434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (Y e n m u : ℕ)
    (hu : u∈parityOriginalHistoricalFixedMNUSupport434Four Y m n)
    (hDiv : e∣u)
    (hVS : sourceOriginalOrdinaryPart
      (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (u/e) ∈
      parityOriginalReservedCartesianVStarSupport434 d L band slot δ) :
    parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m =
    parityOriginalIntrinsicSignedAV434
      d L band slot δ ξ 0 rho signed
      (sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (u/e)) (u/e) := by
  let S := parityOriginalHistoricalFixedMNUSupport434Four Y m n
  have hCard := parity_original_historical_fixed_MN_source_u_card_le_one434_four Y m n
  have hUnique := Finset.card_le_one.mp hCard
  have hSingle : S={u} := by
    ext u'
    constructor
    · intro hu'
      exact Finset.mem_singleton.mpr (hUnique u' hu' u hu)
    · intro hu'
      have hh := Finset.mem_singleton.mp hu'
      subst u'
      exact hu
  rw [parity_original_historical_ungated_Cauchy_ENM_eq_fixed_EU434_four]
  change (∑u'∈S,parityOriginalHistoricalUngatedFixedEU434
    d L band slot δ ξ rho signed e u') = _
  rw [hSingle]
  simp only [Finset.sum_singleton]
  exact parity_original_historical_ungated_fixedEU_eq_physical_AV434
    d L band slot δ ξ rho signed e u hDiv hVS
end Green64Analytic.Parity
end
end
