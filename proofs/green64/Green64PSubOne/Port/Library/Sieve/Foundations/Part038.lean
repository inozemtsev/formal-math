module

public import Green64.Library.Sieve.Foundations.Part038
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part037

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part038` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 6500000
/-- TRUE original full-odd e and actual cofactor m finite k support,
formed by taking the UNION rather than by inserting an arbitrary
new cutoff on the signed k values. -/
def parityOriginalHistoricalFullOddOriginalKUnion434Four
    (E : ℝ) (K : Finset ℕ) : Finset ℤ :=
  (parityOriginalHistoricalFullOddEEnvelope434 E).biUnion fun e =>
    K.biUnion fun m => parityOriginalHistoricalNonzeroKSupport434Four e m K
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
set_option maxHeartbeats 6500000
/-- Original, only physically populated, ηeηn NONZERO dyadic z
support, union over actual full odd e/m/k. No missed or repeated
physical source cell and no hard mask on the real smooth weights. -/
def parityOriginalHistoricalFullOddOriginalZUnion434Four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) : Finset ℕ :=
  (parityOriginalHistoricalFullOddEEnvelope434 E).biUnion fun e =>
    K.biUnion fun m =>
      (parityOriginalHistoricalNonzeroKSupport434Four e m K).biUnion fun k =>
        parityOriginalHistoricalUngatedFullOddNonzeroWeightZCells434Four
          d L E V hL band slot δ Y e m K
          (parityOriginalHistoricalFullNEnvelope434 V) k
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
set_option maxHeartbeats 5200000
/-- Actual original all-odd-e h=-2 physical TWO-ENDPOINT B509
m'×n source, for any signed complex coefficient W, is exactly its
COMPLETE true SMOOTH dyadic psi partition over 2^j. The source
carrier includes repeated n,m' with their correct multiplicities;
there is no fake per-χ vanishing or complex-subsum norm inequality.
It is NOT the invalid identification with one sharp binary-Z cell.
The real z-range hypotheses are needed ONLY at genuinely nonzero
source W atoms; zero weights are retained and do not create a fake
new support condition. They must be discharged from original SOURCE
geometry before original Type II can use this interface. -/
theorem parity_original_true_physical_full_smooth_dyadic_reindex434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) (N : ℕ)
    (W : (ℕ×ℕ) → ℂ)
    (hZrange : ∀q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k, W q ≠ 0 →
      (2:ℝ)≤(parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ) ∧
      (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)≤(2:ℝ)^(N+1)) :
    (∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k, W q) =
    ∑j∈Finset.range (N+1),
      ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot δ Y e m K J k,
        parityOriginalHistoricalDyadicSmoothPsi434
          ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(2:ℝ)^j) * W q := by
  classical
  let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
    d L band slot δ Y e m K J k
  let zz : (ℕ×ℕ) → ℝ := fun q =>
    (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)
  calc
    _ = ∑q∈S,
        (∑j∈Finset.range (N+1),
          parityOriginalHistoricalDyadicSmoothPsi434 (zz q/(2:ℝ)^j))*W q := by
          apply Finset.sum_congr rfl
          intro q hq
          by_cases hW : W q = 0
          · simp [hW]
          · have hr := hZrange q hq hW
            rw [parity_original_true_complex_smooth_dyadic_partition_one434
              (zz q) N hr.1 hr.2]
            ring
    _ = ∑q∈S,∑j∈Finset.range (N+1),
          parityOriginalHistoricalDyadicSmoothPsi434 (zz q/(2:ℝ)^j)*W q := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.sum_mul]
    _ = _ := Finset.sum_comm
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
set_option maxHeartbeats 5000000
/-- ORIGINAL Parity(2.6) complete character mask is exactly ONE on
actual populated post-Cauchy full-odd B509 source when the two
ORIGINAL fine b629 cofactors are nonzero. It is NOT assumed and
it is not asserted for individual χ. The physical h=-2 equations
derive the same signed k used by the true modulus 2|k|, while
roughness and cofactor oddness come from the actual fine α.
No P-free e condition is required after positive Cauchy enlargement. -/
theorem parity_eventually_original_actual_fine_physical_full_projector_one434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l uFine : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (delta : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (Y e m mp n : ℕ),
      Odd e → m≠mp →
      parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot delta Y e m mp n →
      parityOriginalHistoricalOffdiagK434Four e m mp=k →
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l uFine)
      alpha m≠0 → alpha mp≠0 →
      (∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
        parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
        chi (mp:ZMod (2*(8*k).natAbs)) *
        star (chi (m:ZMod (2*(8*k).natAbs))))=1 := by
  filter_upwards [parity_eventually_actual_fine_bilinear_fourier_mask_one434_four
    S beta gamma Ck hS hbeta hgamma] with L hFine
  refine ⟨hFine.1,?_⟩
  intro prime l uFine hl hlow K k hk hkBound d band slot delta
    Y e m mp n he hNe hValid hK alpha hα hαp
  obtain ⟨u,hu,up,hup,hDiv,hDivp,hVS,hVPS⟩ := hValid
  have hm : m*n=4*u+1 := (Finset.mem_filter.mp hu).2.2.2.1
  have hmp : mp*n=4*up+1 := (Finset.mem_filter.mp hup).2.2.2.1
  have huOdd : Odd u := (Finset.mem_filter.mp hu).2.2.2.2
  have hupOdd : Odd up := (Finset.mem_filter.mp hup).2.2.2.2
  have h1 : m*n=4*(e*(u/e))+1 := by rw [Nat.mul_div_cancel_left' hDiv]; exact hm
  have h2 : mp*n=4*(e*(up/e))+1 := by rw [Nat.mul_div_cancel_left' hDivp]; exact hmp
  have hvOdd : Odd (u/e) :=
    Nat.Odd.of_mul_right (by rw [Nat.mul_div_cancel_left' hDiv]; exact huOdd)
  have hvpOdd : Odd (up/e) :=
    Nat.Odd.of_mul_right (by rw [Nat.mul_div_cancel_left' hDivp]; exact hupOdd)
  obtain ⟨k0,hk0,hDet,hV,h2Det,hMask⟩ := hFine.2
    prime l uFine hl hlow K m mp n e (u/e) (up/e)
    hα hαp he hvOdd hvpOdd h1 h2 hNe
  have hkCan : parityOriginalHistoricalOffdiagK434Four e m mp = k0 :=
    parity_original_historical_physical_k_eq_quotient434_four e m mp he.pos k0 hDet
  have hkeq : k0=k := hkCan.symm.trans hK
  have hMask0 := (hMask (by rw [hkeq]; exact hkBound)).2
  rw [hkeq] at hMask0
  exact hMask0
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
set_option maxHeartbeats 3900000
/-- SOURCE-TRUE physically nonzero signed k support, NOT the too-wide
union of all quotient k from full odd e<=2E. Every k in this support
has an actual Q/P-B509 two-endpoint n,m' witness with nonzero original
eta_e(e/E)*eta_n(n/V). Empty and zero-weight cells are removed only
at the full source level, before Fourier truncation. -/
def parityOriginalHistoricalFullOddSmoothedKUnion434Four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) : Finset ℤ :=
  (parityOriginalHistoricalFullOddEEnvelope434 E).biUnion fun e =>
    K.biUnion fun m =>
      (parityOriginalHistoricalNonzeroKSupport434Four e m K).filter fun k =>
        (parityOriginalHistoricalUngatedFullOddNonzeroWeightZCells434Four
          d L E V hL band slot δ Y e m K
          (parityOriginalHistoricalFullNEnvelope434 V) k).Nonempty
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
set_option maxHeartbeats 3900000
/-- The true nonzero-weight k index set is a subset of the original
literal quotient union. No signed-complex reduction follows from
this inclusion alone; zero extension is proved separately. -/
theorem parity_original_full_odd_smoothed_k_sub_raw434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) :
    parityOriginalHistoricalFullOddSmoothedKUnion434Four
      d L E V hL band slot δ Y K ⊆
      parityOriginalHistoricalFullOddOriginalKUnion434Four E K := by
  intro k hk
  have hmem := hk
  unfold parityOriginalHistoricalFullOddSmoothedKUnion434Four at hmem
  obtain ⟨e,he,hrest⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨m,hm,hk0⟩ := Finset.mem_biUnion.mp hrest
  have hkRaw := (Finset.mem_filter.mp hk0).1
  exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_biUnion.mpr ⟨m,hm,hkRaw⟩⟩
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
set_option maxHeartbeats 3900000
/-- Real original full-odd Cauchy source, with e carrying arbitrary
P-group divisors, forces every NONZERO-WEIGHT signed k to satisfy
k ≠ 0 and |k| ≤ ceil(L^(K0+89)). In particular the unrestricted
full KUnion cannot replace this predicate (e as small as 1 causes
spurious huge zero-weight k). -/
theorem parity_original_full_odd_smoothed_k_genuine_polylog434_four
    (d : ℕ) (L U E V K0 : ℝ) (hL : 8≤L) (hU : 0<U)
    (hE : E=U*L^(-K0))
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ)
    (hDyad : ∀mp∈K,U≤(mp:ℝ) ∧ (mp:ℝ)<2*U)
    (k : ℤ)
    (hk : k∈parityOriginalHistoricalFullOddSmoothedKUnion434Four
      d L E V hL band slot δ Y K) :
    k≠0 ∧ (k.natAbs:ℝ)<L^(K0+89) ∧
      k.natAbs≤Nat.ceil (L^(K0+89)) := by
  have hmem := hk
  unfold parityOriginalHistoricalFullOddSmoothedKUnion434Four at hmem
  obtain ⟨e,he,hrest⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨mm,hmm,hk0⟩ := Finset.mem_biUnion.mp hrest
  have heOdd : Odd e := (Finset.mem_filter.mp he).2
  have hkNe : k≠0 := (Finset.mem_filter.mp
    (Finset.mem_filter.mp hk0).1).2
  have hSel := (Finset.mem_filter.mp hk0).2
  obtain ⟨Z,hZ⟩ := hSel
  have hShort := parity_original_historical_ungated_full_odd_selected_Z_k_short434_four
    d L U E V K0 hL band slot δ Y e mm K
    (parityOriginalHistoricalFullNEnvelope434 V) k Z
    heOdd hU hE hmm hDyad hZ
  exact ⟨hkNe,hShort.1,hShort.2⟩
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
set_option maxHeartbeats 4900000
/-- The original physically nonzero B509 dyadic-height union
consists ONLY of actual powers of two. This is essential when
feeding the full smooth ψ-neighbor set into the k/Z saving; the
source Z union is not an arbitrary set of raw integers. -/
theorem parity_original_full_odd_actual_Z_union_canonical434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (Z : ℕ)
    (hZ : Z∈parityOriginalHistoricalFullOddOriginalZUnion434Four
      d L E V hL band slot δ Y K) :
    parityOriginalHistoricalActualZDyadicScale434 Z=Z := by
  have hz0 := hZ
  unfold parityOriginalHistoricalFullOddOriginalZUnion434Four at hz0
  obtain ⟨e,he,hrest⟩ := Finset.mem_biUnion.mp hz0
  obtain ⟨m,hm,hrest⟩ := Finset.mem_biUnion.mp hrest
  obtain ⟨k,hk,hcell⟩ := Finset.mem_biUnion.mp hrest
  obtain ⟨q,hq,hscale⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hcell).1
  rw [←hscale]
  dsimp [parityOriginalHistoricalPhysicalZScaleOfEvent434Four]
  exact parity_original_historical_dyadic_scale_idempotent434
    (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2)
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
set_option maxHeartbeats 4900000
/-- Consequently the exact smooth ψ neighbor envelope of the
actual original Z union is just the union of that source set with
its immediately preceding half-dyads, not another copy of every
physical z or invented independent dyadic scale. -/
theorem parity_original_full_odd_actual_Z_union_smooth_neighbor_exact434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) :
    let ZG := parityOriginalHistoricalFullOddOriginalZUnion434Four
      d L E V hL band slot δ Y K
    parityOriginalActualSmoothPsiNeighborZEnvelope434 ZG =
      ZG ∪ ZG.image (fun Z => Z/2) := by
  classical
  intro ZG
  have hImage : ZG.image parityOriginalHistoricalActualZDyadicScale434=ZG := by
    ext Z
    constructor
    · intro hh
      obtain ⟨z,hz,hval⟩ := Finset.mem_image.mp hh
      have hid : parityOriginalHistoricalActualZDyadicScale434 z=z :=
        parity_original_full_odd_actual_Z_union_canonical434_four
          d L E V hL band slot δ Y K z hz
      rw [hid] at hval
      exact hval ▸ hz
    · intro hz
      exact Finset.mem_image.mpr
        ⟨Z,hz,(parity_original_full_odd_actual_Z_union_canonical434_four
          d L E V hL band slot δ Y K Z hz)⟩
  unfold parityOriginalActualSmoothPsiNeighborZEnvelope434
  rw [hImage]
  have hHalf : ZG.image (fun z => parityOriginalHistoricalActualZDyadicScale434 z / 2) =
      ZG.image (fun z => z / 2) := by
    apply Finset.image_congr
    intro z hz
    change parityOriginalHistoricalActualZDyadicScale434 z / 2 = z / 2
    rw [parity_original_full_odd_actual_Z_union_canonical434_four
      d L E V hL band slot δ Y K z hz]
  rw [hHalf]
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
set_option maxHeartbeats 2500000
/-- EXACT original full all-odd, *unfiltered* physical B' e,m',n
source fibre for a fixed real source (m,k). Both endpoints retain
literal Q/P/B509 physical support, e/n envelopes, no Pfree e gate,
and every natural multiplicity. This is stronger in index scope than
the pre-existing eta-active fibre identity and is an equality of
SIGNED COMPLEX sums for arbitrary W, not a norm comparison. -/
theorem parity_original_full_psi_unfiltered_fixed_mk_source_fibre_exact434_four
    (d : ℕ) (L E V : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y m : ℕ) (K : Finset ℕ) (k : ℤ)
    (W : ℕ → ℕ → ℕ → ℂ) :
    (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
      ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot delta Y e m K
        (parityOriginalHistoricalFullNEnvelope434 V) k,
      W e q.1 q.2) =
    ∑q∈parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot delta Y m K k,
      W q.1 q.2.1 q.2.2 := by
  classical
  simp [parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four,
    parityOriginalHistoricalKPrimeFibre434Four,
    parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four,
    Finset.sum_filter, Finset.sum_product,
    and_assoc, and_left_comm, and_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro mp hmp
  by_cases hk : parityOriginalHistoricalOffdiagK434Four e m mp = k
  · simp [hk]
  · simp [hk]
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
set_option maxHeartbeats 2500000
/-- The REAL physical source also reindexes injectively to Parity's
positive Sigma (z,m',m), with full unfiltered odd e source and
no artificial η-gate, preserving arbitrary original signed atoms.
The inverse uses original shifted determinant uniqueness, not a
fibre-counting bound. -/
theorem parity_original_full_psi_unfiltered_fixed_mk_sigma_image_exact434_four
    (d : ℕ) (L E V : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y m : ℕ) (K : Finset ℕ) (k : ℤ) (hk : k≠0)
    (W : (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ) :
    (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
      ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot delta Y e m K
        (parityOriginalHistoricalFullNEnvelope434 V) k,
      W (parityOriginalHistoricalUngatedSourceToSigma434Four m (e,q))) =
    ∑i∈(parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot delta Y m K k).image
        (parityOriginalHistoricalUngatedSourceToSigma434Four m), W i := by
  have hIndex := parity_original_full_psi_unfiltered_fixed_mk_source_fibre_exact434_four
    d L E V band slot delta Y m K k
    (fun e mp n => W (parityOriginalHistoricalUngatedSourceToSigma434Four m (e,(mp,n))))
  exact hIndex.trans (parity_original_ungated_actual_fixed_m_k_sigma_signed_reindex434_four
    d L E V band slot delta Y m K k hk W)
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
set_option maxHeartbeats 3600000
/-- On ANY genuine original full-odd e,m',n B509 physical event,
the actual nonzero signed k belongs to the literal quotient k-support.
No eta filter, P-free-e restriction or new support hypothesis is
inserted. -/
theorem parity_original_full_psi_unfiltered_event_in_k_support434_four
    (d : ℕ) (L E V : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K : Finset ℕ) (k : ℤ) (hk : k≠0)
    (q : ℕ×ℕ)
    (hq : q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot delta Y e m K
      (parityOriginalHistoricalFullNEnvelope434 V) k) :
    k∈parityOriginalHistoricalNonzeroKSupport434Four e m K := by
  have hb := (Finset.mem_filter.mp hq).1
  have hprod := Finset.mem_product.mp hb
  have hmp := Finset.mem_filter.mp hprod.1
  have himage : k∈parityOriginalHistoricalKSupport434Four e m K := by
    apply Finset.mem_image.mpr
    exact ⟨q.1,hmp.1,hmp.2⟩
  exact Finset.mem_filter.mpr ⟨himage,hk⟩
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
set_option maxHeartbeats 3600000
/-- Redundant original k gate on full unfiltered physical events.
The statement is a finite complex equality and holds for arbitrary
coefficients W; it is NOT norm monotonicity of complex subsums. -/
theorem parity_original_full_psi_unfiltered_k_gate_redundant434_four
    (d : ℕ) (L E V : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K : Finset ℕ) (k : ℤ) (hk : k≠0)
    (W : (ℕ×ℕ) → ℂ) :
    (if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
      ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot delta Y e m K
        (parityOriginalHistoricalFullNEnvelope434 V) k, W q
     else 0) =
    ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot delta Y e m K
      (parityOriginalHistoricalFullNEnvelope434 V) k, W q := by
  classical
  by_cases hmem : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K
  · simp [hmem]
  · have hz : (∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot delta Y e m K
        (parityOriginalHistoricalFullNEnvelope434 V) k, W q)=0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact False.elim (hmem (parity_original_full_psi_unfiltered_event_in_k_support434_four
        d L E V band slot delta Y e m K k hk q hq))
    simp only [hmem,ite_false,hz]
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
set_option maxHeartbeats 3600000
/-- COMPLETE unfiltered physical original B509 global k,Z,e,m,m',n
complex source outer equals the genuine Parity Sigma image sum with no
SOURCE overcounting or ghost assumption. The (k,Z,z,m',m) coefficient
W can be the literal original full χ projector and Schwartz Fourier
phase; algebraic equality is proved BEFORE complex norm or spectral
cutoff. This does not yet establish equality of particular source
H0 coefficients with the B633 atom. -/
theorem parity_original_full_psi_unfiltered_global_kZ_sigma_image_exact434_four
    (d : ℕ) (L E V : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (KS : Finset ℤ) (ZS : Finset ℕ)
    (hKS : ∀k∈KS,k≠0)
    (W : ℤ → ℕ → (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ) :
    (∑k∈KS,∑Z∈ZS,
      ∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
            d L band slot delta Y e m K
            (parityOriginalHistoricalFullNEnvelope434 V) k,
            W k Z (parityOriginalHistoricalUngatedSourceToSigma434Four m (e,q))
        else 0) =
    ∑k∈KS,∑Z∈ZS,∑m∈K,
      ∑i∈(parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
        d L E V band slot delta Y m K k).image
          (parityOriginalHistoricalUngatedSourceToSigma434Four m), W k Z i := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro Z hZ
  calc
    (∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,∑m∈K,
        if k∈parityOriginalHistoricalNonzeroKSupport434Four e m K then
          ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
            d L band slot delta Y e m K
            (parityOriginalHistoricalFullNEnvelope434 V) k,
            W k Z (parityOriginalHistoricalUngatedSourceToSigma434Four m (e,q))
        else 0) =
      ∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,∑m∈K,
        ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot delta Y e m K
          (parityOriginalHistoricalFullNEnvelope434 V) k,
          W k Z (parityOriginalHistoricalUngatedSourceToSigma434Four m (e,q)) := by
          apply Finset.sum_congr rfl
          intro e he
          apply Finset.sum_congr rfl
          intro m hm
          exact parity_original_full_psi_unfiltered_k_gate_redundant434_four
            d L E V band slot delta Y e m K k (hKS k hk)
            (fun q => W k Z (parityOriginalHistoricalUngatedSourceToSigma434Four m (e,q)))
    _ = ∑m∈K,∑e∈parityOriginalHistoricalFullOddEEnvelope434 E,
        ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot delta Y e m K
          (parityOriginalHistoricalFullNEnvelope434 V) k,
          W k Z (parityOriginalHistoricalUngatedSourceToSigma434Four m (e,q)) :=
            Finset.sum_comm
    _ = ∑m∈K,
        ∑i∈(parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
          d L E V band slot delta Y m K k).image
          (parityOriginalHistoricalUngatedSourceToSigma434Four m), W k Z i := by
          apply Finset.sum_congr rfl
          intro m hm
          exact parity_original_full_psi_unfiltered_fixed_mk_sigma_image_exact434_four
            d L E V band slot delta Y m K k (hKS k hk) (W k Z)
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
set_option maxHeartbeats 11000000
/-- Exact source un-squaring of the real historical post-selected-e
Parity(4.7) Cauchy amplitude, at each fixed original Q allocation and
real xi,rho: it is a FINITE sum over u=m*n−2 of the genuine
source B590 signed e-first factor and the unaltered alpha_m beta_n.
No arbitrary independence between Q-labelled e/vStar; this uses
its previously proved dependent Pi splitting. -/
theorem parity_original_historical_Cauchy_eq_intrinsic_e_first_u_sum434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (xi : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    parityOriginalHistoricalCauchyAtDelta434Four d L E band slot delta xi rho
      K J alpha beta signed Y =
    ∑u∈Finset.Ioc 0 Y,
      parityOriginalSignedIntrinsicEFirstAtU434
        d L E u signed band slot delta xi rho *
      (∑w∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
        alpha w.1*beta w.2) := by
  classical
  let U := Finset.Ioc 0 Y
  let P := parityOriginalReservedCartesianESupport434 d L band slot delta
  let Q := parityOriginalReservedCartesianVStarSupport434 d L band slot delta
  let A : ℕ → ℂ :=
    parityOriginalSelectedEGateMellinCoefficient434 d L E band slot delta xi rho
  let V : ℕ → ℕ → ℂ := fun e u =>
    ∑vStar∈Q,
      parityOriginalIntrinsicEVStarAtU434 d L E u signed
        band slot delta xi rho (e,vStar)
  let B : ℕ → ℂ := fun u =>
    ∑w∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
      alpha w.1*beta w.2
  have hHistoric :=
    (parity_original_historical_e_first_eq_actual_e_n_cauchy434_four
      d L E band slot delta xi rho K J alpha beta signed Y).symm
  have hWindow := parity_original_historical_AE_window_e_outer_bilinear_exact434_four
    d L E band slot delta xi rho signed Y K J alpha beta
  have hOne (u : ℕ) :
      parityOriginalSignedIntrinsicEFirstAtU434
        d L E u signed band slot delta xi rho =
      ∑e∈P,A e*V e u :=
    parity_original_signed_intrinsic_delta_e_outer_independent_vStar_support434
      d L E u signed band slot delta xi rho
  change parityOriginalHistoricalCauchyAtDelta434Four d L E band slot delta xi rho
      K J alpha beta signed Y = ∑u∈U,
      parityOriginalSignedIntrinsicEFirstAtU434
        d L E u signed band slot delta xi rho*B u
  calc
    _ = ∑e∈P,A e*(∑u∈U,V e u*B u) := by
      rw [hHistoric,←hWindow]
    _ = ∑e∈P,∑u∈U,A e*(V e u*B u) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
    _ = ∑u∈U,∑e∈P,A e*(V e u*B u) := Finset.sum_comm
    _ = ∑u∈U,((∑e∈P,A e*V e u)*B u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hOne u]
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
set_option maxHeartbeats 11000000
/-- The exact original selected-Q historical Cauchy amplitude is a
finite Mellin trigonometric polynomial with coefficient weights
independent of rho: exp(i*rho*log u) times TRUE original B590
selected/full skipped-Q source at rho=0. This identity requires the
original source depth and physical u>0. It is the missing interface
for joint rho/Q measurability and source-tail bounds. -/
theorem parity_original_historical_Cauchy_Mellin_polynomial434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (xi : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    parityOriginalHistoricalCauchyAtDelta434Four d L E band slot delta xi rho
      K J alpha beta signed Y =
    ∑u∈Finset.Ioc 0 Y,
      sourceOriginalPureMellinPhase434 rho u *
      parityOriginalSignedFullQWindowAllGateFourierAtU434
        d L E u signed band slot delta xi *
      (∑w∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
        alpha w.1*beta w.2) := by
  rw [parity_original_historical_Cauchy_eq_intrinsic_e_first_u_sum434_four]
  apply Finset.sum_congr rfl
  intro u hu
  have hPos : 0<u := (Finset.mem_Ioc.mp hu).1
  rw [←parity_original_signed_fullQ_window_mellin_e_first_intrinsic434
    d L E hL hd u hPos.ne' signed band slot delta xi rho]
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
set_option maxHeartbeats 2000000
/-- An EXPLICIT native arithmetic source majorant for the full
historical Parity(4.7) signed Bprime Cauchy term at each fixed original
Q Fourier tuple, with NO Mellin rho dependence. Every u=m*n−2
has its original selected Q B590 Fourier coefficient and actual
alpha_m beta_n, so the full 20! source multiplicity is kept.
This is not a claimed inverse-log saving; it is precisely what
must be paid against Schwartz tails. -/
def parityOriginalHistoricalBprimeMellinArithmeticMass434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (xi : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) : ℝ :=
  ∑u∈Finset.Ioc 0 Y,
    ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
      d L E u signed band slot delta xi‖ *
    ‖∑w∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
      alpha w.1*beta w.2‖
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
set_option maxHeartbeats 2000000
/-- True native Bprime at EVERY rho bounded by its fixed original
Mellin arithmetic mass. This is a pointwise norm inequality from
finite-sum triangle, not an invalid signed-subsum comparison.
The only analytic fact is |u^(i rho)|=1, including u positive. -/
theorem parity_original_historical_Cauchy_mellin_uniform_arithmetic_mass434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (xi : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    ‖parityOriginalHistoricalCauchyAtDelta434Four
      d L E band slot delta xi rho K J alpha beta signed Y‖ ≤
    parityOriginalHistoricalBprimeMellinArithmeticMass434Four
      d L E band slot delta xi K J alpha beta signed Y := by
  rw [parity_original_historical_Cauchy_Mellin_polynomial434_four
    d L E hL hd band slot delta xi rho K J alpha beta signed Y]
  unfold parityOriginalHistoricalBprimeMellinArithmeticMass434Four
  calc
    _ ≤ ∑u∈Finset.Ioc 0 Y,
        ‖sourceOriginalPureMellinPhase434 rho u *
          parityOriginalSignedFullQWindowAllGateFourierAtU434
            d L E u signed band slot delta xi *
          (∑w∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
            alpha w.1*beta w.2)‖ := norm_sum_le _ _
    _ = ∑u∈Finset.Ioc 0 Y,
        ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
          d L E u signed band slot delta xi‖ *
        ‖∑w∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
          alpha w.1*beta w.2‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [norm_mul,norm_mul,source_original_pure_mellin_phase_norm_one434]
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
set_option maxHeartbeats 1200000
/-- Exact SOURCE Parity(4.7) full Q-label B590 arithmetic mass at a
fixed original ξ is controlled by the TRUE shifted divisor τ(u+2),
not an invented independent count of (m,n) fibres. The original
m*n=u+2 positive pair condition and the ORIGINAL K,J coefficients
are retained. This is a real bounded-coefficient arithmetic bridge
for the high Mellin Schwartz tail, not yet the source averaged
τ or Q gate integral needed for arbitrary inverse-log saving. -/
theorem parity_original_historical_Bprime_mellin_arithmetic_mass_le_tau434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (xi : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (A B : ℝ)
    (hA : 0≤A) (hB : 0≤B)
    (hAlpha : ∀m∈K, ‖alpha m‖≤A)
    (hBeta : ∀n∈J, ‖beta n‖≤B) :
    parityOriginalHistoricalBprimeMellinArithmeticMass434Four
      d L E band slot delta xi K J alpha beta signed Y ≤
    (A*B) * (∑u∈Finset.Ioc 0 Y,
      ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
        d L E u signed band slot delta xi‖ *
      ((4*u+1).divisors.card:ℝ)) := by
  unfold parityOriginalHistoricalBprimeMellinArithmeticMass434Four
  have hOne (u : ℕ) :
      ‖∑w∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
        alpha w.1*beta w.2‖ ≤ ((4*u+1).divisors.card:ℝ)*(A*B) := by
    have h := parity_original_shift_two_bilinear_fibre_norm_le_tau434_four
      K J u alpha beta A B hA hB hAlpha hBeta
    nlinarith [h]
  calc
    _ ≤ ∑u∈Finset.Ioc 0 Y,
      ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
        d L E u signed band slot delta xi‖ *
      (((4*u+1).divisors.card:ℝ)*(A*B)) := by
      apply Finset.sum_le_sum
      intro u hu
      exact mul_le_mul_of_nonneg_left (hOne u) (norm_nonneg _)
    _ = (A*B) * (∑u∈Finset.Ioc 0 Y,
      ‖parityOriginalSignedFullQWindowAllGateFourierAtU434
        d L E u signed band slot delta xi‖ *
      ((4*u+1).divisors.card:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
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
set_option maxHeartbeats 4700000
/-- TRUE SOURCE ψ-support completeness, for EVERY original actual
post-Cauchy B509 physical e,m,m',n,k,Z atom with nonzero original
eta_e(e/E)eta_n(n/V). If the genuine smooth ψ(z/2^j) is nonzero,
then the dyadic height 2^j belongs to the exact original physically
populated canonical Z union OR its immediately preceding half-dyad.
The assertion is source-sharp and avoids the disproved identification
of the entire smooth partition with one sharp binary cell. No
unnatural extra e P-free gate, artificial hard smooth masks, or
pointwise χ cancellation is asserted. -/
theorem parity_original_full_odd_physical_smooth_psi_full_neighbor_support434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ)
    (e m : ℕ) (k : ℤ) (Z j : ℕ) (q : ℕ×ℕ)
    (he : e∈parityOriginalHistoricalFullOddEEnvelope434 E)
    (hm : m∈K)
    (hk : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K)
    (hq : q∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
      d L band slot δ Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k Z)
    (hw : parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2≠0)
    (hpsi : parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(2:ℝ)^j) ≠ 0) :
    (2:ℕ)^j ∈ parityOriginalActualSmoothPsiNeighborZEnvelope434
      (parityOriginalHistoricalFullOddOriginalZUnion434Four
        d L E V hL band slot δ Y K) := by
  let ZG := parityOriginalHistoricalFullOddOriginalZUnion434Four
    d L E V hL band slot δ Y K
  have hData := Finset.mem_filter.mp hq
  have hEvent : q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K
      (parityOriginalHistoricalFullNEnvelope434 V) k :=
    Finset.mem_filter.mpr ⟨hData.1,hData.2.1⟩
  have hZscale : parityOriginalHistoricalActualZDyadicScale434
      (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2) = Z := hData.2.2.2
  have hCell : Z∈parityOriginalHistoricalUngatedFullOddNonzeroWeightZCells434Four
      d L E V hL band slot δ Y e m K
      (parityOriginalHistoricalFullNEnvelope434 V) k := by
    unfold parityOriginalHistoricalUngatedFullOddNonzeroWeightZCells434Four
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨q,hEvent,?_⟩,⟨q,hq,hw⟩⟩
    exact hZscale
  have hInZG : Z∈ZG := by
    unfold ZG parityOriginalHistoricalFullOddOriginalZUnion434Four
    exact Finset.mem_biUnion.mpr ⟨e,he,
      Finset.mem_biUnion.mpr ⟨m,hm,
        Finset.mem_biUnion.mpr ⟨k,hk,hCell⟩⟩⟩
  have hOwn : parityOriginalHistoricalActualZDyadicScale434
      (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2) ∈ ZG := by
    rw [hZscale]
    exact hInZG
  have hNeighbor := parity_original_actual_smooth_psi_nonzero_in_source_neighbor434
    ZG (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2) j hOwn hpsi
  have hEq := parity_original_full_odd_actual_Z_union_smooth_neighbor_exact434_four
    d L E V hL band slot δ Y K
  dsimp only at hEq
  rw [hEq]
  exact hNeighbor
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
set_option maxHeartbeats 800000
/-- At any fixed REAL original Mellin rho, the original historical
Parity(4.7) a_e/W1 signed Cauchy amplitude is continuous in ALL its
original N-dimensional Q Fourier frequency variables. Unlike a
costly joint-product continuity elaboration, this directly uses
its exact native finite-u Mellin polynomial (each rho phase
constant in Q) and the already proven true full B590 gate
Q-continuity. No source alpha/beta, u or reserved Q multiplicity
is changed, no L-dependent measurability axiom is added. -/
theorem parity_original_historical_Cauchy_Q_frequency_continuous434_four
    (d : ℕ) (L E : ℝ) (hL : 0<L)
    (hd : d=sourceOriginalLiteralDepth 20 L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (rho : ℝ) (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    Continuous (fun xi : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ =>
      parityOriginalHistoricalCauchyAtDelta434Four
        d L E band slot delta xi rho K J alpha beta signed Y) := by
  classical
  let n := (sourceOrderedLabels 20 (sourceActualSortedScales 20 d L) band slot).length
  have hEq :
    (fun xi : Fin n → ℝ =>
      parityOriginalHistoricalCauchyAtDelta434Four
        d L E band slot delta xi rho K J alpha beta signed Y) =
    (fun xi => ∑u∈Finset.Ioc 0 Y,
      sourceOriginalPureMellinPhase434 rho u *
      parityOriginalSignedFullQWindowAllGateFourierAtU434
        d L E u signed band slot delta xi *
      (∑w∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
        alpha w.1*beta w.2)) := by
    funext xi
    exact parity_original_historical_Cauchy_Mellin_polynomial434_four
      d L E hL hd band slot delta xi rho K J alpha beta signed Y
  rw [hEq]
  apply continuous_finsetSum
  intro u hu
  exact (continuous_const.mul
    (parity_original_actual_signed_window_fullQ_fibre_continuous434
      d L E u signed band slot delta)).mul_const _
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 9000000
/-- Original un-gated Cauchy endpoint a_v((m*n-2)/e), without the
incorrect hard u<=2x support or a P-free e assumption, is
continuous in the complete Q Fourier frequency vector. Every u,
vStar and ordinary/P-part arithmetic selection stays in its original
finite SOURCE support, and the actual QSkip H0 varies continuously. -/
theorem parity_original_ungated_Cauchy_physical_Q_frequency_continuous434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (rho : ℝ) (signed : Bool) (e n m : ℕ) :
    Continuous (fun ξ : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → ℝ =>
      parityOriginalHistoricalUngatedCauchyPhysicalNoUCap434Four
        d L band slot δ ξ rho signed e n m) := by
  classical
  unfold parityOriginalHistoricalUngatedCauchyPhysicalNoUCap434Four
    parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
  apply continuous_finsetSum
  intro u hu
  by_cases hMN : 0 < m ∧ 0 < n ∧ m*n = 4*u+1 ∧ Odd u
  · simp only [hMN,ite_true]
    apply continuous_finsetSum
    intro vStar hvStar
    unfold parityOriginalHistoricalUngatedEVStarAtU434
    change Continuous (fun ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ =>
      if e ∣ u ∧ vStar = sourceOriginalOrdinaryPart
        ((sourceOriginalPAllGroupIndices 20 L).attach.biUnion
          (sourceOriginalPAllActualBands 20 L)) (u/e)
      then parityOriginalIntrinsicSignedAV434
        d L band slot δ ξ 0 rho signed vStar (u/e)
      else (0:ℂ))
    by_cases hEV : e ∣ u ∧ vStar = sourceOriginalOrdinaryPart
      ((sourceOriginalPAllGroupIndices 20 L).attach.biUnion
        (sourceOriginalPAllActualBands 20 L)) (u/e)
    · simpa [hEV] using
        (parity_original_ungated_AV_Q_frequency_continuous434
          d L band slot δ rho signed vStar (u/e))
    · simpa only [hEV,ite_false] using
        (continuous_const : Continuous (fun _ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ => (0:ℂ)))
  · simpa only [hMN,ite_false] using
      (continuous_const : Continuous (fun _ : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → ℝ => (0:ℂ)))
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 9000000
/-- The LITERAL pre-Cauchy Parity (4.7) Bprime a_e(e) beta_n times
original ungated a_v physical source is continuous as a function of
ALL Q-allocation Fourier frequencies xi. Crucially the selected-e
f0/f1 gate already lives in a_e: this theorem does NOT attach a
second gate. It supplies honest strong measurability required for
the actual external high-dimensional Fourier box integral. -/
theorem parity_original_capfree_Bprime_Q_frequency_continuous434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (rho : ℝ) (K J : Finset ℕ) (alpha beta : ℕ → ℂ)
    (signed : Bool) :
    Continuous (fun ξ : Fin (sourceOrderedLabels 20
        (sourceActualSortedScales 20 d L) band slot).length → ℝ =>
      parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
        d L E band slot δ ξ rho K J alpha beta signed) := by
  classical
  unfold parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
  apply continuous_finsetSum
  intro e he
  apply continuous_finsetSum
  intro n hn
  have hAE := parity_original_historical_window_AE_Q_continuous434
    d L E band slot δ rho e
  have hPhysical : Continuous (fun ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ =>
      ∑m∈K,alpha m*parityOriginalHistoricalUngatedCauchyPhysicalNoUCap434Four
        d L band slot δ ξ rho signed e n m) := by
    apply continuous_finsetSum
    intro m hm
    exact continuous_const.mul
      (parity_original_ungated_Cauchy_physical_Q_frequency_continuous434_four
        d L band slot δ rho signed e n m)
  exact (hAE.mul_const (beta n)).mul hPhysical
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
set_option maxHeartbeats 10000000
/-- The exact ORIGINAL historical Parity(4.7) source AFTER smoothing
with Psi(u/x) and Mellin inversion, at fixed N-dimensional Q frequency
xi. Its Mellin rho is the real 2*pi*s and the selected-Q Fourier
branch appears EXACTLY ONCE, INSIDE original a_e(e). The original
finite u bound Y is retained verbatim, not silently replaced by the
new capfree Ybox. Both signed epsilon branches are respected. -/
def parityOriginalActualHistoricalPsiMellinCauchyAtXi434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) : ℂ :=
  ∫ s : ℝ, parityOriginalSignedWindowPsiMellinKernel434
    L Psi hSmooth hSupport s *
    (∑δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool,
        parityOriginalHistoricalCauchyAtDelta434Four
          d L E band slot δ ξ (2*Real.pi*s) K J α β signed Y)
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
set_option maxHeartbeats 10000000
/-- A TRUE complex identity, NOT an inequality: original historical
source e-first (u, e, vStar, m, n) is precisely the e,n-outer
Parity(4.10) physical Cauchy amplitude at EACH Mellin s and Q xi,
using native source finite u/m/n reindex; all QSkip factorials,
selected a_e and independent a_v are unchanged. -/
theorem parity_original_actual_historical_Psi_Bprime_atXi_eq_Cauchy_Mellin434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) :
    parityOriginalSignedHistoricalAEPsiBprimeAtXi434Four d L E band slot ξ
      Psi hSmooth hSupport K J α β signed Y =
    parityOriginalActualHistoricalPsiMellinCauchyAtXi434Four d L E band slot ξ
      Psi hSmooth hSupport K J α β signed Y := by
  unfold parityOriginalSignedHistoricalAEPsiBprimeAtXi434Four
    parityOriginalActualHistoricalPsiMellinCauchyAtXi434Four
  apply integral_congr_ae
  filter_upwards [] with s
  congr 1
  apply Finset.sum_congr rfl
  intro δ hδ
  exact parity_original_historical_e_first_eq_actual_e_n_cauchy434_four
    d L E band slot δ ξ (2*Real.pi*s) K J α β signed Y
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
set_option maxHeartbeats 10000000
/-- The exact original full N-dimensional Q Fourier box of the
historical Mellin-Cauchy source, with the REAL original restricted
Lebesgue measure in EVERY coordinate. It is not yet a truncation of
the Mellin s integral and not yet the cap-free Bprime model. -/
def parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) : ℂ :=
  ∫ ξ : Fin (sourceOrderedLabels 20
    (sourceActualSortedScales 20 d L) band slot).length → ℝ,
      parityOriginalActualHistoricalPsiMellinCauchyAtXi434Four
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
set_option maxHeartbeats 10000000
/-- Original pre-Cauchy correctly sourced signed full-Q Bprime from
historic a_e(e)/a_v(v) is EXACTLY the full Q-box Mellin-Cauchy model.
Each original F0/F1 assignment is summed BEFORE the frequency box.
No duplicated Q-gate, no post-Cauchy u cap extension, and no sign
or alpha restriction is made. -/
theorem parity_original_actual_historical_Psi_Bprime_QBox_eq_Cauchy_Mellin434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) :
    parityOriginalSignedHistoricalAEPsiBprime434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T =
    parityOriginalActualHistoricalPsiMellinCauchyQBox434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T := by
  unfold parityOriginalSignedHistoricalAEPsiBprime434Four
    parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
  apply integral_congr_ae
  filter_upwards [] with ξ
  exact parity_original_actual_historical_Psi_Bprime_atXi_eq_Cauchy_Mellin434_four
    d L E band slot ξ Psi hSmooth hSupport K J α β signed Y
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
set_option maxHeartbeats 10000000
/-- Exact identity from original fully source-Cartesian B' before
any Cauchy square to the same historical e/n Cauchy Q-box. Uses
proven selected-Q Pi split and original e-window source equality. -/
theorem parity_original_actual_cartesian_Psi_Bprime_QBox_eq_Cauchy_Mellin434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (Psi : ℝ → ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hSupport : ∀ t : ℝ, (Psi t : ℂ) ≠ 0 → (1/64:ℝ) ≤ t ∧ t ≤ 64)
    (K J : Finset ℕ) (α β : ℕ → ℂ) (signed : Bool) (Y : ℕ) (T : ℝ) :
    parityOriginalSignedCartesianPsiBprime434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T =
    parityOriginalActualHistoricalPsiMellinCauchyQBox434Four d L E band slot
      Psi hSmooth hSupport K J α β signed Y T := by
  rw [parity_original_signed_cartesian_Bprime_eq_historical_AE434_four]
  exact parity_original_actual_historical_Psi_Bprime_QBox_eq_Cauchy_Mellin434_four
    d L E band slot Psi hSmooth hSupport K J α β signed Y T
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
set_option maxHeartbeats 12000000
/-- REAL ORIGINAL r20 signed h=-2 source pre-Cauchy integration:
full actual original 20! source alpha_m beta_n signed sum with Psi(u/x),
reserved slot and complete original B590 Fourier allocation is
O_A(exp(L)L^-A) close to the exact HISTORICAL e,n-outer Cauchy
integral over actual real 2*pi*s Mellin and full N-dimensional Q
Fourier BOX. All original u<=floor(2expL), source 2pi phases,
original a_e(e), H0, W1, epsilon=1/E and the distinct signed branches
are literal. No source u cap enlargement is claimed: its transport
into the capfree Bprime Ybox=ceil(6UV) is the NEXT open analytic bridge
and must correctly use Psi after Mellin integration. -/
theorem parity_eventually_original_signed_source_to_historical_Psi_Mellin_Cauchy_QBox_all_log434_four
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
        parityOriginalActualHistoricalPsiMellinCauchyQBox434Four
          (sourceOriginalLiteralDepth 20 L) L E band slot
          Psi hSmooth (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
          K J α β signed ⌊2*Real.exp L⌋₊ L‖ ≤
        4*Acoef*Bcoef*Real.exp L*L^(-A) := by
  filter_upwards [parity_eventually_original_signed_source_to_cartesian_Psi_Bprime_all_log434_four
    betaP A hbetaP jQ hBand] with L hOld
  refine ⟨hOld.1,hOld.2.1,?_⟩
  intro band hReserved E hElo hEhi Psi hSupport hSmooth
    hPsiPos hPsiLe slot K J alpha betaSeq Acoef Bcoef
    hAcoef hBcoef hAlpha hBeta signed
  have hBound := hOld.2.2 band hReserved E hElo hEhi Psi hSupport
    hSmooth hPsiPos hPsiLe slot K J alpha betaSeq Acoef Bcoef
    hAcoef hBcoef hAlpha hBeta signed
  have hEq := parity_original_actual_cartesian_Psi_Bprime_QBox_eq_Cauchy_Mellin434_four
    (sourceOriginalLiteralDepth 20 L) L E band slot Psi hSmooth
    (parity_original_Psi_window_to_Schwartz_support434 Psi hSupport)
    K J alpha betaSeq signed ⌊2*Real.exp L⌋₊ L
  rw [hEq] at hBound
  exact hBound
end Green64Analytic.Parity
end
end
