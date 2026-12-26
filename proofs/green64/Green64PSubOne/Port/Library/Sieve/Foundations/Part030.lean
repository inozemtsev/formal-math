module

public import Green64.Library.Sieve.Foundations.Part030
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part029

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part030` to the shift 4u+1.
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
set_option maxHeartbeats 20000000
/-- Source-correct original Parity full odd-e B509 natural H0/nonzero
eta_eeta_n physical k,Z cells, including e with P group factors.
Before Fourier truncation the new ungated complete SOURCE full
signed χ-weighted sum is EXACTLY its nonzero-weight Z subset;
the excluded Z have literally zero SOURCE coefficients, not an
assumed small signed correlation. -/
def parityOriginalHistoricalUngatedFullOddNonzeroWeightZCells434Four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) : Finset ℕ :=
  ((parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k).image
      (parityOriginalHistoricalPhysicalZScaleOfEvent434Four e m)).filter
    (fun Z => ∃q∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
        d L band slot δ Y e m K J k Z,
      parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2 ≠ 0)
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
set_option maxHeartbeats 20500000
/-- Every truly populated original corrected natural UNGATED
h=-2 B509 full odd-e k/Z with nonzero physical η_eη_n has
|k|<L^(K0+89) and |k|≤ ceil(L^(K0+89)), including e with all
original P-group prime factors. Long canonical k have EMPTY
nonzero-smoothed source Z carriers, even though their truncated
Fourier kernels cannot be dropped before this full-source filter.
Native proof uses actual new e|u/e|u' determinant and true
moving smooth η_e,L window; no P-free e assumption. -/
theorem parity_original_historical_ungated_full_odd_selected_Z_k_short434_four
    (d : ℕ) (L U E V K0 : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) (Z : ℕ)
    (he : Odd e) (hU : 0<U) (hScale : E=U*L^(-K0))
    (hm : m∈K) (hDyad : ∀mp∈K,U≤(mp:ℝ) ∧ (mp:ℝ)<2*U)
    (hZ : Z∈parityOriginalHistoricalUngatedFullOddNonzeroWeightZCells434Four
      d L E V hL band slot δ Y e m K J k) :
    (k.natAbs:ℝ)<L^(K0+89) ∧
      k.natAbs≤Nat.ceil (L^(K0+89)) := by
  obtain ⟨q,hq,hw⟩ := (Finset.mem_filter.mp hZ).2
  have hqData := Finset.mem_filter.mp hq
  have hqProd := Finset.mem_product.mp hqData.1
  have hmp := Finset.mem_filter.mp hqProd.1
  have hmpMem := (Finset.mem_erase.mp hmp.1).2
  have hNe : m≠q.1 := (Finset.mem_erase.mp hmp.1).1.symm
  have hk : parityOriginalHistoricalOffdiagK434Four e m q.1=k := hmp.2
  have hValid := hqData.2.1
  have hEta : parityOriginalHistoricalDyadicEtaEAtLReal434
      L hL ((e:ℝ)/E) ≠ 0 := by
    unfold parityOriginalHistoricalDyadicEtaWeight434 at hw
    intro h0
    exact hw (by rw [h0,zero_mul])
  have hShift := parity_original_historical_ungated_physical_k_exact_cofactor_shift434_four
    d L band slot δ Y e m q.1 q.2 he hNe hValid
  rw [hk] at hShift
  have hBound8 := parity_original_historical_full_odd_k_bound_polylog434_four
    L U E K0 e m q.1 (8*k) hL hU hScale hEta
    (hDyad m hm).1 (hDyad m hm).2
    (hDyad q.1 hmpMem).1 (hDyad q.1 hmpMem).2 hShift
  have h8 : (8*k).natAbs = 8*k.natAbs := by rw [Int.natAbs_mul]; rfl
  have hBound : (k.natAbs:ℝ)<L^(K0+89) := by
    have h0 : (0:ℝ) ≤ (k.natAbs:ℝ) := Nat.cast_nonneg _
    have hle : (k.natAbs:ℝ) ≤ ((8*k).natAbs:ℝ) := by
      rw [h8]; push_cast; linarith
    linarith
  have hN : k.natAbs≤Nat.ceil (L^(K0+89)) := by
    have hr : (k.natAbs:ℝ)≤(Nat.ceil (L^(K0+89)):ℝ) :=
      (le_of_lt hBound).trans (Nat.le_ceil _)
    exact_mod_cast hr
  exact ⟨hBound,hN⟩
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
set_option maxHeartbeats 17000000
/-- Genuine original h=-2 natural UNGATED full-odd-e B509 pair,
including when e contains group P prime powers, has norm
exactly PRODUCT of its true alpha/Cauchy physical endpoint norms.
Arithmetic mean diagonal and original Dirichlet chi norm≤1 give
pointwise positive cofactor mass bound without spectral Parity4.17
assumptions or artificial source Pfree-e gate. -/
theorem parity_original_historical_ungated_real_physical_pair_norm_product434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e n m mp : ℕ) :
    ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
       d L band slot δ ξ rho α signed Y e n m mp‖ =
    ‖α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
       d L band slot δ ξ rho signed Y e n m‖ *
    ‖α mp*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
       d L band slot δ ξ rho signed Y e n mp‖ := by
  unfold parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
  rw [norm_mul,norm_star]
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
set_option maxHeartbeats 26000000
/-- UNGATED actual original B509 r20 h=-2 source real k,m',n
physical pair norm with e arbitrary odd (including P-group primes),
reindexed canonically into one bounded-quotient mprime image.
Sums over |k|≤N have no hidden multiplicity or original Pfree-e
assumption. The original symmetric bounded-k graph and native
positive AMGM energy yield ONLY degree loss 2N+1 times one
positive e-fixed UNGATED diagonal, not exponential #cofactor. -/
theorem parity_original_historical_ungated_real_k_physical_events_fubini434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ)
    (W : ℕ → ℕ → ℝ) :
    (∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k,W q.1 q.2) =
    ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
      ∑n∈J.filter (parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot δ Y e m mp),W mp n := by
  unfold parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
  rw [Finset.sum_filter]
  calc
    _ = ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
        ∑n∈J,if parityOriginalHistoricalUngatedPhysicalValidN434Four
          d L band slot δ Y e m mp n then W mp n else 0 := by
          exact Finset.sum_product (parityOriginalHistoricalKPrimeFibre434Four e m K k) J
            (fun q : ℕ×ℕ => if parityOriginalHistoricalUngatedPhysicalValidN434Four
              d L band slot δ Y e m q.1 q.2 then W q.1 q.2 else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro mp hmp
      exact (Finset.sum_filter (s:=J)
        (p:=parityOriginalHistoricalUngatedPhysicalValidN434Four d L band slot δ Y e m mp)
        (f:=W mp)).symm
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
set_option maxHeartbeats 26000000
/-- No physical k multiplicity is needed in the positive raw
absolute B509 pair mass, provided the k sum is restricted to the
ACTUAL bounded k interval. The full real k,m',n source double
sum equals one canonical bounded-quotient m' image and its genuine
Q/P n-fibre, at fixed e,m; no source term is dropped. -/
theorem parity_original_historical_ungated_bounded_k_raw_source_reindex434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (N : ℕ) :
    (∑k∈(parityOriginalHistoricalKSupport434Four e m K).filter
      (fun k => k.natAbs≤N),
      ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot δ Y e m K J k,
        ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho α signed Y e q.2 m q.1‖) =
    ∑mp∈(K.erase m).filter (fun mp=>
      (parityOriginalHistoricalOffdiagK434Four e m mp).natAbs≤N),
      ∑n∈J.filter (parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot δ Y e m mp),
        ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho α signed Y e n m mp‖ := by
  have hFibre (k : ℤ) :
      (∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
        d L band slot δ Y e m K J k,
        ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho α signed Y e q.2 m q.1‖) =
      ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
        ∑n∈J.filter (parityOriginalHistoricalUngatedPhysicalValidN434Four
          d L band slot δ Y e m mp),
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho α signed Y e n m mp‖ :=
    parity_original_historical_ungated_real_k_physical_events_fubini434_four
      d L band slot δ Y e m K J k (fun mp n =>
        ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho α signed Y e n m mp‖)
  calc
    _ = ∑k∈(parityOriginalHistoricalKSupport434Four e m K).filter
      (fun k => k.natAbs≤N),
      ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
        ∑n∈J.filter (parityOriginalHistoricalUngatedPhysicalValidN434Four
          d L band slot δ Y e m mp),
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho α signed Y e n m mp‖ := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hFibre k
    _ = _ := parity_original_historical_bounded_k_real_cofactor_partition434_four
      e m K N (fun mp =>
        ∑n∈J.filter (parityOriginalHistoricalUngatedPhysicalValidN434Four
          d L band slot δ Y e m mp),
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho α signed Y e n m mp‖)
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
set_option maxHeartbeats 26000000
theorem parity_original_historical_ungated_bounded_k_physical_row_energy434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e n m : ℕ) (K : Finset ℕ) (N : ℕ) (he : Odd e) :
    (∑mp∈((K.erase m).filter (fun mp =>
        (parityOriginalHistoricalOffdiagK434Four e m mp).natAbs≤N)).filter
          (parityOriginalHistoricalUngatedPhysicalValidN434Four
            d L band slot δ Y e m · n),
      ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot δ ξ rho α signed Y e n m mp‖) ≤
    ∑mp∈K.filter (parityOriginalHistoricalBoundedKNeighbors434 (8*e) N m),
      ‖α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m‖ *
      ‖α mp*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n mp‖ := by
  let A : ℕ → ℝ := fun r =>
    ‖α r*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n r‖
  let S := ((K.erase m).filter (fun mp =>
    (parityOriginalHistoricalOffdiagK434Four e m mp).natAbs≤N)).filter
      (fun mp => parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot δ Y e m mp n)
  let B := K.filter (parityOriginalHistoricalBoundedKNeighbors434 (8*e) N m)
  have hSub : S ⊆ B := by
    intro mp hmp
    obtain ⟨hMP,hValid⟩ := Finset.mem_filter.mp hmp
    obtain ⟨hErase,hShort⟩ := Finset.mem_filter.mp hMP
    have hNe : m≠mp := (Finset.mem_erase.mp hErase).1.symm
    have hK := parity_original_historical_ungated_physical_k_exact_cofactor_shift434_four
      d L band slot δ Y e m mp n he hNe hValid
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_erase.mp hErase).2,
       ⟨parityOriginalHistoricalOffdiagK434Four e m mp,
         by rw [hK]; push_cast; ring,hShort⟩⟩
  have hPair (mp : ℕ) (hmp : mp∈S) :
      ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot δ ξ rho α signed Y e n m mp‖ = A m * A mp := by
    exact parity_original_historical_ungated_real_physical_pair_norm_product434_four
      d L band slot δ ξ rho α signed Y e n m mp
  calc
    _ = ∑mp∈S,A m*A mp := by
      apply Finset.sum_congr rfl
      intro mp hmp
      exact hPair mp hmp
    _ ≤ ∑mp∈B,A m*A mp := Finset.sum_le_sum_of_subset_of_nonneg hSub
      (fun mp hmp hnot => mul_nonneg (norm_nonneg _) (norm_nonneg _))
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
set_option maxHeartbeats 26000000
/-- SOURCE TRUE positive raw B509 h=-2 physical cofactor MASS,
where k is restricted to the actual polynomial window |k|≤N,
within one full odd selected e. The entire k,m',n source is
controlled by the original diagonal with ONLY (2N+1) loss:

 sum_{m,k short,m',n physical} |α_m A_e,n,m α_m' A_e,n,m'| ≤
    (2N+1) * sum_{n∈FullN,m∈K} |α_m A_e,n,m|².

Proved by exact signed k→m' finite reindex, actual physical n
filter, source Gram pair absolute product, positivity, and the
source-derived bounded-k symmetric cofactor graph degree lemma.
No assumption on #K, #χ or #Z; repeated prime multiplicities
remain inside the original H0/Q/P source. -/
theorem parity_original_historical_ungated_bounded_k_physical_mass_le_diagonal434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e : ℕ) (K J : Finset ℕ) (N : ℕ) (he : Odd e) :
    (∑m∈K,
      ∑k∈(parityOriginalHistoricalKSupport434Four e m K).filter
        (fun k=>k.natAbs≤N),
        ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot δ Y e m K J k,
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho α signed Y e q.2 m q.1‖) ≤
    (2*N+1:ℕ) *
      (∑n∈J,∑m∈K,
        ‖α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m‖^2) := by
  let A (n : ℕ) (m : ℕ) : ℝ :=
    ‖α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m‖
  have hRow (m n : ℕ) :
      (∑mp∈((K.erase m).filter (fun mp=>
        (parityOriginalHistoricalOffdiagK434Four e m mp).natAbs≤N)).filter
          (fun mp=>parityOriginalHistoricalUngatedPhysicalValidN434Four
            d L band slot δ Y e m mp n),
        ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho α signed Y e n m mp‖) ≤
      ∑mp∈K.filter (parityOriginalHistoricalBoundedKNeighbors434 (8*e) N m),
        A n m*A n mp :=
    parity_original_historical_ungated_bounded_k_physical_row_energy434_four
      d L band slot δ ξ rho α signed Y e n m K N he
  have hReindex (m : ℕ) :
      (∑k∈(parityOriginalHistoricalKSupport434Four e m K).filter
        (fun k=>k.natAbs≤N),
        ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot δ Y e m K J k,
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho α signed Y e q.2 m q.1‖) =
      ∑mp∈(K.erase m).filter (fun mp=>
        (parityOriginalHistoricalOffdiagK434Four e m mp).natAbs≤N),
        ∑n∈J.filter (parityOriginalHistoricalUngatedPhysicalValidN434Four
          d L band slot δ Y e m mp),
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho α signed Y e n m mp‖ :=
    parity_original_historical_ungated_bounded_k_raw_source_reindex434_four
      d L band slot δ ξ rho α signed Y e m K J N
  have hAtM (m : ℕ) (hm : m∈K) :
      (∑k∈(parityOriginalHistoricalKSupport434Four e m K).filter
        (fun k=>k.natAbs≤N),
        ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
          d L band slot δ Y e m K J k,
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho α signed Y e q.2 m q.1‖) ≤
      ∑n∈J,∑mp∈K.filter (parityOriginalHistoricalBoundedKNeighbors434 (8*e) N m),
        A n m*A n mp := by
    rw [hReindex m]
    let S := (K.erase m).filter (fun mp=>
      (parityOriginalHistoricalOffdiagK434Four e m mp).natAbs≤N)
    calc
      _ = ∑n∈J,∑mp∈S.filter (fun mp=>
          parityOriginalHistoricalUngatedPhysicalValidN434Four d L band slot δ Y e m mp n),
          ‖parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho α signed Y e n m mp‖ := by
            simp only [Finset.sum_filter]
            rw [Finset.sum_comm]
            simp only [←Finset.sum_filter]
            rfl
      _ ≤ ∑n∈J,∑mp∈K.filter (parityOriginalHistoricalBoundedKNeighbors434 (8*e) N m),
          A n m*A n mp := by
            apply Finset.sum_le_sum
            intro n hn
            exact hRow m n
  have hByN (n : ℕ) :
      (∑m∈K,∑mp∈K.filter (parityOriginalHistoricalBoundedKNeighbors434 (8*e) N m),
        A n m*A n mp) ≤
      (2*N+1:ℕ)*(∑m∈K,(A n m)^2) :=
    parity_original_historical_bounded_k_pair_energy434 (8*e) N
      (by have := he.pos; omega) K (A n)
  calc
    _ ≤ ∑m∈K,∑n∈J,∑mp∈K.filter
          (parityOriginalHistoricalBoundedKNeighbors434 (8*e) N m),
          A n m*A n mp := Finset.sum_le_sum hAtM
    _ = ∑n∈J,∑m∈K,∑mp∈K.filter
          (parityOriginalHistoricalBoundedKNeighbors434 (8*e) N m),
          A n m*A n mp := Finset.sum_comm
    _ ≤ ∑n∈J,(2*N+1:ℕ)*(∑m∈K,(A n m)^2) :=
      Finset.sum_le_sum (fun n hn=>hByN n)
    _ = (2*N+1:ℕ)*(∑n∈J,∑m∈K,(A n m)^2) := by
      rw [Finset.mul_sum]
end Green64Analytic.Parity
end
end
