module

public import Green64.Library.Sieve.Foundations.Part027
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part026

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part027` to the shift 4u+1.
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
set_option maxHeartbeats 24000000
/-- EXACT original signed k=(m'-m)/e finite image reindex on a
bounded interval |k|≤N for ANY REAL cofactor source weight W.
The cofactor image may contain integer-quotient collisions on
unsupported formal m', but every such fibre is counted exactly;
no injectivity is assumed before Q/P endpoint support is applied. -/
theorem parity_original_historical_bounded_k_real_cofactor_partition434_four
    (e m : ℕ) (K : Finset ℕ) (N : ℕ) (W : ℕ → ℝ) :
    (∑k∈(parityOriginalHistoricalKSupport434Four e m K).filter
      (fun k => k.natAbs≤N),
      ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,W mp) =
    ∑mp∈(K.erase m).filter (fun mp =>
      (parityOriginalHistoricalOffdiagK434Four e m mp).natAbs≤N),W mp := by
  classical
  let S := K.erase m
  let g := parityOriginalHistoricalOffdiagK434Four e m
  let p : ℤ → Prop := fun k => k.natAbs≤N
  let T := S.filter (fun mp=>p (g mp))
  have hImage : T.image g=(S.image g).filter p := by
    exact (Finset.filter_image (s:=S) (f:=g) (p:=p)).symm
  have hFibre (mp : ℕ) (hmp : mp∈T) :
      T.filter (fun mp' => g mp'=g mp) =
      S.filter (fun mp' => g mp'=g mp) := by
    have hp := (Finset.mem_filter.mp hmp).2
    ext mp'
    constructor
    · intro hh
      have hmem := Finset.mem_filter.mp hh
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem.1).1,hmem.2⟩
    · intro hh
      have hmem := Finset.mem_filter.mp hh
      have ht : p (g mp') := by rw [hmem.2]; exact hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hmem.1,ht⟩,hmem.2⟩
  have hReindex :
      (∑k∈T.image g,∑mp∈S.filter (fun mp=>g mp=k),W mp) =
      ∑mp∈T,W mp := by
    apply Finset.sum_image' (s:=T) (g:=g)
      (f:=fun k=>∑mp∈S.filter (fun mp=>g mp=k),W mp)
      W
    intro mp hmp
    rw [hFibre mp hmp]
  change (∑k∈(S.image g).filter p,
      ∑mp∈S.filter (fun mp=>g mp=k),W mp) =
    ∑mp∈T,W mp
  rw [←hImage]
  exact hReindex
end Green64Analytic.Parity
end
end
