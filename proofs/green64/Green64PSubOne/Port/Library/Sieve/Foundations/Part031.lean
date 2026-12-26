module

public import Green64.Library.Sieve.Foundations.Part031
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part030

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part031` to the shift 4u+1.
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
/-- The EXACT additional arithmetic masks on an original Parity4.17
recovered two-prime-slot pair that make it a PHYSICAL event in the
corrected UNGATED Parity4.10 B509/H0 positive-source Cauchy square.
At original selected u≤Y, both endpoints u=e*v,u'=e*v' must
belong to the genuine positive source window; BOTH natural
vStar=ordinary_P(v),vStar'=ordinary_P(v') must lie in the real
reserved B509 carrier. This is the mask still left when one tries
to invoke Parity(4.17) for the FULL unrestricted z and z+2k sum.
There is NO e-Pfree gate, only e odd in the outer source. -/
def parityOriginalHistoricalUngatedEq417SourceWindow434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n v vp : ℕ) : Prop :=
  let P := Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)
  let H0 := parityOriginalReservedCartesianVStarSupport434 d L band slot δ
  0 < m ∧ 0 < mp ∧ 0 < n ∧ 0 < v ∧ 0 < vp ∧
    m*n=4*(e*v)+1 ∧ mp*n=4*(e*vp)+1 ∧
    e*v≤Y ∧ e*vp≤Y ∧
    sourceOriginalOrdinaryPart P v ∈ H0 ∧
    sourceOriginalOrdinaryPart P vp ∈ H0 ∧
    Odd (e*v) ∧ Odd (e*vp)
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
/-- **EXACT BOTH DIRECTIONS** between the ACTUAL corrected
UNGATED physical original two-endpoint B509 source predicate and
its explicit Parity4.17 two-core reverse masks. For any odd or even
e>0, at fixed (m,m',n) the original source exists if and only if
there exist positive v,v' satisfying both h=-2 equations,
both positive capped u=e*v,u'=e*v' ≤Y, and both actual B509
H0 reserved ordinary-prime-slot membership requirements.

This isolates the true remaining source windows after removing the
spurious e-Pfree gate. It is not an equality to the unrestricted
complex signed Parity(4.17) correlation unless these additional
m,m',z-dependent masks are proved redundant or the spectral
estimate is extended to their supported form. -/
theorem parity_original_historical_ungated_physical_iff_two_core_windows434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) (he : 0 < e) :
    parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n ↔
      ∃v vp : ℕ, parityOriginalHistoricalUngatedEq417SourceWindow434Four
        d L band slot δ Y e m mp n v vp := by
  constructor
  · intro hv
    obtain ⟨v,vp,vs,vps,hvPos,hvpPos,hmn,hmpn,hvSeq,hvpSeq,hVS,hVPS,-,-⟩ :=
      parity_original_historical_ungated_physical_valid_n_real_endpoints434_four
        d L band slot δ Y e m mp n he hv
    obtain ⟨u,hu,up,hup,hdiv,hdivp,hvs,hvps⟩ := hv
    have hm : 0 < m := (Finset.mem_filter.mp hu).2.1
    have hmp : 0 < mp := (Finset.mem_filter.mp hup).2.1
    have hn : 0 < n := (Finset.mem_filter.mp hu).2.2.1
    have hmnU : m*n=4*u+1 := (Finset.mem_filter.mp hu).2.2.2.1
    have hmpnU : mp*n=4*up+1 := (Finset.mem_filter.mp hup).2.2.2.1
    have hEVu : e*v=u := by omega
    have hEVpu : e*vp=up := by omega
    have hUle : e*v≤Y := by
      have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).2
      omega
    have hUPle : e*vp≤Y := by
      have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hup).1).2
      omega
    have hEV : Odd (e*v) := by rw [hEVu]; exact (Finset.mem_filter.mp hu).2.2.2.2
    have hEVp : Odd (e*vp) := by rw [hEVpu]; exact (Finset.mem_filter.mp hup).2.2.2.2
    have hFirst : sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) v ∈
        parityOriginalReservedCartesianVStarSupport434 d L band slot δ := by
      rw [←hvSeq]
      exact hVS
    have hSecond : sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) vp ∈
        parityOriginalReservedCartesianVStarSupport434 d L band slot δ := by
      rw [←hvpSeq]
      exact hVPS
    exact ⟨v,vp,hm,hmp,hn,hvPos,hvpPos,hmn,hmpn,hUle,hUPle,hFirst,hSecond,hEV,hEVp⟩
  · rintro ⟨v,vp,hm,hmp,hn,hvPos,hvpPos,hmn,hmpn,huLe,hupLe,hVS,hVPS,hEV,hEVp⟩
    let u := e*v
    let up := e*vp
    have huPos : 0 < u := Nat.mul_pos he hvPos
    have hupPos : 0 < up := Nat.mul_pos he hvpPos
    have huMem : u∈parityOriginalHistoricalFixedMNUSupport434Four Y m n := by
      unfold parityOriginalHistoricalFixedMNUSupport434Four
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨huPos,huLe⟩,
        hm,hn,hmn,hEV⟩
    have hupMem : up∈parityOriginalHistoricalFixedMNUSupport434Four Y mp n := by
      unfold parityOriginalHistoricalFixedMNUSupport434Four
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hupPos,hupLe⟩,
        hmp,hn,hmpn,hEVp⟩
    have hUDiv : e∣u := dvd_mul_right _ _
    have hUPDiv : e∣up := dvd_mul_right _ _
    have hUQuot : u/e=v := Nat.mul_div_cancel_left v he
    have hUPQuot : up/e=vp := Nat.mul_div_cancel_left vp he
    refine ⟨u,huMem,up,hupMem,hUDiv,hUPDiv,?_,?_⟩
    · rw [hUQuot]
      exact hVS
    · rw [hUPQuot]
      exact hVPS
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
set_option maxHeartbeats 18000000
/-- An EXPLICIT containing source u-window for the CORRECTED
original Parity(4.10) natural ungated full post-Cauchy square:

   K ⊆ (0,2U), n∈supp ηn ⊆ (0,3V),
      mn=e*v+2 ⇒ e*v ≤ ceil(6UV).

This is a SOURCE-actual arithmetic inequality with no assumption
UV≤x, no Pfree e, no analytic cancellation and no fake signed
subset inequality. The cap 6UV comes solely from the authentic
original cofactor and η_n support, and therefore is independent
of all e,k,χ,z and target Fourier precision.

NB: This is NOT a proof that the former native cutoff
Y0=floor(2exp L) is already redundant. To replace Y0 by this
larger cap in an ORIGINAL COMPLEX source sum one must establish
separate equality/error control before signed Gram. -/
theorem parity_original_historical_ungated_box_natural_u_cap434_four
    (U V : ℝ) (hU : 0≤U) (hV : 0≤V)
    (m n e v : ℕ)
    (hm : (m:ℝ)≤2*U) (hn : (n:ℝ)≤3*V)
    (hMN : m*n=4*(e*v)+1) :
    e*v≤Nat.ceil (6*U*V) := by
  have hm0 : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg _
  have h2U : 0≤2*U := by positivity
  have h3V : 0≤3*V := by positivity
  have hMul : (m:ℝ)*(n:ℝ)≤(2*U)*(3*V) :=
    mul_le_mul hm hn hn0 h2U
  have hUV : (m*n:ℝ)≤6*U*V := by
    push_cast
    nlinarith [hMul]
  have hCapReal : (e*v:ℝ)≤6*U*V := by
    have hh : e*v ≤ m*n := by omega
    have hCast : (e*v:ℝ) ≤ (m*n:ℝ) := by exact_mod_cast hh
    exact hCast.trans hUV
  have hCeil : (6*U*V:ℝ)≤(Nat.ceil (6*U*V):ℝ) := Nat.le_ceil _
  exact_mod_cast hCapReal.trans hCeil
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
set_option maxHeartbeats 18000000
/-- The *two* original Parity4.17 physical B633 endpoints in the
full-odd post-Cauchy physical rectangle have the SAME single
universal cap ceil(6UV), including all Pbad e after the corrected
ungated source kernel. This is a safe upper bound on the positive
Cauchy domain, NOT a bound on a complex signed subcorrelation. -/
theorem parity_original_historical_ungated_box_both_natural_u_caps434_four
    (U V : ℝ) (hU : 0≤U) (hV : 0≤V)
    (m mp n e v vp : ℕ)
    (hm : (m:ℝ)≤2*U) (hmp : (mp:ℝ)≤2*U)
    (hn : (n:ℝ)≤3*V)
    (hMN : m*n=4*(e*v)+1) (hMpN : mp*n=4*(e*vp)+1) :
    e*v≤Nat.ceil (6*U*V) ∧ e*vp≤Nat.ceil (6*U*V) :=
  ⟨parity_original_historical_ungated_box_natural_u_cap434_four
      U V hU hV m n e v hm hn hMN,
   parity_original_historical_ungated_box_natural_u_cap434_four
      U V hU hV mp n e vp hmp hn hMpN⟩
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
set_option maxHeartbeats 18000000
/-- The NATIVE corrected full-odd source B509 u,u' sharp
Y-window becomes mathematically AUTOMATIC if one chooses the
containing box Ycap=ceil(6UV). The exact source two-ended
H0 predicate is then equivalent to the source-window-free
natural a_v(u/e) h=-2 equations and genuine reserved Q/B509
carriers. No e-Pfree condition, no hard n/Y mask manufactured.

This resolves the u≤Y *support issue at the new cap* but DOES
NOT identify the Ycap SOURCE sum with the historical earlier
Y0=floor(2exp L) definition. That source comparison is an
explicit remaining debt before applying unrestricted Parity(4.17). -/
theorem parity_original_historical_ungated_full_box_physical_iff_no_u_cap434_four
    (d : ℕ) (L U V : ℝ) (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (e m mp n : ℕ) (he : 0<e)
    (hm : (m:ℝ)≤2*U) (hmp : (mp:ℝ)≤2*U)
    (hn : (n:ℝ)≤3*V) :
    parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ (Nat.ceil (6*U*V)) e m mp n ↔
    ∃v vp : ℕ,
      0 < m ∧ 0 < mp ∧ 0 < n ∧ 0 < v ∧ 0 < vp ∧
      m*n=4*(e*v)+1 ∧ mp*n=4*(e*vp)+1 ∧
      sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) v ∈
        parityOriginalReservedCartesianVStarSupport434 d L band slot δ ∧
      sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) vp ∈
        parityOriginalReservedCartesianVStarSupport434 d L band slot δ ∧
      Odd (e*v) ∧ Odd (e*vp) := by
  rw [parity_original_historical_ungated_physical_iff_two_core_windows434_four
    d L band slot δ (Nat.ceil (6*U*V)) e m mp n he]
  constructor
  · rintro ⟨v,vp,hm0,hmp0,hn0,hv,hvp,hMN,hMpN,hU,hUP,hVS,hVPS,hEV,hEVp⟩
    exact ⟨v,vp,hm0,hmp0,hn0,hv,hvp,hMN,hMpN,hVS,hVPS,hEV,hEVp⟩
  · rintro ⟨v,vp,hm0,hmp0,hn0,hv,hvp,hMN,hMpN,hVS,hVPS,hEV,hEVp⟩
    obtain ⟨hU,hUP⟩ := parity_original_historical_ungated_box_both_natural_u_caps434_four
      U V hU hV m mp n e v vp hm hmp hn hMN hMpN
    exact ⟨v,vp,hm0,hmp0,hn0,hv,hvp,hMN,hMpN,hU,hUP,hVS,hVPS,hEV,hEVp⟩
end Green64Analytic.Parity
end
end
