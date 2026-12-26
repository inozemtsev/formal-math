module

public import Green64.Library.Sieve.Foundations.Part029
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part028

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part029` to the shift 4u+1.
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
set_option maxHeartbeats 25000000
/-- EXACT ORIGINAL h=-2 Parity(4.10) TRUE *UNGATED* Cauchy-to-B633
SIGNED PAIR connection at one TWO-ENDED physically supported
source u=m*n-2 and u'=m'*n-2. The e,n SOURCE is now allowed to
contain ANY original P-group prime factor after the legal
pre-Cauchy expansion; only e|u,e|u' and the original reserved
prime-slot H0 source supports are required.

The COMPLETE original α_m αbar_m', H0 skipped-Q factorials,
complex χ(m')conjχ(m), W1, two epsilon signs, rho and three source
m,m',z imaginary powers equal the ACTUAL LITERAL B633 original
(4.16) two-ordinary-core summand at z=m'*(u/e), z'=m*(u'/e).
The separate proven ungated determinant theorem guarantees their
signed shift z+2k=z'. No arbitrary source-support extension is
made, and no Parity(4.17) cancellation theorem is assumed. -/
theorem parity_original_historical_ungated_two_endpoint_source_eq_B633434_four
    (d : ℕ) (L : ℝ)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (K : Finset ℕ) (alpha : ℕ → ℂ)
    (q : ℕ) (chi : DirichletCharacter ℂ q)
    (Y e n m mp u up : ℕ)
    (hu : u∈parityOriginalHistoricalFixedMNUSupport434Four Y m n)
    (hup : up∈parityOriginalHistoricalFixedMNUSupport434Four Y mp n)
    (hDiv : e∣u) (hDivp : e∣up)
    (hVS : sourceOriginalOrdinaryPart
      (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (u/e) ∈
      parityOriginalReservedCartesianVStarSupport434 d L band slot δ)
    (hVPS : sourceOriginalOrdinaryPart
      (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (up/e) ∈
      parityOriginalReservedCartesianVStarSupport434 d L band slot δ)
    (rho xi1 xi2 xi3 : ℝ) (signed : Bool) :
    let v := u/e
    let vp := up/e
    let z := mp*v
    let zp := m*vp
    let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha q chi 0 0
    chi (mp:ZMod q)*star (chi (m:ZMod q)) *
      imaginaryPower m xi1*imaginaryPower mp xi2*imaginaryPower z xi3 *
      ((alpha m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n m) *
        star (alpha mp*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
          d L band slot δ ξ rho signed Y e n mp)) =
    parityOriginalHistoricalB633PhysicalPairTerm434 L rho xi1 xi2 xi3 signed
      alpha F.residual q chi F.lo F.hi m mp z zp := by
  dsimp only
  let P := Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)
  let v := u/e
  let vp := up/e
  have hm : 0 < m := (Finset.mem_filter.mp hu).2.1
  have hmp : 0 < mp := (Finset.mem_filter.mp hup).2.1
  have huPos : 0 < u := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
  have hupPos : 0 < up := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hup).1).1
  have hUEq : u=e*v := (Nat.mul_div_cancel_left' hDiv).symm
  have hUPEq : up=e*vp := (Nat.mul_div_cancel_left' hDivp).symm
  have hv : 0 < v := by
    have hh := huPos
    rw [hUEq] at hh
    exact Nat.pos_of_mul_pos_left hh
  have hvp : 0 < vp := by
    have hh := hupPos
    rw [hUPEq] at hh
    exact Nat.pos_of_mul_pos_left hh
  have hM := parity_original_historical_ungated_Cauchy_ENM_eq_physical_AV434_four
    d L band slot δ ξ rho signed Y e n m u hu hDiv hVS
  have hMp := parity_original_historical_ungated_Cauchy_ENM_eq_physical_AV434_four
    d L band slot δ ξ rho signed Y e n mp up hup hDivp hVPS
  have hPair := parity_original_historical_ungated_intrinsic_pair_eq_B633434
    d L band slot δ ξ K alpha q chi m mp v vp hm hmp hv hvp
    rho xi1 xi2 xi3 signed
  dsimp only at hPair
  rw [hM,hMp]
  exact hPair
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
/-- Source natural e|u B509 H0 support for ONE original
h=-2 endpoint m*n=u+2. Unlike the old allocated-e gate, this
may be inhabited when e contains a P-group prime. -/
def parityOriginalHistoricalUngatedPhysicalValidM434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m n : ℕ) : Prop :=
  ∃u∈parityOriginalHistoricalFixedMNUSupport434Four Y m n,
    e∣u ∧
      sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (u/e) ∈
        parityOriginalReservedCartesianVStarSupport434 d L band slot δ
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
/-- The CORRECTED ungated original two-source endpoint support at
fixed e,m,m',n is EXACTLY simultaneous validity of both natural
individual h=-2 B509 prime-slot endpoints. No artificial e-Pfree
condition and no complex signed cancellation assumption. -/
theorem parity_original_historical_ungated_physical_valid_iff_two_rows434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) :
    parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n ↔
    parityOriginalHistoricalUngatedPhysicalValidM434Four
      d L band slot δ Y e m n ∧
    parityOriginalHistoricalUngatedPhysicalValidM434Four
      d L band slot δ Y e mp n := by
  constructor
  · rintro ⟨u,hu,up,hup,hdiv,hdivp,hvs,hvps⟩
    exact ⟨⟨u,hu,hdiv,hvs⟩,⟨up,hup,hdivp,hvps⟩⟩
  · rintro ⟨⟨u,hu,hdiv,hvs⟩,⟨up,hup,hdivp,hvps⟩⟩
    exact ⟨u,hu,up,hup,hdiv,hdivp,hvs,hvps⟩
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
/-- On an arbitrary original odd-e or non-odd-e post-Cauchy
physical row, the corrected natural a_v(u/e) Cauchy coefficient
is EXACTLY ZERO outside the SOURCE u, B509 prime-slot carrier.
No smoothness or analytic bound is used to remove unsupported n. -/
theorem parity_original_historical_ungated_Cauchy_ENM_zero_without_support434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (Y e n m : ℕ)
    (hBad : ¬parityOriginalHistoricalUngatedPhysicalValidM434Four
      d L band slot δ Y e m n) :
    parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m=0 := by
  rw [parity_original_historical_ungated_Cauchy_ENM_eq_fixed_EU434_four]
  apply Finset.sum_eq_zero
  intro u hu
  apply parity_original_historical_ungated_fixedEU_zero_without_support434
  intro hh
  exact hBad ⟨u,hu,hh.1,hh.2⟩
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
/-- The COMPLETE actual corrected ungated signed Cauchy h=-2
cofactor pair is zero outside the genuine TWO endpoint B509 natural
prime-slot source carrier. This justifies restricting all later
signed k/Z/χ Fourier sums to the REAL SOURCE image, not a fabricated
formal support or positive majorant. -/
theorem parity_original_historical_ungated_pair_zero_without_physical_N434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e n m mp : ℕ)
    (hBad : ¬parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n) :
    ((α m * parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y e n m) *
      star (α mp * parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n mp))=0 := by
  have hNot : ¬(parityOriginalHistoricalUngatedPhysicalValidM434Four
      d L band slot δ Y e m n ∧
    parityOriginalHistoricalUngatedPhysicalValidM434Four
      d L band slot δ Y e mp n) := by
    intro hh
    exact hBad ((parity_original_historical_ungated_physical_valid_iff_two_rows434_four
      d L band slot δ Y e m mp n).mpr hh)
  by_cases hm : parityOriginalHistoricalUngatedPhysicalValidM434Four
      d L band slot δ Y e m n
  · have hmp : ¬parityOriginalHistoricalUngatedPhysicalValidM434Four
        d L band slot δ Y e mp n := by
      intro hvalid
      exact hNot ⟨hm,hvalid⟩
    have hz := parity_original_historical_ungated_Cauchy_ENM_zero_without_support434_four
      d L band slot δ ξ rho signed Y e n mp hmp
    rw [hz]
    simp
  · have hz := parity_original_historical_ungated_Cauchy_ENM_zero_without_support434_four
      d L band slot δ ξ rho signed Y e n m hm
    rw [hz]
    simp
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
/-- EXACT original corrected UNGATED Parity(4.10)--(4.13) h=-2
signed physical pair source on arbitrary (e,n,m,m') after
replacing original allocated-Q shortcut by genuine a_v(u/e)
BEFORE Cauchy. This is precisely the offdiagonal pair in the
NATURAL full odd-e positive Gram, not the former gated one. -/
def parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e n m mp : ℕ) : ℂ :=
  (α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
    d L band slot δ ξ rho signed Y e n m) *
  star (α mp*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
    d L band slot δ ξ rho signed Y e n mp)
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
/-- The ACTUAL new full odd-e signed source pair is ZERO unless both
natural e|u and e|u', u=m*n-2,u'=m'*n-2 positive original H0
prime-slot carriers contain the source ordinary_P(u/e).
There is no Pfree-e source gate. This removes all imaginary support
terms before 3D Fourier or χ and does not use any cancellation. -/
theorem parity_original_historical_ungated_offdiag_zero_without_physical_n434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e n m mp : ℕ)
    (hBad : ¬parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n) :
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho α signed Y e n m mp=0 := by
  exact parity_original_historical_ungated_pair_zero_without_physical_N434_four
    d L band slot δ ξ rho α signed Y e n m mp hBad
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
/-- Corrected ungated original source offdiagonal at fixed odd e
and distinct m,m' is ZERO when the arbitrary formal integer
quotient k=(m'-m)/e is zero: a real physical event would instead
force the exact nonzero determinant m'-m=e*k, an impossibility.
This is essential for correct χ modulus q=2|k| in Parity(2.6).
It does not assume e Pfree or any source k-window bound. -/
theorem parity_original_historical_ungated_zero_k_physical_source_vanishes434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e n m mp : ℕ) (he : Odd e) (hne : m≠mp)
    (hkZero : parityOriginalHistoricalOffdiagK434Four e m mp=0) :
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho α signed Y e n m mp=0 := by
  by_cases hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n
  · have hReal := parity_original_historical_ungated_physical_valid_k_z434_four
      d L band slot δ Y e m mp n he hne hValid
    dsimp only at hReal
    exact False.elim (hReal.1 hkZero)
  · exact parity_original_historical_ungated_offdiag_zero_without_physical_n434_four
      d L band slot δ ξ rho α signed Y e n m mp hValid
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
/-- CORRECTED ungated physical ORIGINAL Parity(4.13) true canonical z
source, at fixed arbitrary all-odd e,m,m' and real B509 n source:
only natural e|u,e|u' and vStar=ordinaryP(u/e) H0 actual support,
NOT the old e*vStar=ordinaryP(u) Pfree-e gate. A source term at
z is retained iff at least one actual n has those two original
prime-slot source supports and canonical z=m'*(mn-2)/e. -/
def parityOriginalHistoricalUngatedPhysicalValidZSupport434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (parityOriginalHistoricalCanonicalZSupport434Four e m mp J).filter
    (fun z => ((parityOriginalHistoricalCanonicalZNFibre434Four e m mp J z).filter
      (parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot δ Y e m mp)).Nonempty)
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
/-- Exact complex SOURCE ungated n filter: all nonphysical n vanish
by their complete natural a_v(u/e) original B509 endpoints. -/
theorem parity_original_historical_ungated_weighted_N_source_filter_exact434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e m mp : ℕ) (w : ℕ → ℂ) (J : Finset ℕ) :
    (∑n∈J,w n*parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
       d L band slot δ ξ rho α signed Y e n m mp) =
    ∑n∈J.filter
      (parityOriginalHistoricalUngatedPhysicalValidN434Four d L band slot δ Y e m mp),
      w n*parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot δ ξ rho α signed Y e n m mp := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hv : parityOriginalHistoricalUngatedPhysicalValidN434Four
    d L band slot δ Y e m mp n
  · simp only [if_pos hv]
  · have hh := parity_original_historical_ungated_offdiag_zero_without_physical_n434_four
      d L band slot δ ξ rho α signed Y e n m mp hv
    simp [hv,hh]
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
/-- The source-signed weighted original n -> z image reindex, with
every actual e,n smooth weight STILL INSIDE the unique n fibre.
It does not incorrectly pull eta_n(n/V) outside the source z sum. -/
theorem parity_original_historical_ungated_weighted_z_source_filter_exact434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (α : ℕ → ℂ) (signed : Bool)
    (Y e m mp : ℕ) (w : ℕ → ℂ) (J : Finset ℕ) :
    (∑z∈parityOriginalHistoricalCanonicalZSupport434Four e m mp J,
      ∑n∈parityOriginalHistoricalCanonicalZNFibre434Four e m mp J z,
        w n*parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho α signed Y e n m mp) =
    ∑z∈parityOriginalHistoricalUngatedPhysicalValidZSupport434Four
        d L band slot δ Y e m mp J,
      ∑n∈(parityOriginalHistoricalCanonicalZNFibre434Four e m mp J z).filter
        (parityOriginalHistoricalUngatedPhysicalValidN434Four d L band slot δ Y e m mp),
        w n*parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
          d L band slot δ ξ rho α signed Y e n m mp := by
  classical
  let NF : ℕ → Finset ℕ :=
    parityOriginalHistoricalCanonicalZNFibre434Four e m mp J
  let V : ℕ → Prop :=
    parityOriginalHistoricalUngatedPhysicalValidN434Four d L band slot δ Y e m mp
  have hOne (z : ℕ) :
    (∑n∈NF z,w n*parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
       d L band slot δ ξ rho α signed Y e n m mp) =
    ∑n∈(NF z).filter V,
      w n*parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot δ ξ rho α signed Y e n m mp :=
    parity_original_historical_ungated_weighted_N_source_filter_exact434_four
      d L band slot δ ξ rho α signed Y e m mp w (NF z)
  calc
    _ = ∑z∈parityOriginalHistoricalCanonicalZSupport434Four e m mp J,
        ∑n∈(NF z).filter V,
          w n*parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
            d L band slot δ ξ rho α signed Y e n m mp := by
      apply Finset.sum_congr rfl
      intro z hz
      exact hOne z
    _ = ∑z∈parityOriginalHistoricalCanonicalZSupport434Four e m mp J,
        if ((NF z).filter V).Nonempty then
          (∑n∈(NF z).filter V,
            w n*parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
              d L band slot δ ξ rho α signed Y e n m mp) else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hv : ((NF z).filter V).Nonempty
      · simp only [if_pos hv]
      · have hempty : (NF z).filter V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
        simp [hv,hempty]
    _ = _ := by
      unfold parityOriginalHistoricalUngatedPhysicalValidZSupport434Four
      rw [Finset.sum_filter]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 22000000
/-- SOURCE-correct original full all-odd e×n h=-2 SIGNED
UN-GATED k,z physical reindex: all full-odd e (including Pbad e)
use their NATURAL a_v(u/e) B509 H0 prime slots, not the old
selected-Q e*vStar=ordinary_P(u) shortcut. Unpopulated source
n and z vanish exactly, and canonical k=0 is excluded only after
proving its physical impossibility for odd e and m≠m'.
This is the first exact signed k/Z reindex of the CORRECTED original
Parity(4.10) source, and does NOT itself assert the 4.17 saving. -/
def parityOriginalHistoricalUngatedWeightedExtendedPhysicalKZ434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ) : ℂ :=
  ∑e∈Eenv,
    ∑m∈K,
      ∑k∈parityOriginalHistoricalNonzeroKSupport434Four e m K,
        ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
          ∑z∈parityOriginalHistoricalUngatedPhysicalValidZSupport434Four
            d L band slot δ Y e m mp Nenv,
            ∑n∈(parityOriginalHistoricalCanonicalZNFibre434Four e m mp Nenv z).filter
              (parityOriginalHistoricalUngatedPhysicalValidN434Four d L band slot δ Y e m mp),
              ((w e n:ℝ):ℂ) *
              parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
                d L band slot δ ξ rho α signed Y e n m mp
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 22000000
theorem parity_original_historical_ungated_weighted_full_odd_offdiag_k_z_exact434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ)
    (hOdd : ∀ e∈Eenv, Odd e) :
    parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
      d L band slot δ ξ rho K Eenv Nenv α signed Y w =
    parityOriginalHistoricalUngatedWeightedExtendedPhysicalKZ434Four
      d L band slot δ ξ rho K Eenv Nenv α signed Y w := by
  let Q := Eenv
  let F : ℕ → ℕ → ℕ → ℕ → ℂ := fun e n m mp =>
    ((w e n:ℝ):ℂ) *
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot δ ξ rho α signed Y e n m mp
  have hPoint (e n m mp : ℕ) :
      ((w e n:ℝ):ℂ) *
      ((α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m) *
       star (α mp*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n mp)) = F e n m mp := by
    rfl
  have hZero (e n m : ℕ) (he : e∈Q) :
      (∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K 0,F e n m mp)=0 := by
    apply Finset.sum_eq_zero
    intro mp hmp
    have hp := Finset.mem_filter.mp hmp
    have hne : m≠mp := (Finset.mem_erase.mp hp.1).1.symm
    have hz := parity_original_historical_ungated_zero_k_physical_source_vanishes434_four
      d L band slot δ ξ rho α signed Y e n m mp
      (hOdd e he) hne hp.2
    dsimp [F]
    rw [hz,mul_zero]
  unfold parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
    parityOriginalHistoricalUngatedWeightedExtendedPhysicalKZ434Four
  simp_rw [Finset.mul_sum]
  change (∑e∈Q,∑n∈Nenv,∑m∈K,∑mp∈K.erase m,
      ((w e n:ℝ):ℂ)*
      ((α m*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m)*
       star (α mp*parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n mp))) = _
  calc
    _ = ∑e∈Q,∑n∈Nenv,∑m∈K,∑mp∈K.erase m,F e n m mp := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro mp hmp
      exact hPoint e n m mp
    _ = ∑e∈Q,∑n∈Nenv,∑m∈K,
        ∑k∈parityOriginalHistoricalKSupport434Four e m K,
          ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,F e n m mp := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      exact parity_original_historical_cofactor_sum_eq_k_fibres434_four e m K (F e n m)
    _ = ∑e∈Q,∑n∈Nenv,∑m∈K,
        ∑k∈parityOriginalHistoricalNonzeroKSupport434Four e m K,
          ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,F e n m mp := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      let S := parityOriginalHistoricalKSupport434Four e m K
      let H : ℤ → ℂ := fun k =>
        ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,F e n m mp
      change (∑k∈S,H k)=(∑k∈S.filter (·≠0),H k)
      calc
        _ = ∑k∈S,if k≠0 then H k else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases h : k=0
          · subst k
            simpa only [if_neg (by decide : ¬ ((0:ℤ) ≠ 0))] using (hZero e n m he)
          · simp [h]
        _ = _ := by rw [Finset.sum_filter]
    _ = ∑e∈Q,∑m∈K,
        ∑k∈parityOriginalHistoricalNonzeroKSupport434Four e m K,
          ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
            ∑z∈parityOriginalHistoricalCanonicalZSupport434Four e m mp Nenv,
              ∑n∈parityOriginalHistoricalCanonicalZNFibre434Four e m mp Nenv z,
              F e n m mp :=
      parity_original_historical_k_then_z_source_reindex434_four Q K Nenv F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro mp hmp
      exact parity_original_historical_ungated_weighted_z_source_filter_exact434_four
        d L band slot δ ξ rho α signed Y e m mp
        (fun n => ((w e n:ℝ):ℂ)) Nenv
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
/-- TRUE corrected Parity §4.14 ungated source pullback at physical
m*n=e*v+2, m'*n=e*v'+2, with source u>0, e|u and original
B509 Vstar=ordinary_P(u/e) support. This is the original h=-2,
full r20 two-coordinate identity INCLUDING +2/(U*V)*exp(-t1)
from the genuine shared n; it holds even when e contains group-P
prime factors. Neither the previous source Q-selected e nor its
e*vStar=ordinary_P(u) shortcut appears. The exact canonical k and
z are used in all three source log coordinates. -/
theorem parity_original_historical_ungated_source_log_cutoff_pullbacks434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) (he : Odd e) (hneq : m≠mp)
    (hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n)
    (U E V Z : ℝ) (hU : 0<U) (hE : 0<E)
    (hV : 0<V) (hZ : 0<Z) :
    let k := parityOriginalHistoricalOffdiagK434Four e m mp
    let z := parityOriginalHistoricalCanonicalZ434Four e m mp n
    let t1 := Real.log ((m:ℝ)/U)
    let t2 := Real.log ((mp:ℝ)/U)
    let t3 := Real.log ((z:ℝ)/Z)
    (e:ℝ)/E=(U/((((8*k:ℤ)):ℝ)*E))*(Real.exp t2-Real.exp t1) ∧
    (n:ℝ)/V=((8*Z)/(((8*k:ℤ):ℝ)*U*(2*V)))*Real.exp t3 *
      (Real.exp (-t1)-Real.exp (-t2))+
      (2/(U*(2*V)))*Real.exp (-t1) := by
  dsimp only
  obtain ⟨u,hu,up,hup,hDiv,hDivp,hVS,hVPS⟩ := hValid
  have hm : 0 < m := (Finset.mem_filter.mp hu).2.1
  have hmp : 0 < mp := (Finset.mem_filter.mp hup).2.1
  have hmn : m*n=4*u+1 := (Finset.mem_filter.mp hu).2.2.2.1
  have hUeq : u=e*(u/e) := (Nat.mul_div_cancel_left' hDiv).symm
  have hZeq : parityOriginalHistoricalCanonicalZ434Four e m mp n=mp*(u/e) := by
    unfold parityOriginalHistoricalCanonicalZ434Four parityOriginalHistoricalCanonicalV434Four
    have hMN : m*n-1=4*u := by omega
    rw [hMN,Nat.mul_div_mul_left u e (by norm_num : 0 < 4)]
  have hEz : e*parityOriginalHistoricalCanonicalZ434Four e m mp n=mp*u := by
    calc
      _ = e*(mp*(u/e)) := by rw [hZeq]
      _ = mp*(e*(u/e)) := by ring
      _ = mp*u := by rw [←hUeq]
  have hPhys := parity_original_historical_ungated_physical_valid_k_z434_four
    d L band slot δ Y e m mp n he hneq
    ⟨u,hu,up,hup,hDiv,hDivp,hVS,hVPS⟩
  dsimp only at hPhys
  obtain ⟨hk,hz,hzp,hDet,hZShift⟩ := hPhys
  constructor
  · exact parity_original_historical_log_dyadic_e_pullback434_four
      U E e m mp (8*parityOriginalHistoricalOffdiagK434Four e m mp)
      hU hE hm hmp (mul_ne_zero (by norm_num) hk) hDet
  · exact parity_original_historical_log_dyadic_n_pullback434_four
      U V Z e m mp n u (parityOriginalHistoricalCanonicalZ434Four e m mp n)
      (parityOriginalHistoricalOffdiagK434Four e m mp)
      hU hV hZ hm hmp hz hk hmn hDet hEz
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
set_option maxHeartbeats 21000000
/-- True corrected UNGATED original Parity (4.14) physical eta_e(e/E)
eta_n(n/V) logarithmic pullback including exact h=-2 correction
and true k=(m'-m)/e, no selected-Q/Pfree e gate. -/
theorem parity_original_historical_ungated_supported_eta_e_eta_n_pullback434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) (he : Odd e) (hneq : m≠mp)
    (hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n)
    (U E V Z : ℝ) (hU : 0 < U) (hE : 0 < E)
    (hV : 0 < V) (hZ : 0 < Z)
    (etaE etaN : ℝ → ℂ) :
    let k := parityOriginalHistoricalOffdiagK434Four e m mp
    let z := parityOriginalHistoricalCanonicalZ434Four e m mp n
    let t1 := Real.log ((m:ℝ)/U)
    let t2 := Real.log ((mp:ℝ)/U)
    let t3 := Real.log ((z:ℝ)/Z)
    etaE ((e:ℝ)/E)*etaN ((n:ℝ)/V) =
      etaE ((U/((((8*k:ℤ)):ℝ)*E))*(Real.exp t2-Real.exp t1)) *
      etaN (((8*Z)/(((8*k:ℤ):ℝ)*U*(2*V)))*Real.exp t3 *
        (Real.exp (-t1)-Real.exp (-t2))+
        (2/(U*(2*V)))*Real.exp (-t1)) := by
  dsimp only
  have hOriginal := parity_original_historical_ungated_source_log_cutoff_pullbacks434_four
    d L band slot δ Y e m mp n he hneq hValid U E V Z hU hE hV hZ
  dsimp only at hOriginal
  rw [hOriginal.1,hOriginal.2]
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
set_option maxHeartbeats 21000000
/-- True 3D Schwartz source at ORIGINAL natural ungated e|u,
vs=ordinary_P(u/e) B509 real endpoints, valid also for e with
original P-group primes. No Fourier truncation assumed. -/
theorem parity_original_historical_ungated_source_eta_equals_euclidean_3d434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) (he : Odd e) (hneq : m≠mp)
    (hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n)
    (U E V Z : ℝ) (hU : 0 < U) (hE : 0 < E)
    (hV : 0 < V) (hZ : 0 < Z)
    (buf etaE etaN : ℝ → ℂ)
    (a b : ℝ)
    (hBufSmooth : ContDiff ℝ ∞ buf)
    (hEtaESmooth : ContDiff ℝ ∞ etaE)
    (hEtaNSmooth : ContDiff ℝ ∞ etaN)
    (hBufSupport : ∀ t : ℝ, buf t ≠ 0 → a ≤ t ∧ t ≤ b) :
    parityOriginalHistoricalPulledEuclidean3D434 U E (2*V) (8*Z)
      (8*parityOriginalHistoricalOffdiagK434Four e m mp)
      buf etaE etaN a b hBufSmooth hEtaESmooth hEtaNSmooth hBufSupport
      (parityOriginalHistoricalRealLogTriple434 U Z m mp
         (parityOriginalHistoricalCanonicalZ434Four e m mp n)) =
      buf (Real.log ((m:ℝ)/U)) * buf (Real.log ((mp:ℝ)/U)) *
      buf (Real.log ((parityOriginalHistoricalCanonicalZ434Four e m mp n:ℕ)/Z)) *
      (etaE ((e:ℝ)/E)*etaN ((n:ℝ)/V)) := by
  let k := parityOriginalHistoricalOffdiagK434Four e m mp
  let z := parityOriginalHistoricalCanonicalZ434Four e m mp n
  have hEta := parity_original_historical_ungated_supported_eta_e_eta_n_pullback434_four
    d L band slot δ Y e m mp n he hneq hValid U E V Z hU hE hV hZ
    etaE etaN
  dsimp only at hEta
  rw [parity_original_historical_pulled_euclidean_3d_apply434]
  unfold parityOriginalHistoricalPulledBuffered3D434
    parityOriginalHistoricalPulledCutoff3D434
    parityOriginalHistoricalEtaELogArg434
    parityOriginalHistoricalEtaNLogArg434
    parityOriginalHistoricalRealLogTriple434
  simp only [ContinuousLinearEquiv.apply_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  dsimp [Matrix.vecHead, Matrix.vecTail]
  rw [← hEta]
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
set_option maxHeartbeats 23500000
/-- Genuine full-odd source B509 natural e|u original H0 physical
k/Z carrier, χ-weighted true h=-2 signed α/ε/W1 coefficient, and
exact 3D Fourier transform of actual smoothed η_eη_n SOURCE for
any e including group P factors. All finite physical q=(m',n)
are sourced from the new ungated 4.10 Cauchy, never imported from
the old selected-Q Pfree-e carrier. -/
def parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) (Z : ℕ) :
    Finset (ℕ × ℕ) :=
  ((parityOriginalHistoricalKPrimeFibre434Four e m K k).product J).filter
    (fun q =>
      parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot δ Y e m q.1 q.2 ∧
      0 < parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2 ∧
      parityOriginalHistoricalActualZDyadicScale434
        (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2) = Z)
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
set_option maxHeartbeats 18000000
/-- True corrected natural UNGATED physical original h=-2
B509 source e,m,m' with two positive endpoint u,u' and H0,
canonical signed k=(m'-m)/e exactly, and k-fibre cofactor m'
UNIQUE even if original e has P-group prime divisors. Source
N and z may have multiple terms but unique m' for one e,m,k.
No arbitrary signed-complex subset majorization or original
selected-Q e prime-free shortcut is used. -/
theorem parity_original_historical_ungated_physical_k_exact_cofactor_shift434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) (he : Odd e) (hneq : m≠mp)
    (hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n) :
    (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*parityOriginalHistoricalOffdiagK434Four e m mp) := by
  have hActual := parity_original_historical_ungated_physical_valid_k_z434_four
    d L band slot δ Y e m mp n he hneq hValid
  dsimp only at hActual
  exact hActual.2.2.2.1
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
/-- Original full odd-e corrected natural Parity(4.10) real h=-2
Q/B509 physical k,m',n events partition into their GENUINE
binary Z image with exact 1:1 finite SOURCE cofactor and n entries.
No e P-free gate, no imaginary Z and no complex-subset inequality.
The new full odd-e SOURCE valid n determines positive z and z+2k. -/
def parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) : Finset (ℕ×ℕ) :=
  ((parityOriginalHistoricalKPrimeFibre434Four e m K k).product J).filter
    (fun q => parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m q.1 q.2)
end Green64Analytic.Parity
end
end
