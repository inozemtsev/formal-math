module

public import Green64.Library.Sieve.Foundations.Part025
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part023

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part025` to the shift 4u+1.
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
set_option maxHeartbeats 18000000
/-- For the shift 4u+1 the character modulus carries 8k; one more
logarithmic power absorbs the factor 8 once L ≥ 8. -/
theorem parity_eight_k_bound434_four (L Ck : ℝ) (hL : 8 ≤ L) (k : ℤ)
    (hk : (k.natAbs:ℝ) ≤ L^Ck) :
    ((8*k).natAbs:ℝ) ≤ L^(Ck+1) := by
  have hLp : 0 < L := by linarith
  have h8 : (8*k).natAbs = 8*k.natAbs := by rw [Int.natAbs_mul]; rfl
  rw [h8, Real.rpow_add hLp, Real.rpow_one]
  push_cast
  have hpow : 0 ≤ L^Ck := Real.rpow_nonneg hLp.le _
  nlinarith

/-- Coprimality to 8k gives coprimality to 2k. -/
theorem parity_coprime_two_k_of_eight_k434_four (m : ℕ) (k : ℤ)
    (hCop : m.Coprime (8*k).natAbs) : m.Coprime (2*k).natAbs := by
  apply Nat.Coprime.coprime_dvd_right _ hCop
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.mul_dvd_mul_right (by norm_num) _

/-- REVERSE SHARED-N ARITHMETIC for the shift 4u+1. From z=m'v,
z+2k=mv', m'-m=8ek and gcd(m,8k)=1 there is one integer n with
mn=4ev+1 and m'n=4ev'+1. -/
theorem parity_original_historical_reverse_shared_n_from_417434_four
    (m mp e v vp : ℕ) (k : ℤ)
    (hm : 0 < m) (hCop : m.Coprime (8*k).natAbs)
    (hDet : (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k))
    (hShift : (mp:ℤ)*(v:ℤ)+2*k=(m:ℤ)*(vp:ℤ)) :
    ∃ n : ℕ, m*n=4*(e*v)+1 ∧ mp*n=4*(e*vp)+1 := by
  have hCross : (m:ℤ)*((vp:ℤ)-(v:ℤ)) =
      (2*k)*(4*((e:ℤ)*(v:ℤ))+1) := by
    linear_combination (v:ℤ)*hDet - hShift
  have hDivInt : (m:ℤ) ∣ (2*k)*(4*((e:ℤ)*(v:ℤ))+1) :=
    ⟨(vp:ℤ)-(v:ℤ),hCross.symm⟩
  have hCop2 := parity_coprime_two_k_of_eight_k434_four m k hCop
  have hCopInt : IsCoprime (m:ℤ) (2*k) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs]
    simpa only [Int.natAbs_natCast] using hCop2.gcd_eq_one
  have hDivInt' : (m:ℤ) ∣ 4*((e:ℤ)*(v:ℤ))+1 :=
    hCopInt.dvd_of_dvd_mul_left hDivInt
  have hDiv : m ∣ 4*(e*v)+1 := by
    exact Int.natCast_dvd_natCast.mp (by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hDivInt')
  obtain ⟨n,hn⟩ := hDiv
  have hN : m*n=4*(e*v)+1 := hn.symm
  have hNInt : (m:ℤ)*(n:ℤ)=4*((e:ℤ)*(v:ℤ))+1 := by exact_mod_cast hN
  have hSecondInt : (m:ℤ)*((mp:ℤ)*(n:ℤ)-(4*((e:ℤ)*(vp:ℤ))+1))=0 := by
    linear_combination (mp:ℤ)*hNInt + 4*(e:ℤ)*hShift + hDet
  have hMNz : (m:ℤ)≠0 := by exact_mod_cast hm.ne'
  have hSecond : (mp:ℤ)*(n:ℤ)=4*((e:ℤ)*(vp:ℤ))+1 := by
    have hh := (mul_eq_zero.mp hSecondInt).resolve_left hMNz
    exact sub_eq_zero.mp hh
  refine ⟨n,hN,?_⟩
  exact_mod_cast hSecond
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
set_option maxHeartbeats 19000000
/-- REVERSE ARITHMETIC OF THE ACTUAL ORIGINAL Parity(4.17)
TWO-PRIME-SLOT DIVISOR PAIR. Given positive z,z'=z+2k and
cofactors m'|ordinary_P(z), m|ordinary_P(z') and the original
nonzero-det e from m'-m=e*k, with gcd(m,k)=1, the genuine
physical v=z/m', v'=z'/m are positive INTEGERS and the SAME
physical n exists at both shifted source endpoints:

  z=m'v, z'=mv',  mn=e v+2, m'n=e v'+2.

No hypothetical source physical n or enlarged m/m' or prime-slot
support is assumed. This is the genuine *converse arithmetic*
missing from the source-to-B633 carrier inclusion proof. To get
complete equality with the SOURCE finite sum one still must
recover selected e/n dyad, P/Q gates, and the allowed smooth
z-window, plus character orthogonality for the odd e residue. -/
theorem parity_original_historical_reverse_417_divisor_pair_to_source_n434_four
    (P : Finset ℕ) (m mp e z zp : ℕ) (k : ℤ)
    (hm : 0 < m) (hmp : 0 < mp) (hz : 0 < z) (hzp : 0 < zp)
    (hDet : (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k))
    (hShift : (z:ℤ)+2*k=(zp:ℤ))
    (hCop : m.Coprime (8*k).natAbs)
    (hDivMp : mp ∣ sourceOriginalOrdinaryPart P z)
    (hDivM : m ∣ sourceOriginalOrdinaryPart P zp) :
    ∃ v vp n : ℕ,
      0 < v ∧ 0 < vp ∧ z=mp*v ∧ zp=m*vp ∧
      m*n=4*(e*v)+1 ∧ mp*n=4*(e*vp)+1 := by
  have hZFactor := source_original_ordinary_times_P_part P z hz.ne'
  have hZpFactor := source_original_ordinary_times_P_part P zp hzp.ne'
  have hZDiv : mp ∣ z :=
    hDivMp.trans ⟨sourceOriginalPPrimePart P z,hZFactor.symm⟩
  have hZpDiv : m ∣ zp :=
    hDivM.trans ⟨sourceOriginalPPrimePart P zp,hZpFactor.symm⟩
  obtain ⟨v,hZ⟩ := hZDiv
  obtain ⟨vp,hZp⟩ := hZpDiv
  have hv : 0 < v := by
    have hh : 0 < mp*v := by rw [←hZ]; exact hz
    exact Nat.pos_of_mul_pos_left hh
  have hvp : 0 < vp := by
    have hh : 0 < m*vp := by rw [←hZp]; exact hzp
    exact Nat.pos_of_mul_pos_left hh
  have hShiftV : (mp:ℤ)*(v:ℤ)+2*k=(m:ℤ)*(vp:ℤ) := by
    have hzi : (z:ℤ)=(mp:ℤ)*(v:ℤ) := by exact_mod_cast hZ
    have hzpi : (zp:ℤ)=(m:ℤ)*(vp:ℤ) := by exact_mod_cast hZp
    rw [hzi,hzpi] at hShift
    exact hShift
  obtain ⟨n,hn,hnp⟩ := parity_original_historical_reverse_shared_n_from_417434_four
    m mp e v vp k hm hCop hDet hShiftV
  exact ⟨v,vp,n,hv,hvp,hZ,hZp,hn,hnp⟩
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 16000000
/-- The actual moving SOURCE e-window positive weight support,
not the original sparse selected-Q band, forces a true canonical
nonzero physical k to be polynomial in L after full odd-e/n
positive Cauchy enlargement. EXACT explicit cost 2L^(K0+88),
with no assumption that selected e belongs to original Q tuple.

The argument is the genuine determinant m'-m=e*k, m,m'∈[U,2U),
E=U L^-K0 and eta_e(e/E)≠0. No character mask or desired
Parity (4.17) bound is used. -/
theorem parity_original_historical_full_odd_eta_e_physical_k_bound434_four
    (L U E K0 : ℝ) (e m mp : ℕ) (k : ℤ)
    (hL : 8≤L) (hU : 0<U)
    (hScale : E=U*L^(-K0))
    (hNonzero : parityOriginalHistoricalDyadicEtaEAtLReal434
      L hL ((e:ℝ)/E)≠0)
    (hmLo : U≤(m:ℝ)) (hmHi : (m:ℝ)<2*U)
    (hmpLo : U≤(mp:ℝ)) (hmpHi : (mp:ℝ)<2*U)
    (hShift : (mp:ℤ)-(m:ℤ)=(e:ℤ)*k) :
    (k.natAbs:ℝ) < 2*L^(K0+88) := by
  have hLp : 0<L := by linarith
  have hE : 0<E := by
    rw [hScale]
    exact mul_pos hU (Real.rpow_pos_of_pos hLp _)
  have heLower := parity_original_historical_full_odd_eta_e_nonzero_lower434
    L E hL hE e hNonzero
  have hInverse : L^(-(K0+88))*L^(K0+88)=1 := by
    rw [←Real.rpow_add hLp]
    simp
  have hLower : (U*L^(-(K0+88)))/2 < (e:ℝ) := by
    have hp : L^(-K0)*L^(-88:ℝ)=L^(-(K0+88)) := by
      rw [←Real.rpow_add hLp]
      congr 1
      ring
    calc
      _ = (U*L^(-K0))*L^(-88:ℝ)/2 := by rw [←hp]; ring
      _ = E*L^(-88:ℝ)/2 := by rw [hScale]
      _ < (e:ℝ) := heLower
  have hePos : 0<(e:ℝ) :=
    (by positivity : 0<(U*L^(-(K0+88)))/2).trans hLower
  have hDiff : |(mp:ℝ)-(m:ℝ)|<U := by
    apply abs_lt.mpr
    constructor <;> linarith
  have hShiftR : (mp:ℝ)-(m:ℝ)=(e:ℝ)*(k:ℝ) := by
    exact_mod_cast hShift
  have hKReal : |(k:ℝ)|=(k.natAbs:ℝ) := by
    simp only [Nat.cast_natAbs,Int.cast_abs]
  have hProduct : (e:ℝ)*(k.natAbs:ℝ)<U := by
    calc
      _ = |(e:ℝ)*(k:ℝ)| := by rw [abs_mul,abs_of_pos hePos,hKReal]
      _ = |(mp:ℝ)-(m:ℝ)| := by rw [hShiftR]
      _ < U := hDiff
  by_contra hkNeg
  have hkLarge : 2*L^(K0+88)≤(k.natAbs:ℝ) := le_of_not_gt hkNeg
  have hProdPos : 0<2*L^(K0+88) := by positivity
  have hLt : ((U*L^(-(K0+88)))/2)*(2*L^(K0+88))<
      (e:ℝ)*(2*L^(K0+88)) :=
    mul_lt_mul_of_pos_right hLower hProdPos
  have hLe : (e:ℝ)*(2*L^(K0+88))≤(e:ℝ)*(k.natAbs:ℝ) :=
    mul_le_mul_of_nonneg_left hkLarge hePos.le
  have hEq : ((U*L^(-(K0+88)))/2)*(2*L^(K0+88))=U := by
    calc
      _ = U*(L^(-(K0+88))*L^(K0+88)) := by ring
      _ = U := by rw [hInverse]; ring
  linarith [hLt,hLe,hProduct]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 16000000
/-- On L≥8, all nonzero moving η_e-supported historical k satisfy
|k|<L^(K0+89); the factor two of the smooth buffer has been
absorbed by ONE additional explicit logarithmic power. This is
the exact arithmetic input to the original source-independent
Parity (2.6) character mask and 4.17 q=2|k| legality. -/
theorem parity_original_historical_full_odd_k_bound_polylog434_four
    (L U E K0 : ℝ) (e m mp : ℕ) (k : ℤ)
    (hL : 8≤L) (hU : 0<U) (hScale : E=U*L^(-K0))
    (hw : parityOriginalHistoricalDyadicEtaEAtLReal434 L hL ((e:ℝ)/E)≠0)
    (hmLo : U≤(m:ℝ)) (hmHi : (m:ℝ)<2*U)
    (hmpLo : U≤(mp:ℝ)) (hmpHi : (mp:ℝ)<2*U)
    (hShift : (mp:ℤ)-(m:ℤ)=(e:ℤ)*k) :
    (k.natAbs:ℝ)<L^(K0+89) := by
  have hK := parity_original_historical_full_odd_eta_e_physical_k_bound434_four
    L U E K0 e m mp k hL hU hScale hw hmLo hmHi hmpLo hmpHi hShift
  have hLp : 0<L := by linarith
  have hBase : 0<L^(K0+88) := Real.rpow_pos_of_pos hLp _
  have hP : L^(K0+89)=L^(K0+88)*L := by
    have hh : K0+89=(K0+88)+1 := by ring
    rw [hh,Real.rpow_add hLp,Real.rpow_one]
  rw [hP]
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : (2:ℝ)≤L) hBase.le]
end Green64Analytic.Parity
end
end
