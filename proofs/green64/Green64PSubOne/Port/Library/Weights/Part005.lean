module

public import Green64.Library.Weights.Part005
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part003

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Weights.Part005` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 5000000
/-- True signed shift version; the Type-II mask modulus is exactly 2*|k|. -/
theorem parity_signed_shift_two_mask_coefficient_mass_le_one434_four
    (k : ℤ) (hk : k ≠ 0) :
    (∑ chi : DirichletCharacter ℂ (2*k.natAbs),
      ‖parityShiftTwoMaskCoefficient434 k.natAbs chi‖) ≤ 1 :=
  parity_shift_two_mask_coefficient_mass_le_one434 k.natAbs
    (Int.natAbs_pos.mpr hk)
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 6000000
/-- The literal original Parity (2.6) specialized to the signed actual h=-2
shift, valid for either positive or negative nonzero k. The original
ratio is mp/m modulo 2*abs(k), with m a unit as in the source's inverse
parametrization, and every coefficient is its exact totient Fourier term. -/
theorem parity_signed_shift_two_original_pair_fourier_expansion434_four
    (k : ℤ) (hk : k ≠ 0)
    (m mp : ZMod (2*k.natAbs)) (hm : IsUnit m) :
    (if (mp*m⁻¹).val ∈ b625ParityShiftTwoResidues434 k.natAbs then
      (1 : ℂ) else 0) =
      ∑ chi : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs chi * chi mp * star (chi m) :=
  parity_shift_two_mask_original_pair_fourier_expansion434 k.natAbs
    (Int.natAbs_pos.mpr hk) m mp hm
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
/-- Exact original Fourier reindex over arbitrary finite off-diagonal
cofactor pairs, preserving original m-unit condition at every row. -/
theorem parity_signed_shift_two_finite_pair_character_expansion434_four
    {I : Type} [DecidableEq I]
    (k : ℤ) (hk : k ≠ 0)
    (S : Finset I) (m mp : I → ZMod (2*k.natAbs))
    (hm : ∀ i ∈ S, IsUnit (m i)) (A : I → ℂ) :
    (∑ i ∈ S,
      A i * (if ((mp i)*(m i)⁻¹).val ∈
        b625ParityShiftTwoResidues434 k.natAbs then (1 : ℂ) else 0)) =
    ∑ chi : DirichletCharacter ℂ (2*k.natAbs),
      parityShiftTwoMaskCoefficient434 k.natAbs chi *
        (∑ i ∈ S, A i * chi (mp i) * star (chi (m i))) := by
  calc
    _ = ∑ i ∈ S,
      A i * (∑ chi : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs chi * chi (mp i) *
          star (chi (m i))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [parity_signed_shift_two_original_pair_fourier_expansion434_four k hk
          (m i) (mp i) (hm i hi)]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro chi hchi
      apply Finset.sum_congr rfl
      intro i hi
      ring
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 28000
/-- FULL signed original Parity (2.5) equivalence for EVERY k≠0:
the integer condition k | (m'-m) with odd signed quotient equals the
literal unit ratio mask T_{|k|,2}. Both original physical cofactors are
odd, and m remains a unit modulo the true Q=2|k|. -/
theorem parity_signed_k_original_integer_ratio_iff434_four
    (k : ℤ) (hk : k ≠ 0) (m mp : ℤ)
    (hm : Odd m) (hp : Odd mp)
    (hu : IsUnit (m : ZMod (2*k.natAbs))) :
    (((mp : ZMod (2*k.natAbs))*(m : ZMod (2*k.natAbs))⁻¹).val ∈
      b625ParityShiftTwoResidues434 k.natAbs) ↔
    (k ∣ mp-m ∧ Odd ((mp-m)/k)) := by
  exact (parity_positive_d_original_ratio_iff_odd_quotient434
    k.natAbs (Int.natAbs_pos.mpr hk) m mp hm hp hu).trans
      (parity_signed_k_odd_integer_quotient_natAbs434 k hk (mp-m)).symm
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 28000
/-- EXACT original Parity (2.5)-(2.6) for all signed nonzero k, with
original m,m' odd and the actual unit modulus Q=2|k|. Neither the
unit-ratio gate nor the odd integer quotient is silently discarded. -/
theorem parity_signed_k_original_integer_fourier_expansion434_four
    (k : ℤ) (hk : k ≠ 0) (m mp : ℤ)
    (hm : Odd m) (hp : Odd mp)
    (hu : IsUnit (m : ZMod (2*k.natAbs))) :
    (if k ∣ mp-m ∧ Odd ((mp-m)/k) then (1 : ℂ) else 0) =
      ∑ chi : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs chi *
          chi (mp : ZMod (2*k.natAbs)) *
          star (chi (m : ZMod (2*k.natAbs))) := by
  have hiff := parity_signed_k_original_integer_ratio_iff434_four k hk m mp hm hp hu
  have hite :
      (if k ∣ mp-m ∧ Odd ((mp-m)/k) then (1 : ℂ) else 0) =
      (if ((mp : ZMod (2*k.natAbs))*(m : ZMod (2*k.natAbs))⁻¹).val ∈
          b625ParityShiftTwoResidues434 k.natAbs then (1 : ℂ) else 0) := by
    by_cases h : k ∣ mp-m ∧ Odd ((mp-m)/k)
    · have hr := hiff.mpr h
      simp only [if_pos h,if_pos hr]
    · have hr : ¬ (((mp : ZMod (2*k.natAbs))*(m : ZMod (2*k.natAbs))⁻¹).val ∈
          b625ParityShiftTwoResidues434 k.natAbs) := fun hh => h (hiff.mp hh)
      simp only [if_neg h,if_neg hr]
  rw [hite]
  exact parity_signed_shift_two_original_pair_fourier_expansion434_four k hk
    (m : ZMod (2*k.natAbs)) (mp : ZMod (2*k.natAbs)) hu
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
/-- For mn = 4(ev)+1 the cofactor n is odd and shares no factor with e,
so n is coprime to 8e. -/
theorem parity_shift_two_original_e_n_coprime434_four
    (e m n v : ℕ)
    (hEq : m*n = 4*(e*v)+1) : (8*e).Coprime n := by
  have hn : Odd n := by
    have hmn : Odd (m*n) := by rw [hEq]; exact ⟨2*(e*v), by ring⟩
    exact (Nat.odd_mul.mp hmn).2
  have h8 : Nat.Coprime 8 n := by
    have h2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
    simpa using Nat.Coprime.pow_left 3 h2
  have he : e.Coprime n := by
    have hg1 : e.gcd n ∣ m*n := (Nat.gcd_dvd_right e n).mul_left m
    have hg2 : e.gcd n ∣ 4*(e*v) := ((Nat.gcd_dvd_left e n).mul_right v).mul_left 4
    rw [hEq] at hg1
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg2).mp hg1)
  exact Nat.Coprime.mul_left h8 he
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
/-- Parity (2.1)->(2.2) for the shift mn = 4u+1, u = ev. With odd e, v, v'
the signed k is DERIVED: m'-m = 8ek, v'-v = 2kn and the determinant is 2k,
so z = m'v and z' = mv' = z+2k keep the original shift form. -/
theorem parity_shift_two_original_forward_bilinear434_four
    (e m mp n v vp : ℕ) (he : Odd e) (hv : Odd v) (hvp : Odd vp)
    (h1 : m*n=4*(e*v)+1) (h2 : mp*n=4*(e*vp)+1)
    (hmneq : m ≠ mp) :
    ∃ k : ℤ, k ≠ 0 ∧
      ((mp : ℤ)-(m : ℤ)) = (e : ℤ)*(8*k) ∧
      ((vp : ℤ)-(v : ℤ)) = 2*k*(n : ℤ) ∧
      ((m : ℤ)*(vp : ℤ) - (mp : ℤ)*(v : ℤ)) = 2*k := by
  have hc : IsCoprime ((8*e : ℕ) : ℤ) (n : ℤ) :=
    (parity_shift_two_original_e_n_coprime434_four e m n v h1).isCoprime
  have heZ : (e : ℤ) ≠ 0 := by
    rcases he with ⟨t,ht⟩
    have he0 : e ≠ 0 := by omega
    exact_mod_cast he0
  have h1z : (m : ℤ)*(n : ℤ) = 4*((e : ℤ)*(v : ℤ))+1 := by exact_mod_cast h1
  have h2z : (mp : ℤ)*(n : ℤ) = 4*((e : ℤ)*(vp : ℤ))+1 := by exact_mod_cast h2
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (vp : ℤ) - (v : ℤ) = 2*w := by
    rcases hv with ⟨a, ha⟩
    rcases hvp with ⟨b, hb⟩
    exact ⟨(b : ℤ) - (a : ℤ), by rw [ha, hb]; push_cast; ring⟩
  have hdivProd : ((8*e : ℕ) : ℤ) ∣ ((mp : ℤ)-(m : ℤ))*(n : ℤ) :=
    ⟨w, by push_cast; linear_combination h2z - h1z + 4*(e : ℤ)*hw⟩
  obtain ⟨k,hk⟩ : ((8*e : ℕ) : ℤ) ∣ ((mp : ℤ)-(m : ℤ)) :=
    hc.dvd_of_dvd_mul_right hdivProd
  have hk' : ((mp : ℤ)-(m : ℤ)) = (e : ℤ)*(8*k) := by rw [hk]; push_cast; ring
  have hk0 : k ≠ 0 := by
    intro hz
    have hsame : (mp : ℤ)=(m : ℤ) := by
      rw [hz] at hk'
      linarith
    have hsamenat : mp=m := by exact_mod_cast hsame
    exact hmneq hsamenat.symm
  have hvrel : ((vp : ℤ)-(v : ℤ))=2*k*(n : ℤ) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℤ) ≠ 0) heZ)
    linear_combination (n : ℤ) * hk' - h2z + h1z
  have hdet : ((m : ℤ)*(vp : ℤ)-(mp : ℤ)*(v : ℤ))=2*k := by
    linear_combination (m : ℤ) * hvrel - (v : ℤ) * hk' + 2 * k * h1z
  exact ⟨k,hk0,hk',hvrel,hdet⟩
end Green64Analytic.Parity
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
/-- The FULL original Parity off-diagonal arithmetic mask (2.3)-(2.6)
for arbitrary finite integer m,m' cofactor pairs and ALL signed k!=0:
no ratio/character or odd quotient is dropped before summation. -/
theorem parity_signed_k_finite_integer_pair_fourier_expansion434_four
    {I : Type} [DecidableEq I]
    (k : ℤ) (hk : k ≠ 0)
    (S : Finset I) (m mp : I → ℤ)
    (hm : ∀ i ∈ S, Odd (m i))
    (hp : ∀ i ∈ S, Odd (mp i))
    (hu : ∀ i ∈ S, IsUnit ((m i : ℤ) : ZMod (2*k.natAbs)))
    (A : I → ℂ) :
    (∑ i ∈ S, A i *
      (if k ∣ mp i-m i ∧ Odd ((mp i-m i)/k) then (1 : ℂ) else 0)) =
    ∑ chi : DirichletCharacter ℂ (2*k.natAbs),
      parityShiftTwoMaskCoefficient434 k.natAbs chi *
      (∑ i ∈ S, A i * chi ((mp i : ℤ) : ZMod (2*k.natAbs)) *
        star (chi ((m i : ℤ) : ZMod (2*k.natAbs)))) := by
  calc
    _ = ∑ i ∈ S, A i *
      (if (((mp i : ℤ) : ZMod (2*k.natAbs)) *
          ((m i : ℤ) : ZMod (2*k.natAbs))⁻¹).val ∈
          b625ParityShiftTwoResidues434 k.natAbs then (1 : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiff := parity_signed_k_original_integer_ratio_iff434_four
        k hk (m i) (mp i) (hm i hi) (hp i hi) (hu i hi)
      by_cases h : k ∣ mp i-m i ∧ Odd ((mp i-m i)/k)
      · have hr := hiff.mpr h
        simp only [if_pos h,if_pos hr]
      · have hr : ¬ (((mp i : ℤ) : ZMod (2*k.natAbs)) *
            ((m i : ℤ) : ZMod (2*k.natAbs))⁻¹).val ∈
              b625ParityShiftTwoResidues434 k.natAbs := fun hh => h (hiff.mp hh)
        simp only [if_neg h,if_neg hr]
    _ = _ := parity_signed_shift_two_finite_pair_character_expansion434_four
      k hk S (fun i => ((m i : ℤ) : ZMod (2*k.natAbs)))
      (fun i => ((mp i : ℤ) : ZMod (2*k.natAbs))) hu A
end Green64Analytic.Parity
end
end
