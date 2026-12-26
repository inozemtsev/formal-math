module

public import Green64.Library.Sieve.Foundations.Part019
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part018

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part019` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 17000000
/-- Original actual source positive m,n,u gate for the shift 4u+1:
at fixed m,n there is at most ONE u with m*n=4*u+1. The odd-u condition
keeps the reserved cofactor v=u/e odd, so that the Type II pair shift
m*v'-m'*v is even. -/
def parityOriginalHistoricalFixedMNUSupport434Four
    (Y m n : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 Y).filter (fun u => 0 < m ∧ 0 < n ∧ m*n=4*u+1 ∧ Odd u)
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
set_option maxHeartbeats 17000000
theorem parity_original_historical_fixed_MN_source_u_card_le_one434_four
    (Y m n : ℕ) :
    (parityOriginalHistoricalFixedMNUSupport434Four Y m n).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu up hup
  have h1 := (Finset.mem_filter.mp hu).2.2.2.1
  have h2 := (Finset.mem_filter.mp hup).2.2.2.1
  omega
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
set_option maxHeartbeats 17000000
/-- Mixed eighth-moment bound along 4n+1, by AM-GM and injectivity
of n ↦ 4n+1. -/
theorem parity_four_mul_add_one_tau_four_product_sum434_four
    (S : Finset ℕ) (Y : ℕ) (hS : S ⊆ Finset.Ioc 0 Y)
    (hShift : ∀ n ∈ S, 4*n+1 ≤ Y) :
    (∑ n∈S,(n.divisors.card:ℝ)^4*((4*n+1).divisors.card:ℝ)^4) ≤
      (Y:ℝ)*(1+Real.log (Y:ℝ))^255 := by
  classical
  have hfirst : (∑ n∈S,(n.divisors.card:ℝ)^8) ≤
      (Y:ℝ)*(1+Real.log (Y:ℝ))^255 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun n hn hnot => by positivity)).trans (parity_tau_eight_counting434 Y)
  let f : ℕ → ℕ := fun n => 4*n+1
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb hab
    change 4*a+1 = 4*b+1 at hab
    omega
  have hsub : S.image f ⊆ Finset.Ioc 0 Y := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    have hh := hShift a ha
    rw [Finset.mem_Ioc]
    dsimp only [f]
    omega
  have hsecond : (∑ n∈S,((4*n+1).divisors.card:ℝ)^8) ≤
      (Y:ℝ)*(1+Real.log (Y:ℝ))^255 := by
    calc
      _ = ∑ n ∈ S.image f, (n.divisors.card:ℝ)^8 := by
        symm
        exact Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
      _ ≤ ∑ n ∈ Finset.Ioc 0 Y, (n.divisors.card:ℝ)^8 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn hnot => by positivity)
      _ ≤ _ := parity_tau_eight_counting434 Y
  have hpoint : (∑ n∈S,(n.divisors.card:ℝ)^4*((4*n+1).divisors.card:ℝ)^4) ≤
      ((∑ n∈S,(n.divisors.card:ℝ)^8)+
        (∑ n∈S,((4*n+1).divisors.card:ℝ)^8))/2 := by
    calc
      _ ≤ ∑ n∈S,((n.divisors.card:ℝ)^8+
          ((4*n+1).divisors.card:ℝ)^8)/2 := by
        apply Finset.sum_le_sum
        intro n hn
        nlinarith [sq_nonneg ((n.divisors.card:ℝ)^4-
          ((4*n+1).divisors.card:ℝ)^4)]
      _ = _ := by rw [←Finset.sum_div,Finset.sum_add_distrib]
  linarith

/-- Diagonal source moment along 4u+1: τ(u)^3·τ(4u+1) is paid by the
mixed eighth moment up to 4Y+1. -/
theorem parity_original_shift_two_tau_cube_times_shift_tau_moment434_four (Y : ℕ) :
    (∑ u ∈ Finset.Ioc 0 Y,
      (u.divisors.card:ℝ)^3 * ((4*u+1).divisors.card:ℝ)) ≤
      ((4*Y+1:ℕ):ℝ)*(1+Real.log ((4*Y+1:ℕ):ℝ))^255 := by
  let S : Finset ℕ := Finset.Ioc 0 Y
  have hS : S ⊆ Finset.Ioc 0 (4*Y+1) := by
    intro u hu
    have hmem := Finset.mem_Ioc.mp hu
    exact Finset.mem_Ioc.mpr ⟨hmem.1,by omega⟩
  have hShift : ∀ u∈S, 4*u+1 ≤ 4*Y+1 := by
    intro u hu
    have hmem := Finset.mem_Ioc.mp hu
    omega
  have hMoment := parity_four_mul_add_one_tau_four_product_sum434_four
    S (4*Y+1) hS hShift
  have hSmall : (∑ u∈S,
      (u.divisors.card:ℝ)^3*((4*u+1).divisors.card:ℝ)) ≤
      ∑ u∈S,(u.divisors.card:ℝ)^4*((4*u+1).divisors.card:ℝ)^4 := by
    apply Finset.sum_le_sum
    intro u hu
    have hu : 0<u := (Finset.mem_Ioc.mp hu).1
    have hCardU : 1 ≤ (u.divisors.card:ℝ) := by
      have hmem : 1∈u.divisors := Nat.mem_divisors.mpr
        ⟨one_dvd _,hu.ne'⟩
      have hp := Finset.card_pos.mpr ⟨1,hmem⟩
      exact_mod_cast hp
    have hCardV : 1 ≤ ((4*u+1).divisors.card:ℝ) := by
      have hmem : 1∈(4*u+1).divisors := Nat.mem_divisors.mpr
        ⟨one_dvd _,by omega⟩
      have hp := Finset.card_pos.mpr ⟨1,hmem⟩
      exact_mod_cast hp
    let a : ℝ := (u.divisors.card:ℝ)
    let b : ℝ := ((4*u+1).divisors.card:ℝ)
    have ha : a^3 ≤ a^4 := by
      have hzero : 0 ≤ a^3 := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hCardU) hzero]
    have hb : b ≤ b^4 := by
      have hzero : 0 ≤ b+b^2+b^3 := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hCardV) hzero]
    change a^3*b ≤ a^4*b^4
    exact mul_le_mul ha hb (by positivity) (by positivity)
  exact hSmall.trans hMoment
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
set_option maxHeartbeats 17000000
/-- The real ORIGINAL h=-2 diagonal over selected e, true n,m pairs
and singleton u=m*n-2 is EXACTLY the same finite arithmetic source
with u first and the genuine m*n=4*u+1 product fibre. No generic
Dirichlet-convolution replacement, no invented n or e support. -/
theorem parity_original_historical_diagonal_ENM_u_reindex434_four
    (Q K J : Finset ℕ) (Y : ℕ) (w : ℕ → ℝ) :
    (∑ e ∈ Q, ∑ n ∈ J, ∑ m ∈ K,
      ∑ u ∈ parityOriginalHistoricalFixedMNUSupport434Four Y m n,
        if e∣u then w u else 0) =
    ∑ u ∈ Finset.Ioc 0 Y,
      ∑ e ∈ Q, ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        if e∣u then (if Odd u then w u else 0) else 0 := by
  classical
  let U : Finset ℕ := Finset.Ioc 0 Y
  let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun e m n u =>
    if (0 < m ∧ 0 < n ∧ m*n=4*u+1) then
      (if e∣u then (if Odd u then w u else 0) else 0) else 0
  have hOne (e m n : ℕ) :
      (∑ u ∈ parityOriginalHistoricalFixedMNUSupport434Four Y m n,
          if e∣u then w u else 0) = ∑ u ∈ U,F e m n u := by
    unfold parityOriginalHistoricalFixedMNUSupport434Four U F
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u hu
    split_ifs <;> first | rfl | (exfalso; tauto)
  have hPairs (e u : ℕ) :
      (∑ n ∈ J, ∑ m ∈ K, F e m n u) =
      ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        if e∣u then (if Odd u then w u else 0) else 0 := by
    unfold parityOriginalShiftTwoPositivePairFibre434Four F
    rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact (Finset.sum_product K J (fun z : ℕ × ℕ =>
      if (0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2=4*u+1) then
        (if e∣u then (if Odd u then w u else 0) else 0) else 0)).symm
  calc
    _ = ∑ e ∈ Q, ∑ n ∈ J, ∑ m ∈ K, ∑ u ∈ U,F e m n u := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      exact hOne e m n
    _ = ∑ e ∈ Q, ∑ n ∈ J, ∑ u ∈ U, ∑ m ∈ K,F e m n u := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro n hn
      exact Finset.sum_comm
    _ = ∑ e ∈ Q, ∑ u ∈ U, ∑ n ∈ J, ∑ m ∈ K,F e m n u := by
      apply Finset.sum_congr rfl
      intro e he
      exact Finset.sum_comm
    _ = ∑ u ∈ U, ∑ e ∈ Q, ∑ n ∈ J, ∑ m ∈ K,F e m n u := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro e he
      exact hPairs e u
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
set_option maxHeartbeats 20000000
/-- Source arbitrary selected e support, actual h=-2 positive m*n=4*u+1
pairs, and true e|u constraint have at most tau(u)*tau(4*u+1) choices.
The original 20! labelled Q assignments do NOT cost a separate factor
in the positive Cauchy diagonal: only integer e and actual (m,n)
values are being counted. -/
theorem parity_original_historical_actual_e_and_pair_divisor_count434_four
    (Q K J : Finset ℕ) (Y : ℕ) (w : ℕ → ℝ)
    (hw : ∀ u∈Finset.Ioc 0 Y, 0 ≤ w u) :
    (∑ u∈Finset.Ioc 0 Y, ∑ e∈Q,
      ∑ z∈parityOriginalShiftTwoPositivePairFibre434Four K J u,
        if e∣u then w u else 0) ≤
    ∑ u∈Finset.Ioc 0 Y,
      ((u.divisors.card:ℝ)*((4*u+1).divisors.card:ℝ))*w u := by
  apply Finset.sum_le_sum
  intro u hu
  let D := Q.filter (fun e => e∣u)
  let P := parityOriginalShiftTwoPositivePairFibre434Four K J u
  have hE : D.card≤u.divisors.card := by
    apply Finset.card_le_card
    intro e he
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2,
      (Finset.mem_Ioc.mp hu).1.ne'⟩
  have hP : P.card≤(4*u+1).divisors.card :=
    parity_original_shift_two_positive_pair_card_le_tau434_four K J u
  have hSum : (∑ e∈Q, ∑ z∈P, if e∣u then w u else 0) =
      (D.card:ℝ)*(P.card:ℝ)*w u := by
    calc
      _ = ∑ e∈D, ∑ z∈P, w u := by
        unfold D
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hd : e∣u <;> simp [hd]
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
  change (∑ e∈Q,∑ z∈P,if e∣u then w u else 0) ≤
    (u.divisors.card:ℝ)*((4*u+1).divisors.card:ℝ)*w u
  rw [hSum]
  have hMult : (D.card:ℝ)*(P.card:ℝ) ≤
      (u.divisors.card:ℝ)*((4*u+1).divisors.card:ℝ) := by
    calc
      _ ≤ (u.divisors.card:ℝ)*(P.card:ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hE) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by exact_mod_cast hP) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right hMult (hw u hu)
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
/-- The CANONICAL integer k attached to the original Parity (4.13)
cofactor m,m' and selected Q integer e. The quotient is well-defined
as an integer even on non-physical input; its physical validity is
proven separately from the original two SOURCE product equations. -/
def parityOriginalHistoricalOffdiagK434Four (e m mp : ℕ) : ℤ :=
  ((mp:ℤ)-(m:ℤ))/(8*(e:ℤ))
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
/-- The actual historically derived offdiagonal k is uniquely equal
to its source cofactor quotient. No duplicate k assignment is possible
once e>0, and we do not presume the quotient a priori divides m'-m. -/
theorem parity_original_historical_physical_k_eq_quotient434_four
    (e m mp : ℕ) (he : 0<e) (k : ℤ)
    (hk : ((mp:ℤ)-(m:ℤ))=(e:ℤ)*(8*k)) :
    parityOriginalHistoricalOffdiagK434Four e m mp=k := by
  unfold parityOriginalHistoricalOffdiagK434Four
  rw [hk, show (e:ℤ)*(8*k) = (8*(e:ℤ))*k by ring]
  exact Int.mul_ediv_cancel_left k (by have := he.ne'; omega)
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
/-- The ORIGINAL finite cofactor set for one selected e and one m,
partitioned by its exact integer quotient k. A k has one FIBRE of
original m' choices, not an inserted artificial smooth k carrier. -/
def parityOriginalHistoricalKSupport434Four
    (e m : ℕ) (K : Finset ℕ) : Finset ℤ :=
  (K.erase m).image (parityOriginalHistoricalOffdiagK434Four e m)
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
def parityOriginalHistoricalKPrimeFibre434Four
    (e m : ℕ) (K : Finset ℕ) (k : ℤ) : Finset ℕ :=
  (K.erase m).filter (fun mp => parityOriginalHistoricalOffdiagK434Four e m mp=k)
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
/-- Exact original finite cofactor→k Fubini, including possible
collisions mp→k and WITHOUT source-unsupported assumptions on
coefficient signs, gcd, e positivity, roughness or Fourier phases.
The two-sided physical source is inserted as the arbitrary function W. -/
theorem parity_original_historical_cofactor_sum_eq_k_fibres434_four
    (e m : ℕ) (K : Finset ℕ) (W : ℕ → ℂ) :
    (∑ mp∈K.erase m, W mp) =
      ∑ k∈parityOriginalHistoricalKSupport434Four e m K,
        ∑ mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,W mp := by
  classical
  let S := K.erase m
  let g := parityOriginalHistoricalOffdiagK434Four e m
  have hReindex := Finset.sum_image' (s:=S) (g:=g)
    (f:=fun k => ∑mp∈S.filter (fun mp=>g mp=k),W mp)
    W (by intro mp hmp; rfl)
  simpa only [parityOriginalHistoricalKSupport434Four,
    parityOriginalHistoricalKPrimeFibre434Four,S,g] using hReindex.symm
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
set_option maxHeartbeats 20000000
/-- Original source k-fibre support after removing the impossible
zero quotient. Every genuine physical nonzero Cauchy term remains,
with its exact original integer k and full complex H0 weights. -/
def parityOriginalHistoricalNonzeroKSupport434Four
    (e m : ℕ) (K : Finset ℕ) : Finset ℤ :=
  (parityOriginalHistoricalKSupport434Four e m K).filter (·≠0)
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
/-- The canonical ORIGINAL Parity (4.13) physical v=u/e computed from
source h=-2 u=m*n-2, without trying to divide an imaginary vStar
factor or dropping original P-prime powers. The source gate proves
this quotient equals the actual physical v on support. -/
def parityOriginalHistoricalCanonicalV434Four (e m n : ℕ) : ℕ :=
  (m*n-1)/(4*e)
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
/-- The canonical original offdiagonal z=m'*v with v=(m*n-2)/e,
from integer e,m,m',n alone. Its source correctness is proved below
under BOTH genuine h=-2 and selected-Q physical product gates. -/
def parityOriginalHistoricalCanonicalZ434Four (e m mp n : ℕ) : ℕ :=
  mp*parityOriginalHistoricalCanonicalV434Four e m n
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
set_option maxHeartbeats 21000000
/-- Original source physical z=m'*(m*n-2)/e as an image of the
actual n support, not an arbitrarily extended z dyadic interval.
The endpoint is correct on the true physical Q/P gate and may be
zero away from that support, where the source coefficient vanishes. -/
def parityOriginalHistoricalCanonicalZSupport434Four
    (e m mp : ℕ) (J : Finset ℕ) : Finset ℕ :=
  J.image (parityOriginalHistoricalCanonicalZ434Four e m mp)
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
set_option maxHeartbeats 21000000
/-- Exact n-fibre belonging to a fixed true canonical z. Source
collisions n→z are handled by an explicit finite fibre, not ignored. -/
def parityOriginalHistoricalCanonicalZNFibre434Four
    (e m mp : ℕ) (J : Finset ℕ) (z : ℕ) : Finset ℕ :=
  J.filter (fun n => parityOriginalHistoricalCanonicalZ434Four e m mp n=z)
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
set_option maxHeartbeats 21000000
/-- The original n-sum is EXACTLY its canonical z-fibre decomposition,
without assuming the map is injective or claiming source positive z
before actual physical support is checked. -/
theorem parity_original_historical_n_sum_eq_canonical_z_fibres434_four
    (e m mp : ℕ) (J : Finset ℕ) (W : ℕ → ℂ) :
    (∑ n∈J,W n) =
      ∑ z∈parityOriginalHistoricalCanonicalZSupport434Four e m mp J,
        ∑ n∈parityOriginalHistoricalCanonicalZNFibre434Four e m mp J z,W n := by
  classical
  let g := parityOriginalHistoricalCanonicalZ434Four e m mp
  have h := Finset.sum_image' (s:=J) (g:=g)
    (f:=fun z => ∑n∈J.filter (fun n=>g n=z),W n)
    W (by intro n hn; rfl)
  simpa only [parityOriginalHistoricalCanonicalZSupport434Four,
    parityOriginalHistoricalCanonicalZNFibre434Four,g] using h.symm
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
set_option maxHeartbeats 21000000
/-- Finite original Parity (4.13) SOURCE transfer from the true original
`e,n,m,k,m'` support to `e,m,k,m',z,n` with z=m'*(m*n-2)/e.
Both normalizations are EXACT finite sums; no spurious factor of
#k, #z, actual α, α-conjugate, H0 or W1 is introduced. -/
theorem parity_original_historical_k_then_z_source_reindex434_four
    (Q K J : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑e∈Q,∑n∈J,∑m∈K,
      ∑k∈parityOriginalHistoricalNonzeroKSupport434Four e m K,
        ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,F e n m mp) =
    ∑e∈Q,∑m∈K,
      ∑k∈parityOriginalHistoricalNonzeroKSupport434Four e m K,
        ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
          ∑z∈parityOriginalHistoricalCanonicalZSupport434Four e m mp J,
            ∑n∈parityOriginalHistoricalCanonicalZNFibre434Four e m mp J z,
              F e n m mp := by
  calc
    _ = ∑e∈Q,∑m∈K,∑n∈J,
          ∑k∈parityOriginalHistoricalNonzeroKSupport434Four e m K,
            ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,F e n m mp := by
      apply Finset.sum_congr rfl
      intro e he
      exact Finset.sum_comm
    _ = ∑e∈Q,∑m∈K,
          ∑k∈parityOriginalHistoricalNonzeroKSupport434Four e m K,
            ∑n∈J,∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
              F e n m mp := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro m hm
      exact Finset.sum_comm
    _ = ∑e∈Q,∑m∈K,
          ∑k∈parityOriginalHistoricalNonzeroKSupport434Four e m K,
            ∑mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k,
              ∑n∈J,F e n m mp := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro k hk
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro mp hmp
      exact parity_original_historical_n_sum_eq_canonical_z_fibres434_four
        e m mp J (fun n => F e n m mp)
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
/-- The REAL historical Parity (4.5) source active e-window, rather than
all selected Q source assignments. This is the correct Cauchy square
on which the genuine |k|≪L^(K0+88) bound is available. -/
def parityOriginalHistoricalActiveCauchySquare434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) : ℝ :=
  ∑ e ∈ parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ,
    ∑ n ∈ J,
      ‖∑m∈K,α m*parityOriginalHistoricalCauchyPhysicalAtENM434Four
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
set_option maxHeartbeats 19000000
/-- Exact ORIGINAL signed Cauchy inequality with the ACTIVE historical
e-window on BOTH its coefficient mass and physical square. The
old full Q e-carrier is not silently retained on the square side,
so subsequent source-derived polynomial k range is legitimately
available throughout this Cauchy majorant. -/
theorem parity_original_historical_signed_active_e_n_cauchy434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) :
    ‖parityOriginalHistoricalCauchyAtDelta434Four d L E band slot δ ξ rho
      K J α β signed Y‖^2 ≤
      (∑e∈parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ,
        ∑n∈J,‖parityOriginalHistoricalWindowAE434
          d L E band slot δ ξ rho e * β n‖^2)*
      parityOriginalHistoricalActiveCauchySquare434Four
        d L E band slot δ ξ rho K J α signed Y := by
  let Q := parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ
  let S := Q.product J
  let a : (ℕ×ℕ) → ℂ := fun w =>
    parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho w.1*β w.2
  let b : (ℕ×ℕ) → ℂ := fun w =>
    ∑m∈K,α m*parityOriginalHistoricalCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed Y w.1 w.2 m
  have hSource := parity_original_historical_cauchy_e_window_restrict_exact434_four
    d L E band slot δ ξ rho K J α β signed Y
  rw [hSource]
  have hCS := parity_original_complex_finset_cauchy434 S a b
  change ‖∑w∈Q.product J,a w*b w‖^2 ≤
    (∑w∈Q.product J,‖a w‖^2)*(∑w∈Q.product J,‖b w‖^2) at hCS
  have hSum : (∑w∈Q.product J,a w*b w)=
    ∑e∈Q,∑n∈J,a (e,n)*b (e,n) :=
    Finset.sum_product Q J (fun w : ℕ×ℕ => a w*b w)
  have hA : (∑w∈Q.product J,‖a w‖^2)=
    ∑e∈Q,∑n∈J,‖a (e,n)‖^2 :=
    Finset.sum_product Q J (fun w : ℕ×ℕ => ‖a w‖^2)
  have hB : (∑w∈Q.product J,‖b w‖^2)=
    ∑e∈Q,∑n∈J,‖b (e,n)‖^2 :=
    Finset.sum_product Q J (fun w : ℕ×ℕ => ‖b w‖^2)
  rw [hSum,hA,hB] at hCS
  simpa only [Q,a,b,parityOriginalHistoricalActiveCauchySquare434Four] using hCS
end Green64Analytic.Parity
end
end
