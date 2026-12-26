module

public import Green64.Library.Sieve.Foundations.Part013
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part012

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part013` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 16000000
/-- Fourth divisor moment along the progression 4n+1: the map n ↦ 4n+1
is injective, so the sum is bounded by the full fourth moment up to Y. -/
theorem parity_four_mul_add_one_tau_four_sum434_four
    (S : Finset ℕ) (Y : ℕ) (hS : ∀ n ∈ S, 4*n+1 ≤ Y) :
    (∑ n ∈ S, ((4*n+1).divisors.card:ℝ)^4) ≤
      (Y:ℝ)*(1+Real.log (Y:ℝ))^15 := by
  classical
  let f : ℕ → ℕ := fun n => 4*n+1
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb hab
    change 4*a+1 = 4*b+1 at hab
    omega
  have hsub : S.image f ⊆ Finset.Ioc 0 Y := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    have hh := hS a ha
    rw [Finset.mem_Ioc]
    dsimp only [f]
    omega
  calc
    _ = ∑ n ∈ S.image f, (n.divisors.card:ℝ)^4 := by
      symm
      exact Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
    _ ≤ ∑ n ∈ Finset.Ioc 0 Y, (n.divisors.card:ℝ)^4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn hnot => by positivity)
    _ ≤ _ := b656_tau_four_counting434 Y

/-- The divisor square moment along 4u+1 is bounded by the fourth
divisor moment up to 4Y+1. -/
theorem parity_original_shift_two_divisor_square_moment434_four
    (Y : ℕ) :
    (∑ u ∈ Finset.Ioc 0 Y, (((4*u+1).divisors.card:ℝ)^2)) ≤
      ((4*Y+1:ℕ):ℝ)*(1+Real.log ((4*Y+1:ℕ):ℝ))^15 := by
  let S := Finset.Ioc 0 Y
  have hS : ∀ u ∈ S, 4*u+1 ≤ 4*Y+1 := by
    intro u hu
    have hu' := Finset.mem_Ioc.mp hu
    omega
  have hM := parity_four_mul_add_one_tau_four_sum434_four S (4*Y+1) hS
  have hPart : (∑ u ∈ S, (((4*u+1).divisors.card:ℝ)^2)) ≤
      (∑ u ∈ S, (((4*u+1).divisors.card:ℝ)^4)) := by
    apply Finset.sum_le_sum
    intro u hu
    have hmem : 1 ∈ (4*u+1).divisors := Nat.mem_divisors.mpr
      ⟨one_dvd _, by omega⟩
    have hCard : (1:ℝ) ≤ ((4*u+1).divisors.card:ℝ) := by
      have hc := Finset.card_pos.mpr ⟨1,hmem⟩
      exact_mod_cast hc
    have hsq : (1:ℝ) ≤ ((4*u+1).divisors.card:ℝ)^2 := by
      nlinarith
    have hnonneg := mul_nonneg (sq_nonneg ((4*u+1).divisors.card:ℝ))
      (sub_nonneg.mpr hsq)
    nlinarith [hnonneg]
  exact hPart.trans hM

/-- The envelope (4Y+1)(1+log(4Y+1))^15 at Y=⌊2exp L⌋ is at most
exp L·L^16 once L ≥ 3^17. -/
theorem parity_original_shift_two_tau_four_envelope_original_x_scale434_four
    (L : ℝ) (hL : (3:ℝ)^17 ≤ L) :
    ((4*⌊2*Real.exp L⌋₊+1:ℕ):ℝ)*
      (1+Real.log ((4*⌊2*Real.exp L⌋₊+1:ℕ):ℝ))^15 ≤
      Real.exp L * L^16 := by
  let Y := ⌊2*Real.exp L⌋₊
  have h17 : (0:ℝ) < 3^17 := by norm_num
  have hLp : 0 < L := lt_of_lt_of_le h17 hL
  have hExp : 0 < Real.exp L := Real.exp_pos _
  have hFloor : (Y:ℝ) ≤ 2*Real.exp L := Nat.floor_le (by positivity)
  have hOne : 1 ≤ Real.exp L := Real.one_le_exp hLp.le
  have hY : ((4*Y+1:ℕ):ℝ) ≤ 9*Real.exp L := by
    push_cast
    linarith
  have hYPos : 0 < ((4*Y+1:ℕ):ℝ) := by exact_mod_cast (show 0<4*Y+1 by omega)
  have hLog : Real.log ((4*Y+1:ℕ):ℝ) ≤ Real.log 9 + L := by
    have hh := Real.log_le_log hYPos hY
    rw [Real.log_mul (by norm_num : (9:ℝ)≠0) (Real.exp_ne_zero L), Real.log_exp] at hh
    exact hh
  have hlog9 : Real.log 9 ≤ 8 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)
    linarith
  have hYone : 1 ≤ ((4*Y+1:ℕ):ℝ) := by exact_mod_cast (show 1≤4*Y+1 by omega)
  have hbase : 0 ≤ 1+Real.log ((4*Y+1:ℕ):ℝ) := by
    have hh := Real.log_nonneg hYone
    linarith
  have hLge : 9 ≤ L := le_trans (by norm_num) hL
  have hLogBound : 1+Real.log ((4*Y+1:ℕ):ℝ) ≤ 3*L := by
    linarith
  have hExpNonneg : 0 ≤ Real.exp L := hExp.le
  calc
    _ ≤ (9*Real.exp L)*(3*L)^15 :=
      mul_le_mul hY (pow_le_pow_left₀ hbase hLogBound 15)
        (pow_nonneg hbase _) (by positivity)
    _ = (3:ℝ)^17*(Real.exp L*L^15) := by ring
    _ ≤ L*(Real.exp L*L^15) :=
      mul_le_mul_of_nonneg_right hL (mul_nonneg hExpNonneg (pow_nonneg hLp.le 15))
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
set_option maxHeartbeats 16000000
/-- The actual original β/4 discarded W1 mass, weighted by the TRUE
shifted divisor τ(4*u+1), has its complete Cauchy budget from native
P Rankin mass, source pointwise W1 and shifted fourth divisor moment.
It is not yet an asymptotic error estimate: that follows by choosing
Rankin precision after the fixed W1/divisor exponents. -/
theorem parity_original_beta_discarded_W1_shifted_tau_cauchy434_four
    (beta L : ℝ) (hL : 0 < L)
    (hW : ∀ u : ℕ,
      sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u ≤
        L^parityOriginalW1PolylogExponent434)
    (Y : ℕ) :
    (∑ u ∈ Finset.Ioc 0 Y,
      (if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
        else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u) *
        ((4*u+1).divisors.card:ℝ))^2 ≤
      (∑ u ∈ Finset.Ioc 0 Y,
        if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
        else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u) *
      (L^parityOriginalW1PolylogExponent434 *
        (((4*Y+1:ℕ):ℝ)*(1+Real.log ((4*Y+1:ℕ):ℝ))^15)) := by
  let w : ℕ → ℝ := fun u =>
    if parityOriginalPhysicalPcapBeta434 beta L u then 0
    else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u
  let t : ℕ → ℝ := fun u => ((4*u+1).divisors.card:ℝ)
  have hWNonneg : 0 ≤ L^parityOriginalW1PolylogExponent434 :=
    Real.rpow_nonneg (le_of_lt hL) _
  have hw (u : ℕ) (hu : u ∈ Finset.Ioc 0 Y) :
      0 ≤ w u ∧ w u ≤ L^parityOriginalW1PolylogExponent434 := by
    dsimp only [w]
    by_cases hc : parityOriginalPhysicalPcapBeta434 beta L u
    · simp [hc,hWNonneg]
    · simpa only [if_neg hc] using
        (show 0 ≤ sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u ∧
             sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u ≤
               L^parityOriginalW1PolylogExponent434 from
         ⟨source_original_W1_nonneg _ _,hW u⟩)
  have hC := parity_original_weighted_divisor_square_le_mass_moment434
    (Finset.Ioc 0 Y) w t
    (L^parityOriginalW1PolylogExponent434) hWNonneg hw
  have hT := parity_original_shift_two_divisor_square_moment434_four Y
  dsimp only [w,t] at hC
  exact hC.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hT hWNonneg)
    (Finset.sum_nonneg (by intro u hu; by_cases hc : parityOriginalPhysicalPcapBeta434 beta L u <;> simp [hc,source_original_W1_nonneg])))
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
set_option maxHeartbeats 13000000
/-- Source `u in [exp L,2exp L]`, shifted h=-2: the actual fourth
moment controls the genuine translated second divisor moment with
only a fixed factor L^16. The huge explicit start L≥3^16 is harmless
and avoids hiding any fixed asymptotic constants. -/
theorem parity_original_shift_two_tau_square_original_x_scale434_four
    (L : ℝ) (hL : (3:ℝ)^17 ≤ L) :
    (∑ u ∈ Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
      (((4*u+1).divisors.card:ℝ)^2)) ≤
      Real.exp L * L^16 :=
  (parity_original_shift_two_divisor_square_moment434_four ⌊2*Real.exp L⌋₊).trans
    (parity_original_shift_two_tau_four_envelope_original_x_scale434_four L hL)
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
set_option maxHeartbeats 13000000
/-- Actual original Parity h=-2 shifted first divisor moment is bounded by
the true translated SECOND divisor moment. This is a literal
arithmetic fact τ(4*u+1)≥1, not a fabricated pointwise polylog τ bound. -/
theorem parity_original_shift_two_tau_first_le_second_moment434_four
    (Y : ℕ) :
    (∑ u ∈ Finset.Ioc 0 Y, ((4*u+1).divisors.card:ℝ)) ≤
      (∑ u ∈ Finset.Ioc 0 Y, (((4*u+1).divisors.card:ℝ)^2)) := by
  apply Finset.sum_le_sum
  intro u hu
  have hn : 0 < 4*u+1 := by omega
  have hmem : 1 ∈ (4*u+1).divisors := Nat.mem_divisors.mpr
    ⟨one_dvd _, by omega⟩
  have hCard : (1:ℝ) ≤ ((4*u+1).divisors.card:ℝ) := by
    have hc := Finset.card_pos.mpr ⟨1,hmem⟩
    exact_mod_cast hc
  nlinarith [sq_nonneg (((4*u+1).divisors.card:ℝ)-1)]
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
set_option maxHeartbeats 13000000
/-- ORIGINAL P-W1(u) times TRUE shifted τ(4*u+1) has polynomial total
absolute factorisation mass over the real original u≤2exp L carrier.
The exponent C_W1+16 is fixed and K0-independent, from genuine source
W1 moving-group reciprocal floor and the translated fourth divisor
moment. This is the source absolute-mass input needed to combine the
Parity(4.6) Fourier tail with arithmetic before Type II Cauchy. -/
theorem parity_eventually_original_W1_shifted_tau_total_mass_polylog434_four :
    ∀ᶠ L : ℝ in atTop,
      (∑ u ∈ Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
        sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
          ((4*u+1).divisors.card:ℝ)) ≤
        Real.exp L * L^parityOriginalW1PolylogExponent434 * L^16 := by
  filter_upwards [parity_eventually_original_actual_W1_pointwise_polylog434,
    eventually_ge_atTop ((3:ℝ)^17)] with L hW hL
  let Y := ⌊2*Real.exp L⌋₊
  have hLp : 0 < L := by nlinarith
  have hNonneg : 0 ≤ L^parityOriginalW1PolylogExponent434 :=
    Real.rpow_nonneg hLp.le _
  have hFirst := parity_original_shift_two_tau_first_le_second_moment434_four Y
  have hSecond := parity_original_shift_two_tau_square_original_x_scale434_four L hL
  have hBound :
      (∑ u ∈ Finset.Ioc 0 Y,
        sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
          ((4*u+1).divisors.card:ℝ)) ≤
      (∑ u ∈ Finset.Ioc 0 Y,
        L^parityOriginalW1PolylogExponent434 * ((4*u+1).divisors.card:ℝ)) := by
    apply Finset.sum_le_sum
    intro u hu
    exact mul_le_mul_of_nonneg_right (hW u) (Nat.cast_nonneg _)
  calc
    _ ≤ (∑ u ∈ Finset.Ioc 0 Y,
        L^parityOriginalW1PolylogExponent434 * ((4*u+1).divisors.card:ℝ)) := hBound
    _ = L^parityOriginalW1PolylogExponent434 *
        (∑ u ∈ Finset.Ioc 0 Y, ((4*u+1).divisors.card:ℝ)) := by
          rw [Finset.mul_sum]
    _ ≤ L^parityOriginalW1PolylogExponent434 *
        (∑ u ∈ Finset.Ioc 0 Y, (((4*u+1).divisors.card:ℝ)^2)) :=
          mul_le_mul_of_nonneg_left hFirst hNonneg
    _ ≤ L^parityOriginalW1PolylogExponent434 * (Real.exp L*L^16) :=
          mul_le_mul_of_nonneg_left hSecond hNonneg
    _ = Real.exp L * L^parityOriginalW1PolylogExponent434 * L^16 := by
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
set_option autoImplicit false
set_option maxHeartbeats 15000000
/-- SOURCE Parity §4.2 actual Fourier cutoff |ξ_i|>L costs arbitrary
pre-Cauchy O_A(exp L L^-A) AFTER paying the full original W1/P-parity
and all literal h=-2 `mn=4*u+1` factorization divisors, not only the
unweighted Schwartz Fourier mass. The result is the product of the
exact independently verified original absolute arithmetic envelope
`sum W1(u)τ(4*u+1)` and the TRUE 2^N×N original Fourier frequency-tail
union; no invented τ pointwise bound or CH^N growth.
It is a *quantitative source error BUDGET*: the further assertion that
a particular truncated full historical e/v Fourier integral has a
difference bounded by this product still needs an exact multi-dimensional
B590 Fourier product-measure Fubini and a weighted triangle inequality. -/
theorem parity_eventually_original_B590_arithmetic_fourier_tail_all_log434_four
    (A : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)) (slot : Fin 20),
      let N : ℕ := (sourceOrderedLabels 20
        (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
        band slot).length
      ((∑ u ∈ Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
        sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
          ((4*u+1).divisors.card:ℝ)) *
       (∑ δ : Fin N → Bool, ∑ i : Fin N,
        parityOriginalB590OneCoordinateFourierTail434 δ i L)) ≤
        Real.exp L * L^(-A) := by
  let A' := parityOriginalB590ArithmeticFourierTailAccuracy434 A
  filter_upwards [parity_eventually_original_W1_shifted_tau_total_mass_polylog434_four,
    parity_eventually_original_B590_actual_fourier_tail_all_log434 A',
    eventually_ge_atTop (1:ℝ)] with L hMass hTail hL
  intro band slot
  dsimp only
  let M : ℝ := ∑ u ∈ Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
      sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u *
        ((4*u+1).divisors.card:ℝ)
  let N := (sourceOrderedLabels 20
    (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
    band slot).length
  let T : ℝ := ∑ δ : Fin N → Bool, ∑ i : Fin N,
    parityOriginalB590OneCoordinateFourierTail434 δ i L
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hMN : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro u hu
    exact mul_nonneg (source_original_W1_nonneg _ _) (Nat.cast_nonneg _)
  have hRp : 0 ≤ L^(-A') := Real.rpow_nonneg hLp.le _
  have hBound := hTail band slot
  have hFactor : M*T ≤
      (Real.exp L * L^parityOriginalW1PolylogExponent434 * L^16) * L^(-A') := by
    calc
      M*T ≤ M*L^(-A') := mul_le_mul_of_nonneg_left hBound hMN
      _ ≤ (Real.exp L * L^parityOriginalW1PolylogExponent434 * L^16) *
            L^(-A') := mul_le_mul_of_nonneg_right hMass hRp
  calc
    _ ≤ (Real.exp L * L^parityOriginalW1PolylogExponent434 * L^16) * L^(-A') := hFactor
    _ = Real.exp L *
        (L^parityOriginalW1PolylogExponent434 * L^16 * L^(-A')) := by ring
    _ = Real.exp L * L^(-A) := by
      rw [parity_original_B590_arithmetic_fourier_power_cancel434 L A hLp]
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
set_option maxHeartbeats 17000000
/-- FULL original Parity §4.1 weighted pre-Cauchy Rankin bound with true
h=-2 shifted divisor factor τ(4*u+1), uniformly over all u≤2exp L.
No pointwise τ≤L^C assumption: a true translated fourth divisor
moment and the original moving W1≤L^C are interpolated by finite
Cauchy with the arbitrary-precision physical beta/4 Rankin tail.
The accuracy chosen inside Rankin is `2A+C_W1+20`, AFTER geometry and
beta are fixed. This is a genuine unconditional all-log saving. -/
theorem parity_eventually_original_beta_Pcap_discard_W1_shifted_tau_all_log434_four
    (beta A : ℝ) (hbeta : 0 < beta) :
    ∀ᶠ L : ℝ in atTop, (3:ℝ)^16 ≤ L ∧
      (∑ u ∈ Finset.Ioc 0 ⌊2*Real.exp L⌋₊,
        (if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
          else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u) *
          ((4*u+1).divisors.card:ℝ)) ≤
      Real.exp L * L^(-A) := by
  let D := 2*A+parityOriginalW1PolylogExponent434+20
  filter_upwards [parity_eventually_original_beta_physical_Pcap_discard_all_log434
      beta D hbeta,
    parity_eventually_original_actual_W1_pointwise_polylog434,
    eventually_ge_atTop ((3:ℝ)^17)] with L hRankin hW hL17
  have hL : (3:ℝ)^16 ≤ L := le_trans (by norm_num) hL17
  refine ⟨hL,?_⟩
  let Y := ⌊2*Real.exp L⌋₊
  let w : ℕ → ℝ := fun u =>
    if parityOriginalPhysicalPcapBeta434 beta L u then 0
    else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u
  let t : ℕ → ℝ := fun u => ((4*u+1).divisors.card:ℝ)
  let M := ∑ u ∈ Finset.Ioc 0 Y, w u
  let N := ∑ u ∈ Finset.Ioc 0 Y, w u*t u
  let V := ((4*Y+1:ℕ):ℝ)*(1+Real.log ((4*Y+1:ℕ):ℝ))^15
  have hLp : 0 < L := by nlinarith
  have hWpos : 0 ≤ L^parityOriginalW1PolylogExponent434 :=
    Real.rpow_nonneg hLp.le _
  have hDpos : 0 ≤ L^(-D) := Real.rpow_nonneg hLp.le _
  have hMnonneg : 0 ≤ M := by
    unfold M w
    apply Finset.sum_nonneg
    intro u hu
    by_cases hc : parityOriginalPhysicalPcapBeta434 beta L u
    · simp [hc]
    · simpa [hc] using source_original_W1_nonneg
        (sourceOriginalPAllActualBands 20 L) u
  have hNnonneg : 0 ≤ N := by
    unfold N w t
    apply Finset.sum_nonneg
    intro u hu
    by_cases hc : parityOriginalPhysicalPcapBeta434 beta L u
    · simp [hc]
    · simp only [if_neg hc]
      exact mul_nonneg
        (source_original_W1_nonneg (sourceOriginalPAllActualBands 20 L) u)
        (Nat.cast_nonneg _)
  have hMass : M ≤ (Y:ℝ)*L^(-D) := hRankin Y
  have hMoment := parity_original_shift_two_tau_four_envelope_original_x_scale434_four L hL17
  have hCauchy := parity_original_beta_discarded_W1_shifted_tau_cauchy434_four
    beta L hLp hW Y
  have hFloor : (Y:ℝ) ≤ 2*Real.exp L := Nat.floor_le (by positivity)
  have hS : N^2 ≤ (Real.exp L*L^(-A))^2 := by
    calc
      _ ≤ M*(L^parityOriginalW1PolylogExponent434*V) := hCauchy
      _ ≤ ((Y:ℝ)*L^(-D))*(L^parityOriginalW1PolylogExponent434*V) :=
        mul_le_mul_of_nonneg_right hMass
          (mul_nonneg hWpos (by
            dsimp [V]
            positivity))
      _ ≤ ((Y:ℝ)*L^(-D))*(L^parityOriginalW1PolylogExponent434*
          (Real.exp L*L^16)) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_left hMoment hWpos
            · exact mul_nonneg (Nat.cast_nonneg _) hDpos
      _ ≤ ((2*Real.exp L)*L^(-D)) *
          (L^parityOriginalW1PolylogExponent434*(Real.exp L*L^16)) := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_right hFloor hDpos
            · positivity
      _ = (Real.exp L)^2 *
          (2*L^(-D)*L^parityOriginalW1PolylogExponent434*L^16) := by ring
      _ ≤ (Real.exp L)^2 * (L^(-A))^2 := by
            exact mul_le_mul_of_nonneg_left
              (parity_original_bilinear_Rankin_precision_budget434 L A hL)
              (sq_nonneg _)
      _ = (Real.exp L*L^(-A))^2 := by ring
  have hGoalNonneg : 0 ≤ Real.exp L*L^(-A) :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hLp.le _)
  exact (sq_le_sq₀ hNnonneg hGoalNonneg).mp hS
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
set_option maxHeartbeats 16500000
/-- ORIGINAL actual beta/4 Ppart discarded W1-tau shifted mass has
zero contribution at u=0, since source Pprimepart(0)=1 and the
beta/4 cap retains it. This converts the exact source XA range to
the Rankin (0,Y] interval without deleting any physical u. -/
theorem parity_original_beta_shifted_tau_Pcap_range_eq_Ioc434_four
    (beta L : ℝ) (hbeta : 0 < beta) (hL : 0 ≤ L) (Y : ℕ) :
    (∑ u ∈ Finset.range (Y+1),
      (if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
        else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u) *
        ((4*u+1).divisors.card:ℝ)) =
    ∑ u ∈ Finset.Ioc 0 Y,
      (if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
        else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u) *
        ((4*u+1).divisors.card:ℝ) := by
  let f : ℕ → ℝ := fun u =>
    (if parityOriginalPhysicalPcapBeta434 beta L u then (0:ℝ)
        else sourceOriginalW1 (sourceOriginalPAllActualBands 20 L) u) *
      ((4*u+1).divisors.card:ℝ)
  have hZero : f 0 = 0 := by
    simp [f,parity_original_beta_Ppart_cap_at_zero434 beta L hbeta hL]
  change (∑ u ∈ Finset.range (Y+1), f u) = ∑ u ∈ Finset.Ioc 0 Y, f u
  induction Y with
  | zero => simp [hZero]
  | succ Y ih =>
      rw [Finset.sum_range_succ]
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le Y)]
      rw [ih]
end Green64Analytic.Parity
end
end
