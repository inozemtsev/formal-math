module

public import Green64.Library.Sieve.Foundations.Part010
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part008

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part010` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 18000000
/-- Original fixed CH and logarithmic band-count cost are polynomially
absorbed AFTER fixing H, for every sufficiently large L. -/
theorem parity_original_B590_fourier_tail_union_poly_absorption434_four
    (N H : ℕ) (L : ℝ)
    (hL : 1 ≤ L)
    (hN : (N:ℝ) ≤ 40*Real.log L)
    (hCH : 40*parityOriginalB590FixedFourierMoment434 H ≤ L) :
    (∑ δ : Fin N → Bool, ∑ i : Fin N,
      parityOriginalB590OneCoordinateFourierTail434 δ i L) ≤
      L^(parityOriginalB590FixedFourierPolynomialExponent434 + 2 - (H:ℝ)) := by
  let CFexp := parityOriginalB590FixedFourierPolynomialExponent434
  let CH := parityOriginalB590FixedFourierMoment434 H
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hLog : Real.log L ≤ L := by
    have h := Real.log_le_sub_one_of_pos hLp
    linarith
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hCH0 : 0 ≤ CH := by
    dsimp [CH,parityOriginalB590FixedFourierMoment434]
    exact (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have hNC : (N:ℝ)*CH ≤ L^2 := by
    have hnL : (N:ℝ) ≤ 40*L := hN.trans (by linarith)
    calc
      _ ≤ (40*L)*CH := mul_le_mul_of_nonneg_right hnL hCH0
      _ = L*(40*CH) := by ring
      _ ≤ L*L := mul_le_mul_of_nonneg_left hCH hLp.le
      _ = L^2 := by ring
  have hTail := parity_original_B590_fourier_tail_union_le_log_budget434 N H L hL hN
  have hDen : 0 ≤ L^CFexp/L^H := by
    exact div_nonneg (Real.rpow_nonneg hLp.le _) (pow_nonneg hLp.le _)
  have hS :
      (N:ℝ)*CH*(L^CFexp/L^H) ≤ L^2*(L^CFexp/L^H) :=
    mul_le_mul_of_nonneg_right hNC hDen
  have hPower : L^2*(L^CFexp/L^H) = L^(CFexp+2-(H:ℝ)) := by
    rw [div_eq_mul_inv, ←Real.rpow_natCast L 2,
      ←Real.rpow_natCast L H,
      ←Real.rpow_neg hLp.le,
      ←Real.rpow_add hLp, ←Real.rpow_add hLp]
    congr 1
    ring
  exact hTail.trans (hS.trans_eq hPower)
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
/-- The SOURCE original moment order H above absorbs the polynomial
Fourier variation and O(N) union factor for EVERY requested A. -/
theorem parity_original_B590_fourier_tail_accuracy_suffices434_four (A : ℝ) :
    parityOriginalB590FixedFourierPolynomialExponent434+2 -
      (parityOriginalB590FourierTailAccuracy434 A : ℝ) ≤ -A := by
  have h := Nat.le_ceil (A+parityOriginalB590FixedFourierPolynomialExponent434+2)
  unfold parityOriginalB590FourierTailAccuracy434
  linarith
end Green64Analytic.Parity
end
end
