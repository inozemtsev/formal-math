module

public import Green64.Library.Sieve.Foundations.Part051
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part050

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part051` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000
/-- Actual original smooth cutoff Y0=floor(2 exp L) has only O(L)
binary factor scales, with fixed source-ordered constant
Cdyad=1+2/log2. No arbitrary new Y cap or external family count. -/
theorem parity_original_actual_Y0_binary_log_count_le_linear434_four
    (L : ℝ) (hL : 8≤L) :
    let Y0 := ⌊2*Real.exp L⌋₊
    ((Nat.log 2 (4*Y0+1)+1:ℕ):ℝ) ≤
      (1+2/Real.log 2)*L := by
  dsimp
  let Y0 : ℕ := ⌊2*Real.exp L⌋₊
  have he : 0<Real.exp L := Real.exp_pos _
  have heOne : 1≤Real.exp L := by
    have hh := Real.add_one_le_exp L
    linarith
  have hFloor : (Y0:ℝ)≤2*Real.exp L :=
    Nat.floor_le (by positivity)
  have hUpper : ((4*Y0+1:ℕ):ℝ)≤9*Real.exp L := by
    push_cast
    nlinarith [hFloor,heOne]
  have hPos : 0<((4*Y0+1:ℕ):ℝ) := by
    exact_mod_cast (show 0<4*Y0+1 by omega)
  have hLog : Real.log ((4*Y0+1:ℕ):ℝ)≤2*L := by
    have hh := Real.log_le_log hPos hUpper
    rw [Real.log_mul (by norm_num : (9:ℝ)≠0) (Real.exp_ne_zero L),
      Real.log_exp] at hh
    have h4 : Real.log (9:ℝ)≤8 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)
      linarith
    linarith
  have hLogTwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hNatLog : ((Nat.log 2 (4*Y0+1):ℕ):ℝ) ≤ 2*L/Real.log 2 := by
    have h := Real.natLog_le_logb (4*Y0+1) 2
    apply h.trans
    unfold Real.logb
    exact div_le_div_of_nonneg_right hLog hLogTwo.le
  calc
    _ = ((Nat.log 2 (4*Y0+1):ℕ):ℝ)+1 := by push_cast; ring
    _ ≤ 2*L/Real.log 2+1 := by linarith
    _ ≤ 2*L/Real.log 2+L := by linarith
    _ = (1+2/Real.log 2)*L := by ring
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000
/-- The quarter-dyad count on the source window Y0 for the 4u+1
shift: (log2(4Y0+1)+1)^2 is at most Cdyad^2 L^2. -/
theorem parity_original_actual_Y0_quarter_log_sq_le_L_sq434_four
    (L : ℝ) (hL : 8≤L) :
    (((Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1)*
       (Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1):ℕ):ℝ) ≤
      (1+2/Real.log 2)^2*L^2 := by
  have hh := parity_original_actual_Y0_binary_log_count_le_linear434_four L hL
  dsimp only at hh
  calc
    _ = (((Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1:ℕ):ℝ))^2 := by
      push_cast
      ring
    _ ≤ ((1+2/Real.log 2)*L)^2 := pow_le_pow_left₀ (by positivity) hh 2
    _ = (1+2/Real.log 2)^2*L^2 := by ring
/-- Paying the two *actual* quarter-dyadic logarithmic losses never
changes the requested final exponent: just request local precision
D=goal+2 before the source K0/J/B/S choices. -/
theorem parity_original_actual_quarter_log_sq_power_absorption434_four
    (L goal : ℝ) (hL : 8≤L) :
    (((Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1)*
       (Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1):ℕ):ℝ)*
      L^(-(goal+2)) ≤
      (1+2/Real.log 2)^2*L^(-goal) := by
  have hCnt := parity_original_actual_Y0_quarter_log_sq_le_L_sq434_four L hL
  have hLp : 0<L := by linarith
  have hPower : L^2*L^(-(goal+2)) = L^(-goal) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hLp]
    congr 1
    ring
  have hNonneg : 0≤L^(-(goal+2)) := (Real.rpow_pos_of_pos hLp _).le
  calc
    _ ≤ ((1+2/Real.log 2)^2*L^2)*L^(-(goal+2)) :=
      mul_le_mul_of_nonneg_right hCnt hNonneg
    _ = (1+2/Real.log 2)^2*L^(-goal) := by rw [mul_assoc,hPower]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 6000000
theorem parity_original_signed_first_proxy_difference434_four
    (d : ℕ) (L : ℝ) (Psi : ℝ → ℝ) (K J : Finset ℕ)
    (sharp proxy betaCoeff : ℕ → ℂ) (signed : Bool) (rho : ℝ) (Y : ℕ) :
    parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi K J sharp betaCoeff signed rho Y -
    parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi K J proxy betaCoeff signed rho Y =
    parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi K J (fun m => sharp m-proxy m) betaCoeff signed rho Y := by
  rw [parity_original_signed_two_factor_proxy_telescoping434_four]
  simp [parityOriginalShiftTwoSignedBilinearMellinSource434Four]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 6000000
/-- Exact factor exchange and half scaling for the independently defined
original parity source. Neither the arithmetic weight nor the full-cell
coefficient is changed. -/
theorem parity_original_parity_source_swapped_half_exact434_four
    (d : ℕ) (L rho : ℝ) (hL : 0 < L) (Psi : ℝ → ℝ)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ) (Y : ℕ) :
    parityOriginalParityBilinearSource434Four d L rho Psi K J alpha beta Y =
      2 * parityOriginalParityBilinearSource434Four
        d L rho Psi J K beta (fun m => alpha m/(2:ℂ)) Y := by
  rw [parity_original_parity_bilinear_eq_signed_mellin_projection434_four
    d L rho hL Psi K J alpha beta Y,
    parity_original_parity_bilinear_eq_signed_mellin_projection434_four
    d L rho hL Psi J K beta (fun m => alpha m/(2:ℂ)) Y]
  rw [parity_original_signed_second_proxy_swapped_half_exact434_four
    d L Psi K J alpha beta false 0 Y,
    parity_original_signed_second_proxy_swapped_half_exact434_four
    d L Psi K J alpha beta true 0 Y]
  ring
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 6000000
/-- A real second-step source difference with an already nonsmooth
companion is controlled by the switched first-step difference. -/
theorem parity_original_parity_second_difference_half_norm_paid434_four
    (d : ℕ) (L rho : ℝ) (hL : 0 < L) (Psi : ℝ → ℝ)
    (K J : Finset ℕ) (alpha beta beta' : ℕ → ℂ) (Y : ℕ)
    (M : ℝ)
    (hSwapped : ‖parityOriginalParityBilinearSource434Four
        d L rho Psi J K beta (fun m => alpha m/(2:ℂ)) Y -
      parityOriginalParityBilinearSource434Four
        d L rho Psi J K beta' (fun m => alpha m/(2:ℂ)) Y‖ ≤ M) :
    ‖parityOriginalParityBilinearSource434Four d L rho Psi K J alpha beta Y -
      parityOriginalParityBilinearSource434Four d L rho Psi K J alpha beta' Y‖ ≤ 2*M := by
  rw [parity_original_parity_source_swapped_half_exact434_four
    d L rho hL Psi K J alpha beta Y,
    parity_original_parity_source_swapped_half_exact434_four
    d L rho hL Psi K J alpha beta' Y, ←mul_sub, norm_mul]
  rw [show ‖(2:ℂ)‖=(2:ℝ) by norm_num [Complex.norm_def]]
  exact mul_le_mul_of_nonneg_left hSwapped (by norm_num)
end Green64Analytic.Parity
end
end
