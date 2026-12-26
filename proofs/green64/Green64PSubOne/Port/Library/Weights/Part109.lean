module

public import Green64.Library.Weights.Part109
public import Green64PSubOne.Port.Library.Weights.Part108

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Weights.Part109` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.SourceBlockSieve
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 12000000
/-- For the shift 4u+1 the additional modulus is 2*|8k|. One fixed extra
log power absorbs this factor once L ≥ 16, uniformly for every nonzero k. -/
theorem parity_mask_modulus_budget434_four
    (L Ck : ℝ) (cm : ℕ) (hL : 16 ≤ L) (hcm : Ck+1 ≤ (cm:ℝ))
    (k : ℤ) (hk : k ≠ 0) (hK : (k.natAbs:ℝ) ≤ L^Ck) :
    0 < 2*(8*k).natAbs ∧ ((2*(8*k).natAbs:ℕ):ℝ) ≤ L^cm := by
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h8 : (8*k).natAbs = 8*k.natAbs := by rw [Int.natAbs_mul]; rfl
  refine ⟨Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) hk)), ?_⟩
  rw [h8]
  push_cast
  calc
    2*(8*(k.natAbs:ℝ)) ≤ 16*L^Ck := by linarith
    _ ≤ L*L^Ck := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hLp.le _)
    _ = L^(Ck+1) := by rw [Real.rpow_add hLp,Real.rpow_one]; ring
    _ ≤ L^(cm:ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hcm
    _ = L^cm := Real.rpow_natCast L cm
end Green64Analytic.SourceBlockSieve
end
end
