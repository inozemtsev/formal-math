module

public import Green64.Library.Sieve.Foundations.Part006
public import Green64PSubOne.Port.Library.Weights.Part109

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part006` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real Topology
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
/-- Exact telescoping product for every INTEGER between 3 and N.
It is a lower bound for the prime-only correction, not an asymptotic. -/
theorem source_correction_integer_telescope_four (k : ℕ) :
    (∏ p ∈ Finset.Icc 3 (k+3), sourceV1CorrectionFactor p) =
      ((k+3:ℕ):ℝ)/(2*(k+2:ℕ):ℝ) := by
  induction k with
  | zero =>
      simp [sourceV1CorrectionFactor]
      norm_num
  | succ k ih =>
      have hs : 3 ≤ (k+3)+1 := by omega
      have hsucc : (∏ p ∈ Finset.Icc 3 (k+1+3),
          sourceV1CorrectionFactor p) =
        (∏ p ∈ Finset.Icc 3 (k+3),sourceV1CorrectionFactor p) *
          sourceV1CorrectionFactor (k+3+1) := by
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using
          (Finset.prod_Icc_succ_top hs sourceV1CorrectionFactor)
      rw [hsucc, ih]
      unfold sourceV1CorrectionFactor
      push_cast
      have hk2 : (k:ℝ)+2 ≠ 0 := by positivity
      have hk3 : (k:ℝ)+3 ≠ 0 := by positivity
      have hk4 : (k:ℝ)+4 ≠ 0 := by positivity
      field_simp [hk2, hk3, hk4]
      ring
end Green64Analytic.SourceBlockSieve
end
end
