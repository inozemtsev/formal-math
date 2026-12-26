module

public import Green64.Sieve.ApproximationError
public import Green64PSubOne.Port.Sieve.BalancedApproximation

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Sieve.ApproximationError` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
set_option maxHeartbeats 2200000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology ContDiff
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT FrozenBins
noncomputable def balancedTwoStepErrorFour
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (S b kappa : ℝ) (Y : ℕ) : ℝ :=
  ‖balancedFactorSumFour false false d L rho Psi S b kappa Y-
    balancedFactorSumFour true false d L rho Psi S b kappa Y‖ +
  ‖balancedFactorSumFour true false d L rho Psi S b kappa Y-
    balancedFactorSumFour true true d L rho Psi S b kappa Y‖
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 2200000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology ContDiff
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT FrozenBins
/-- Both successive balanced replacements are exact terms of
the two-sign source ledger, including the nonsmooth second step. -/
theorem balanced_two_step_error_le_required_four
    (d : ℕ) (L rho : ℝ) (hRho : rho = 1 ∨ rho = -1)
    (Psi : ℝ → ℝ) (S b kappa : ℝ)
    (N : ℕ) (t : ℕ → ℝ) (Y : ℕ) :
    balancedTwoStepErrorFour d L rho Psi S b kappa Y ≤
      requiredProxyErrorFour d L Psi S b kappa N t Y := by
  let R := fun sign : Bool =>
    (∑ i : Fin N,
      ‖parityOriginalSieveUnbalancedBinSource434Four false false d L
          (if sign then 1 else -1) Psi S (t i) (t (i + 1)) Y-
        parityOriginalSieveUnbalancedBinSource434Four true false d L
          (if sign then 1 else -1) Psi S (t i) (t (i + 1)) Y‖) +
    ‖balancedFactorSumFour false false d L
        (if sign then 1 else -1) Psi S b kappa Y-
      balancedFactorSumFour true false d L
        (if sign then 1 else -1) Psi S b kappa Y‖ +
    ‖balancedFactorSumFour true false d L
        (if sign then 1 else -1) Psi S b kappa Y-
      balancedFactorSumFour true true d L
        (if sign then 1 else -1) Psi S b kappa Y‖
  have hflag : ∃ flag : Bool, rho = (if flag then 1 else -1) := by
    rcases hRho with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨flag, rfl⟩ := hflag
  have hProject : R flag ≤ ∑ sign : Bool, R sign :=
    Finset.single_le_sum (fun sign _ => by dsimp [R]; positivity)
      (Finset.mem_univ flag)
  have hUnbalanced : 0 ≤ ∑ i : Fin N,
      ‖parityOriginalSieveUnbalancedBinSource434Four false false d L
          (if flag then 1 else -1) Psi S (t i) (t (i + 1)) Y-
        parityOriginalSieveUnbalancedBinSource434Four true false d L
          (if flag then 1 else -1) Psi S (t i) (t (i + 1)) Y‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hBranch : balancedTwoStepErrorFour d L
      (if flag then 1 else -1) Psi S b kappa Y ≤ R flag := by
    dsimp [balancedTwoStepErrorFour, R]
    linarith
  exact hBranch.trans hProject
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 2200000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology ContDiff
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT FrozenBins
/-- Exact sharp source is bounded by its double full-cell proxy
and the shared ledger. No aggregate-source identity is assumed. -/
theorem balanced_sharp_le_proxy_error_four
    (d : ℕ) (L rho : ℝ) (hRho : rho = 1 ∨ rho = -1)
    (Psi : ℝ → ℝ) (S b kappa : ℝ)
    (N : ℕ) (t : ℕ → ℝ) (Y : ℕ) :
    (balancedFactorSumFour false false d L rho Psi S b kappa Y).re ≤
      (balancedFactorSumFour true true d L rho Psi S b kappa Y).re +
        requiredProxyErrorFour d L Psi S b kappa N t Y := by
  have h1 := Complex.re_le_norm
    (balancedFactorSumFour false false d L rho Psi S b kappa Y-
      balancedFactorSumFour true false d L rho Psi S b kappa Y)
  have h2 := Complex.re_le_norm
    (balancedFactorSumFour true false d L rho Psi S b kappa Y-
      balancedFactorSumFour true true d L rho Psi S b kappa Y)
  rw [Complex.sub_re] at h1 h2
  have he := balanced_two_step_error_le_required_four
    d L rho hRho Psi S b kappa N t Y
  unfold balancedTwoStepErrorFour at he
  linarith
end Green64Analytic.Parity
end
