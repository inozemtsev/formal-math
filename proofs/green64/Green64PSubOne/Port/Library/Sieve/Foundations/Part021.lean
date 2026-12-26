module

public import Green64.Library.Sieve.Foundations.Part021
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part020

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part021` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 17500000
/-- GENUINE original Parity(4.10) positive weighted Cauchy physical
square, on only the HISTORICALLY ACTIVE selected-Q e-window, with the
real smoothing weight η_e(e/E)η_n(n/V) (abstract w until the source
smooth majorant construction is inserted). No assumptions about
signed offdiagonal cancellation are introduced. -/
def parityOriginalHistoricalWeightedActiveCauchySquare434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ e ∈ parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ,
    ∑ n ∈ J, w e n *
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
set_option maxHeartbeats 17500000
/-- The mathematically correct location of η_e,η_n in Parity (4.10):
first take the ACTUAL signed source Cauchy norm square, then enlarge
its real NONNEGATIVE physical square by any true smooth weight w≥1.
There is NO false monotonicity of the complex offdiagonal terms;
that offdiagonal is expanded only AFTER the positive majorant. -/
theorem parity_original_historical_signed_weighted_active_Cauchy434_four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) (Y : ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ e ∈ parityOriginalHistoricalCauchyActiveESupport434
         d L E band slot δ, ∀ n ∈ J, 1 ≤ w e n) :
    ‖parityOriginalHistoricalCauchyAtDelta434Four d L E band slot δ ξ rho
      K J α β signed Y‖^2 ≤
    (∑e∈parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ,
      ∑n∈J,‖parityOriginalHistoricalWindowAE434
        d L E band slot δ ξ rho e*β n‖^2) *
      parityOriginalHistoricalWeightedActiveCauchySquare434Four
        d L E band slot δ ξ rho K J α signed Y w := by
  have hOld := parity_original_historical_signed_active_e_n_cauchy434_four
    d L E band slot δ ξ rho K J α β signed Y
  have hSquare : parityOriginalHistoricalActiveCauchySquare434Four
      d L E band slot δ ξ rho K J α signed Y ≤
      parityOriginalHistoricalWeightedActiveCauchySquare434Four
        d L E band slot δ ξ rho K J α signed Y w := by
    unfold parityOriginalHistoricalActiveCauchySquare434Four
      parityOriginalHistoricalWeightedActiveCauchySquare434Four
    apply Finset.sum_le_sum
    intro e he
    apply Finset.sum_le_sum
    intro n hn
    have hpos : 0≤‖∑m∈K,α m*parityOriginalHistoricalCauchyPhysicalAtENM434Four
        d L band slot δ ξ rho signed Y e n m‖^2 := sq_nonneg _
    calc
      _ = 1 * _ := by ring
      _ ≤ w e n * _ := mul_le_mul_of_nonneg_right (hw e he n hn) hpos
  have hCoef : 0 ≤
      (∑e∈parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ,
      ∑n∈J,‖parityOriginalHistoricalWindowAE434
        d L E band slot δ ξ rho e*β n‖^2) := by
    apply Finset.sum_nonneg
    intro e he
    apply Finset.sum_nonneg
    intro n hn
    exact sq_nonneg _
  exact hOld.trans (mul_le_mul_of_nonneg_left hSquare hCoef)
end Green64Analytic.Parity
end
end
