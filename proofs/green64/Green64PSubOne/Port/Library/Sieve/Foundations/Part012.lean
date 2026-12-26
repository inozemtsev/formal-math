module

public import Green64.Library.Sieve.Foundations.Part012
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part010

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part012` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 10000000
/-- Exact original Parity shifted `a=1,b=2` ordered bilinear fibre:
positive m,n only, no replacements by an unshifted convolution or
independent index sequences. -/
def parityOriginalShiftTwoPositivePairFibre434Four
    (K J : Finset ℕ) (u : ℕ) : Finset (ℕ × ℕ) :=
  (K.product J).filter (fun z => 0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2=4*u+1)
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
set_option maxHeartbeats 10000000
/-- Full original `mn=4*u+1` fibre has at most the ACTUAL divisor count
of `4*u+1`, with exact shift and no multiplicity loss. Each admissible
pair is injectively determined by its positive first coordinate. -/
theorem parity_original_shift_two_positive_pair_card_le_tau434_four
    (K J : Finset ℕ) (u : ℕ) :
    (parityOriginalShiftTwoPositivePairFibre434Four K J u).card ≤
      (4*u+1).divisors.card := by
  let S := parityOriginalShiftTwoPositivePairFibre434Four K J u
  apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => z.1)
  · intro z hz
    have hh := (Finset.mem_filter.mp hz).2
    exact Nat.mem_divisors.mpr ⟨by use z.2; exact hh.2.2.symm,
      by omega⟩
  · intro a ha b hb hEq
    have hA := (Finset.mem_filter.mp ha).2
    have hB := (Finset.mem_filter.mp hb).2
    change a.1 = b.1 at hEq
    apply Prod.ext
    · exact hEq
    · have heq : a.1*a.2 = a.1*b.2 := by
        calc
          a.1*a.2 = 4*u+1 := hA.2.2
          _ = b.1*b.2 := hB.2.2.symm
          _ = a.1*b.2 := by rw [hEq]
      exact Nat.mul_left_cancel hA.1 heq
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
set_option maxHeartbeats 10000000
/-- The original shifted fibre cardinal bound also handles a complete
complex bilinear expression without losing alpha or beta restrictions.
Only the actual finite K,J supports enter the bound. -/
theorem parity_original_shift_two_bilinear_fibre_norm_le_tau434_four
    (K J : Finset ℕ) (u : ℕ)
    (α β : ℕ → ℂ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : ∀ m ∈ K, ‖α m‖ ≤ A)
    (hβ : ∀ n ∈ J, ‖β n‖ ≤ B) :
    ‖∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
      α z.1 * β z.2‖ ≤
      ((4*u+1).divisors.card:ℝ)*A*B := by
  let S := parityOriginalShiftTwoPositivePairFibre434Four K J u
  have hMain := norm_sum_le S (fun z => α z.1 * β z.2)
  have hBound (z : ℕ × ℕ) (hz : z ∈ S) :
      ‖α z.1 * β z.2‖ ≤ A*B := by
    have hmem := (Finset.mem_filter.mp hz).1
    have hp := Finset.mem_product.mp hmem
    rw [norm_mul]
    exact mul_le_mul (hα z.1 hp.1) (hβ z.2 hp.2)
      (norm_nonneg _) hA
  calc
    _ ≤ ∑ z ∈ S, ‖α z.1*β z.2‖ := hMain
    _ ≤ (S.card:ℝ)*(A*B) := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S
        (fun z => ‖α z.1*β z.2‖) (A*B) hBound
    _ ≤ ((4*u+1).divisors.card:ℝ)*(A*B) := by
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast parity_original_shift_two_positive_pair_card_le_tau434_four K J u)
        (mul_nonneg hA hB)
    _ = _ := by ring
end Green64Analytic.Parity
end
end
