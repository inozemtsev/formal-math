module

public import Green64.Library.Weights.Part035
public import Green64PSubOne.Port.Library.Weights.Part005

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Weights.Part035` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
set_option maxHeartbeats 4500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
/-- Actual product-two box count minus its proved CRT main term.
The value outside squarefree sieve moduli is set to zero solely to
form ordinary finite sums; all counted moduli below are squarefree. -/
noncomputable def parityOriginalShiftTwoMaskedRemainder434Four
    (D d A B C E : ℕ) (rough banned : ℕ → Bool) : ℝ :=
  if hd : Squarefree d then
    ((parityOriginalShiftTwoIntegerBox434Four D d
      (parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned) A B C E).card : ℝ) -
      ((D.totient * ∏ p ∈ d.primeFactors, localNu p (rough p) (banned p) : ℕ) : ℝ) *
        (((B - A : ℕ) : ℝ) * ((E - C : ℕ) : ℝ) / ((D * d : ℕ) : ℝ) ^ 2)
  else 0
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
/-- Original6.6 for the actual shift-two box, with explicit absolute
constants and all local masks. AssignmentD can have prime powers. -/
theorem parity_original_shift_two_masked_remainder_bound434_four
    (D d A B C E : ℕ) (hD : 0 < D) (hd : Squarefree d)
    (hDd : D.Coprime d) (h2D : Nat.Coprime 2 D)
    (rough banned : ℕ → Bool) (hBannedTwo : banned 2 = false)
    (hAB : A ≤ B) (hCE : C ≤ E) :
    |parityOriginalShiftTwoMaskedRemainder434Four D d A B C E rough banned| ≤
      (d.divisors.card : ℝ) ^ 2 *
        (2 * (((B - A : ℕ) : ℝ) + ((E - C : ℕ) : ℝ)) +
          4 * (D : ℝ) * (d : ℝ)) := by
  rw [parityOriginalShiftTwoMaskedRemainder434Four, dif_pos hd]
  have hb := parity_original_shift_two_masked_integer_box_error434_four
    D d A B C E hD hd hDd h2D rough banned hBannedTwo hAB hCE
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hc :
      ((D.totient * ∏ p ∈ d.primeFactors, localNu p (rough p) (banned p) : ℕ) : ℝ) ≤
        (D : ℝ) * (d : ℝ) * (d.divisors.card : ℝ) ^ 2 := by
    calc
      _ ≤ (D : ℝ) * ((d : ℝ) * (d.divisors.card : ℝ) ^ 2) := by
        exact_mod_cast Nat.mul_le_mul (Nat.totient_le D)
          (localNu_product_le_divisorSquare d hd rough banned)
      _ = _ := by ring
  have hfactor :
      0 ≤ 4 + 2 * (((B - A : ℕ) : ℝ) + ((E - C : ℕ) : ℝ)) /
        ((D * d : ℕ) : ℝ) := by positivity
  calc
    _ ≤ _ := hb
    _ ≤ ((D : ℝ) * (d : ℝ) * (d.divisors.card : ℝ) ^ 2) *
        (4 + 2 * (((B - A : ℕ) : ℝ) + ((E - C : ℕ) : ℝ)) /
          ((D * d : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hc hfactor
    _ = _ := by
      push_cast
      field_simp [hDR, hdR]
      <;> ring
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
/-- Original6.7 finite remainder sum, using the already native
all-integer divisor second moment. The carrier may retain every
squarefree/coprimality/source restriction; only the upper bound is
enlarged to all positive integers up to the exact natural levelZ. -/
theorem parity_original_shift_two_masked_remainder_sum434_four
    (D Z A B C E : ℕ) (hD : 0 < D) (h2D : Nat.Coprime 2 D)
    (rough banned : ℕ → Bool) (hBannedTwo : banned 2 = false)
    (hAB : A ≤ B) (hCE : C ≤ E)
    (T : Finset ℕ) (hT : T ⊆ Finset.Ioc 0 Z)
    (hSquarefree : ∀ d ∈ T, Squarefree d)
    (hCoprime : ∀ d ∈ T, D.Coprime d) :
    (∑ d ∈ T, |parityOriginalShiftTwoMaskedRemainder434Four D d A B C E rough banned|) ≤
      (2 * (((B - A : ℕ) : ℝ) + ((E - C : ℕ) : ℝ)) * (Z : ℝ) +
        4 * (D : ℝ) * (Z : ℝ) ^ 2) * (1 + Real.log (Z : ℝ)) ^ 3 := by
  let M : ℝ := ((B - A : ℕ) : ℝ) + ((E - C : ℕ) : ℝ)
  let C0 : ℝ := 2 * M + 4 * (D : ℝ) * (Z : ℝ)
  have hC0 : 0 ≤ C0 := by dsimp [C0, M]; positivity
  have hPoint (d : ℕ) (hd : d ∈ T) :
      |parityOriginalShiftTwoMaskedRemainder434Four D d A B C E rough banned| ≤
        (d.divisors.card : ℝ) ^ 2 * C0 := by
    have hle : d ≤ Z := (Finset.mem_Ioc.mp (hT hd)).2
    have hleR : (d : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hle
    have hfactor : 2 * M + 4 * (D : ℝ) * (d : ℝ) ≤ C0 := by
      dsimp [C0]
      nlinarith [mul_le_mul_of_nonneg_left hleR (show 0 ≤ 4 * (D : ℝ) by positivity)]
    exact (parity_original_shift_two_masked_remainder_bound434_four
      D d A B C E hD (hSquarefree d hd) (hCoprime d hd) h2D
      rough banned hBannedTwo hAB hCE).trans
      (mul_le_mul_of_nonneg_left hfactor (sq_nonneg _))
  have hsum :
      (∑ d ∈ T, (d.divisors.card : ℝ) ^ 2) ≤
        ∑ d ∈ Finset.Ioc 0 Z, (d.divisors.card : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hT (by intro d _ _; exact sq_nonneg _)
  calc
    _ ≤ ∑ d ∈ T, (d.divisors.card : ℝ) ^ 2 * C0 :=
      Finset.sum_le_sum hPoint
    _ = (∑ d ∈ T, (d.divisors.card : ℝ) ^ 2) * C0 := by rw [Finset.sum_mul]
    _ ≤ (∑ d ∈ Finset.Ioc 0 Z, (d.divisors.card : ℝ) ^ 2) * C0 :=
      mul_le_mul_of_nonneg_right hsum hC0
    _ ≤ ((Z : ℝ) * (1 + Real.log (Z : ℝ)) ^ 3) * C0 :=
      mul_le_mul_of_nonneg_right
        (Green64Analytic.CorrelationMellin.source_all_integer_divisor_second_moment Z) hC0
    _ = _ := by dsimp [C0, M]; ring
end Green64Analytic.SourceCRT
end
