module

public import Green64.Library.Weights.Part108
public import Green64PSubOne.Port.Library.Weights.Part035

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Weights.Part108` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
theorem source_echi_terminal_budget_eventually_four (r₀ : ℕ) (hr₀ : 1 ≤ r₀)
    (Ψ : ℝ → ℝ) (θ D B S V : ℝ) (hθ : 0 < θ) (hθu : θ < 1/2)
    (hD : 0 < D) (hB : 0 ≤ B) (hS : 0 ≤ S) (hV : 0 ≤ V) :
    let k := sourceDeletedCoefficientExponent+D+2
    let C := k+1
    let A := C+sourceDeletedCoefficientExponent+D+2
    ∀ᶠ L : ℝ in atTop, ∀ K T : ℕ,
      L^k ≤ (2:ℝ)^K → (2:ℝ)^T ≤ 2*Real.exp (θ*L) →
      (T:ℝ) ≤ sourceEchiTConstant θ*L →
      sourceEchiSmallScalarBudget r₀ L C A θ B S V+
        sourceEchiLargeScalarBudget r₀ Ψ L K T ≤
      sourceEchiTerminalConstant r₀ Ψ θ B S V*Real.exp L*L^(-D-2) := by
  dsimp only
  obtain ⟨hα,_⟩ := source_echi_alpha_bounds r₀ hr₀
  have hb1 := source_echi_exp_rpow_absorb (sourceOriginalQ0Scale r₀)
    (sourceDeletedCoefficientExponent+D+2+1+sourceDeletedCoefficientExponent) (-D-2) hα
  have hb2 := source_echi_exp_rpow_absorb (1/2-θ)
    sourceDeletedCoefficientExponent (-D-2) (by linarith)
  have hb3 := source_echi_exp_rpow_absorb (sourceOriginalQ0Scale r₀/2)
    (sourceDeletedCoefficientExponent+1) (-D-2) (by positivity)
  filter_upwards [hb1,hb2,hb3,eventually_ge_atTop (2:ℝ)] with L hb1 hb2 hb3 hL
  have hL0 : 0 < L := by linarith
  have hm : 0 ≤ sourceLogMellinMass Ψ := source_log_mellin_mass_nonneg Ψ
  have hT0 : 0 ≤ sourceEchiTConstant θ := by
    unfold sourceEchiTConstant
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  intro K T hK hT hTc
  let E : ℝ := Real.exp L*L^(-D-2)
  have hfirstSmall :
      L^(sourceDeletedCoefficientExponent+D+2+1)*L^sourceDeletedCoefficientExponent*
        (2*Real.exp L*B*L^(-(sourceDeletedCoefficientExponent+D+2+1+sourceDeletedCoefficientExponent+D+2))*V) =
      2*B*V*E := by
    dsimp [E]
    calc
      _ = 2*B*V*Real.exp L*
        (L^(sourceDeletedCoefficientExponent+D+2+1)*L^sourceDeletedCoefficientExponent*
          L^(-(sourceDeletedCoefficientExponent+D+2+1+sourceDeletedCoefficientExponent+D+2))) := by ring
      _ = _ := by rw [← Real.rpow_add hL0,← Real.rpow_add hL0]; ring_nf
  have hmaskSmall :
      L^(sourceDeletedCoefficientExponent+D+2+1)*L^sourceDeletedCoefficientExponent*
        (4*Real.exp ((1-sourceOriginalQ0Scale r₀)*L)*(θ/sourceOriginalQ0Scale r₀)*S) ≤
      4*(θ/sourceOriginalQ0Scale r₀)*S*E := by
    have hh := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 4*(θ/sourceOriginalQ0Scale r₀)*S)
    dsimp [E]
    rw [Real.rpow_add hL0] at hh
    nlinarith
  have hsmall : sourceEchiSmallScalarBudget r₀ L
      (sourceDeletedCoefficientExponent+D+2+1)
      (sourceDeletedCoefficientExponent+D+2+1+sourceDeletedCoefficientExponent+D+2) θ B S V ≤
      (2*B*V+4*(θ/sourceOriginalQ0Scale r₀)*S)*E := by
    unfold sourceEchiSmallScalarBudget
    rw [mul_add,hfirstSmall]
    nlinarith
  have hlarge1 : L^sourceDeletedCoefficientExponent*
      (8*(2:ℝ)^T*Real.exp (L/2)) ≤ 16*E := by
    have hh := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 8*L^sourceDeletedCoefficientExponent*Real.exp (L/2))
    have he : Real.exp (θ*L)*Real.exp (L/2) = Real.exp ((1-(1/2-θ))*L) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb := mul_le_mul_of_nonneg_left hb2 (by norm_num : (0:ℝ) ≤ 16)
    dsimp [E]
    rw [← he] at hb
    nlinarith
  have hlarge2 : L^sourceDeletedCoefficientExponent*
      (12*Real.sqrt Real.pi*(T:ℝ)*Real.exp ((1-sourceOriginalQ0Scale r₀/2)*L)) ≤
      12*Real.sqrt Real.pi*sourceEchiTConstant θ*E := by
    have hh := mul_le_mul_of_nonneg_left hTc (by positivity : 0 ≤ L^sourceDeletedCoefficientExponent*12*Real.sqrt Real.pi*Real.exp ((1-sourceOriginalQ0Scale r₀/2)*L))
    have hb := mul_le_mul_of_nonneg_left hb3 (by positivity : 0 ≤ 12*Real.sqrt Real.pi*sourceEchiTConstant θ)
    rw [Real.rpow_add hL0,Real.rpow_one] at hb
    dsimp [E]
    nlinarith
  have hlarge3 : L^sourceDeletedCoefficientExponent*
      (4*Real.pi*Real.exp L/(2:ℝ)^K) ≤ 4*Real.pi*E := by
    have hd := div_le_div_of_nonneg_left (by positivity : 0 ≤ L^sourceDeletedCoefficientExponent*4*Real.pi*Real.exp L)
      (Real.rpow_pos_of_pos hL0 _) hK
    have he : L^sourceDeletedCoefficientExponent*
        (4*Real.pi*Real.exp L/L^(sourceDeletedCoefficientExponent+D+2)) = 4*Real.pi*E := by
      dsimp [E]
      rw [div_eq_mul_inv,← Real.rpow_neg hL0.le]
      calc
        _ = 4*Real.pi*Real.exp L*(L^sourceDeletedCoefficientExponent*L^(-(sourceDeletedCoefficientExponent+D+2))) := by ring
        _ = _ := by rw [← Real.rpow_add hL0]; ring_nf
    calc
      _ = (L^sourceDeletedCoefficientExponent*4*Real.pi*Real.exp L)/(2:ℝ)^K := by ring
      _ ≤ _ := hd
      _ = L^sourceDeletedCoefficientExponent*(4*Real.pi*Real.exp L/L^(sourceDeletedCoefficientExponent+D+2)) := by ring
      _ = _ := he
  have hlarge : sourceEchiLargeScalarBudget r₀ Ψ L K T ≤
      sourceLogMellinMass Ψ*(16+12*Real.sqrt Real.pi*sourceEchiTConstant θ+4*Real.pi)*E := by
    unfold sourceEchiLargeScalarBudget
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hlarge1 hlarge2) hlarge3) hm
    nlinarith
  unfold sourceEchiTerminalConstant
  dsimp [E] at hsmall hlarge
  nlinarith
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
noncomputable def sourceShiftTwoDivisorMassFour (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ) (d : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (⌊2 * Real.exp L⌋₊+1),
    if d ∣ 4*u+1 then sourceOriginalMovingWeight r₀ Ψ L u else 0
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
noncomputable def sourceShiftTwoRemainderFour (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ) (d : ℕ) : ℝ :=
  sourceShiftTwoDivisorMassFour r₀ Ψ L d -
    sourceOriginalXA r₀
      (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
      (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ / (d.totient : ℝ)
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
def SourceShiftTwoCongruenceInputFour (r₀ : ℕ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ θ D : ℝ, 0 < θ → θ < 1/2 → 0 < D →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in Filter.atTop,
      (∑ d ∈ (Finset.range (⌊(Real.exp L)^θ⌋₊+1)).filter
        (fun d => Odd d ∧ Squarefree d), |sourceShiftTwoRemainderFour r₀ Ψ L d|) ≤
      C * (Real.exp L * L^(-D) +
        sourceOriginalXA r₀
          (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
          (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ * L^(-18:ℝ))
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
/-- For odd d, 4 is a unit modulo d. -/
theorem source_shift_four_isUnit_four (d : ℕ) (hd : Odd d) : IsUnit (4 : ZMod d) := by
  have h2 : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hd
  have h4 : Nat.Coprime 4 d := by simpa using Nat.Coprime.pow_left 2 h2
  exact_mod_cast (ZMod.isUnit_iff_coprime 4 d).mpr h4

/-- For odd d, d ∣ 4u+1 exactly when u is the class -4⁻¹ modulo d. -/
theorem source_shift_two_divisor_class_four (d u : ℕ) (hd : Odd d) :
    d ∣ 4*u+1 ↔ (u : ZMod d) = -(4 : ZMod d)⁻¹ := by
  have hinv : (4 : ZMod d) * (4 : ZMod d)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (source_shift_four_isUnit_four d hd)
  rw [← ZMod.natCast_eq_zero_iff (4*u+1) d]
  push_cast
  constructor
  · intro h
    linear_combination (4 : ZMod d)⁻¹ * h - (u : ZMod d) * hinv
  · intro h
    linear_combination 4 * h - hinv
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
theorem source_shift_two_neg_two_unit_four (d : ℕ) (hd : Odd d) :
    IsUnit (-(4 : ZMod d)⁻¹) := by
  have hinv : (4 : ZMod d)⁻¹ * (4 : ZMod d) = 1 := by
    rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (source_shift_four_isUnit_four d hd)
  exact (IsUnit.of_mul_eq_one _ hinv).neg
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
theorem source_shift_two_genuine_remainder_bound_four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ) (d : ℕ)
    (hd : Odd d) (hΨ : ∀ t, 0 ≤ Ψ t) :
    |sourceShiftTwoRemainderFour r₀ Ψ L d| ≤
      (sourceShiftTwoCharacterL1 r₀ Ψ L d +
        sourceShiftTwoNonunitMass r₀ Ψ L d) / (d.totient : ℝ) := by
  classical
  have hd0 : d ≠ 0 := by
    intro hzero
    subst d
    simpa using hd
  letI : NeZero d := ⟨hd0⟩
  have hφ : 0 < (d.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hw (u : ℕ) :
      0 ≤ sourceOriginalMovingWeight r₀ Ψ L u := by
    unfold sourceOriginalMovingWeight
    exact mul_nonneg (source_original_parity_pointwise _ _ _ _).1 (hΨ _)
  have hbound := source_unit_class_remainder_bound
    (Finset.range (⌊2*Real.exp L⌋₊+1))
    (sourceOriginalMovingWeight r₀ Ψ L) (source_shift_two_neg_two_unit_four d hd)
    (fun u _ => hw u)
  have hmass :
      (∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
        if (u : ZMod d) = -(4 : ZMod d)⁻¹ then sourceOriginalMovingWeight r₀ Ψ L u else 0) =
        sourceShiftTwoDivisorMassFour r₀ Ψ L d := by
    unfold sourceShiftTwoDivisorMassFour
    apply Finset.sum_congr rfl
    intro u hu
    exact if_congr (source_shift_two_divisor_class_four d u hd).symm rfl rfl
  have htotal :
      (∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
        sourceOriginalMovingWeight r₀ Ψ L u) =
      sourceOriginalXA r₀
        (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
        (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ := rfl
  rw [hmass, htotal] at hbound
  have hbound' : |(d.totient : ℝ) * sourceShiftTwoDivisorMassFour r₀ Ψ L d -
      sourceOriginalXA r₀
        (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
        (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ| ≤
      sourceShiftTwoCharacterL1 r₀ Ψ L d + sourceShiftTwoNonunitMass r₀ Ψ L d := by
    have hnonunit : sourceShiftTwoNonunitMass r₀ Ψ L d =
        ∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
          if ¬IsUnit (u : ZMod d) then sourceOriginalMovingWeight r₀ Ψ L u else 0 := by
      unfold sourceShiftTwoNonunitMass
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h : IsUnit (u : ZMod d) <;> simp [h]
    rw [hnonunit]
    have hdec :
        (fun a b : DirichletCharacter ℂ d => FunLike.toDecidableEq a b) =
        (fun a b : DirichletCharacter ℂ d => Classical.propDecidable (a = b)) :=
      Subsingleton.elim _ _
    have herase := congrArg
      (fun dec : DecidableEq (DirichletCharacter ℂ d) =>
        @Finset.erase (DirichletCharacter ℂ d) dec Finset.univ 1) hdec
    rw [herase] at hbound
    simpa only [sourceShiftTwoCharacterL1, dif_neg hd0] using hbound
  apply (le_div_iff₀ hφ).mpr
  have he :
        (d.totient : ℝ) * sourceShiftTwoRemainderFour r₀ Ψ L d =
        (d.totient : ℝ) * sourceShiftTwoDivisorMassFour r₀ Ψ L d -
          sourceOriginalXA r₀
            (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
            (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ := by
      unfold sourceShiftTwoRemainderFour
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hφ)]
  rw [← he, abs_mul, abs_of_pos hφ] at hbound'
  simpa [mul_comm] using hbound'
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
theorem source_shift_two_genuine_remainder_sum_four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ) (M : Finset ℕ)
    (hM : ∀ d ∈ M, Odd d) (hΨ : ∀ t, 0 ≤ Ψ t) :
    (∑ d ∈ M, |sourceShiftTwoRemainderFour r₀ Ψ L d|) ≤
      (∑ d ∈ M, sourceShiftTwoCharacterL1 r₀ Ψ L d / (d.totient : ℝ)) +
      (∑ d ∈ M, sourceShiftTwoNonunitMass r₀ Ψ L d / (d.totient : ℝ)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  simpa only [add_div] using
    source_shift_two_genuine_remainder_bound_four r₀ Ψ L d (hM d hd) hΨ
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
theorem source_shift_two_actual_range_remainder_sum_four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L θ : ℝ) (hΨ : ∀ t, 0 ≤ Ψ t) :
    let M := (Finset.range (⌊(Real.exp L)^θ⌋₊+1)).filter
      (fun d => Odd d ∧ Squarefree d)
    (∑ d ∈ M, |sourceShiftTwoRemainderFour r₀ Ψ L d|) ≤
      (∑ d ∈ M, sourceShiftTwoCharacterL1 r₀ Ψ L d / (d.totient : ℝ)) +
      (∑ d ∈ M, sourceShiftTwoNonunitMass r₀ Ψ L d / (d.totient : ℝ)) := by
  dsimp only
  apply source_shift_two_genuine_remainder_sum_four r₀ Ψ L _ _ hΨ
  intro d hd
  exact (Finset.mem_filter.mp hd).2.1
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
theorem source_shift_two_genuine_remainder_principal_discharged_four
    (r₀ : ℕ) (hr₀ : 1 ≤ r₀) (Ψ : ℝ → ℝ) (hΨ : ∀ t, 0 ≤ Ψ t)
    (θ : ℝ) (hθ : 0 < θ) (hθupper : θ < 1/2) :
    ∀ᶠ L : ℝ in atTop,
      let M := (Finset.range (⌊(Real.exp L)^θ⌋₊+1)).filter
        (fun d => Odd d ∧ Squarefree d)
      (∑ d ∈ M, |sourceShiftTwoRemainderFour r₀ Ψ L d|) ≤
        (∑ d ∈ M, sourceShiftTwoCharacterL1 r₀ Ψ L d / (d.totient : ℝ)) +
        (4 * Real.exp 1 / Real.log 2) *
          sourceOriginalXA r₀
            (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
            (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ * L^(-18 : ℝ) := by
  filter_upwards [source_shift_two_nonunit_full_range_saving
    r₀ hr₀ Ψ hΨ θ hθ hθupper] with L hnonunit
  dsimp only
  have hrem := source_shift_two_actual_range_remainder_sum_four r₀ Ψ L θ hΨ
  dsimp only at hrem
  exact hrem.trans (add_le_add (le_refl _) hnonunit)
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
theorem source_original_SW_congruence_input_four
    (hSW : SourcePrimeSiegelWalfisz) (r₀ : ℕ) (hr₀ : 1 ≤ r₀)
    (Ψ : ℝ → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : Function.support Ψ ⊆ Set.Icc (1:ℝ) 2)
    (hnon : ∀ t, 0 ≤ Ψ t) : SourceShiftTwoCongruenceInputFour r₀ Ψ := by
  intro θ D hθ hθu hD
  obtain ⟨C,hC,hbound⟩ := source_original_SW_Echi_saving hSW r₀ hr₀ Ψ hΨ hs θ D hθ hθu hD
  let c₀ : ℝ := 4*Real.exp 1/Real.log 2
  have hc₀ : 0 ≤ c₀ := by
    dsimp [c₀]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C+c₀,by positivity,?_⟩
  filter_upwards [hbound,source_shift_two_genuine_remainder_principal_discharged_four
    r₀ hr₀ Ψ hnon θ hθ hθu,eventually_gt_atTop (0:ℝ)] with L hc hr hL
  dsimp only at hr
  have hXA : 0 ≤ sourceOriginalXA r₀
    (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
    (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ :=
    source_original_XA_nonneg _ _ _ _ _ hnon
  have h1 := mul_nonneg hc₀ (by positivity : 0 ≤ Real.exp L*L^(-D))
  have h2 := mul_nonneg hC (mul_nonneg hXA (Real.rpow_nonneg hL.le (-18:ℝ)))
  dsimp [c₀] at h1 h2 ⊢
  nlinarith
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical FourierTransform ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
theorem source_shift_two_congruence_input_unconditional_four
    (r₀ : ℕ) (hr₀ : 1 ≤ r₀)
    (Ψ : ℝ → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : Function.support Ψ ⊆ Set.Icc (1:ℝ) 2)
    (hnon : ∀ t, 0 ≤ Ψ t) : SourceShiftTwoCongruenceInputFour r₀ Ψ :=
  source_original_SW_congruence_input_four sourcePrimeSiegelWalfisz_unconditional
    r₀ hr₀ Ψ hΨ hs hnon
end Green64Analytic.SourceBlockSieve
end
end

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
open scoped BigOperators Classical
namespace Green64Analytic.SourceBlockSieve
/-- Exact distinct-prime product divisibility, preserving repeated factors of u. -/
theorem shift_two_prime_product_dvd_iff_four (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) (u : ℕ) :
    (∏ p ∈ s, p) ∣ 4*u+1 ↔ ∀ p ∈ s, p ∣ 4*u+1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hps : p.Prime := hp p (Finset.mem_insert_self _ _)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply hps.coprime_iff_not_dvd.mpr
      intro hdiv
      have he : p = q := (Nat.dvd_prime (hs q hq)).mp hdiv |>.resolve_left hps.ne_one
      exact hn (he ▸ hq)
    rw [Finset.prod_insert hn]
    constructor
    · intro h
      have h1 := dvd_trans (dvd_mul_right p (∏ q ∈ s, q)) h
      have h2 := dvd_trans (dvd_mul_left (∏ q ∈ s, q) p) h
      intro q hq
      rcases Finset.mem_insert.mp hq with he | hq
      · simpa [he] using h1
      · exact (ih hs).mp h2 q hq
    · intro h
      have h1 := h p (Finset.mem_insert_self _ _)
      have h2 : ∀ q ∈ s, q ∣ 4*u+1 := fun q hq => h q (Finset.mem_insert_of_mem hq)
      exact hc.mul_dvd_of_dvd_of_dvd h1 ((ih hs).mpr h2)
end Green64Analytic.SourceBlockSieve
end

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
open scoped BigOperators Classical
namespace Green64Analytic.SourceBlockSieve
noncomputable def sourceShiftTwoBadFour (P : Finset ℕ) (u : ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ 4*u+1)
end Green64Analytic.SourceBlockSieve
end

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
open scoped BigOperators Classical
namespace Green64Analytic.SourceBlockSieve
noncomputable def sourceShiftTwoSiftedMassFour
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ) (P : Finset ℕ) : ℝ :=
  ∑ u ∈ Finset.range (⌊2 * Real.exp L⌋₊+1),
    if ∀ p ∈ P, ¬p ∣ 4*u+1 then sourceOriginalMovingWeight r₀ Ψ L u else 0
end Green64Analytic.SourceBlockSieve
end

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
open scoped BigOperators Classical
namespace Green64Analytic.SourceBlockSieve
/-- Every block-sieve intersection is exactly the genuine shifted residue mass;
its remainder is defined from A, with no assumed distribution conclusion. -/
theorem source_shift_two_exact_block_moment_four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ) (P s : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hs : s ⊆ P) :
    (∑ u ∈ Finset.range (⌊2 * Real.exp L⌋₊+1),
      sourceOriginalMovingWeight r₀ Ψ L u *
        ∏ p ∈ s, if p ∈ sourceShiftTwoBadFour P u then (1:ℝ) else 0) =
    sourceOriginalXA r₀
      (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
      (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ *
        (∏ p ∈ s, sourceShiftTwoLocalDensity p) +
          sourceShiftTwoRemainderFour r₀ Ψ L (∏ p ∈ s, p) := by
            classical
  have hIndicator (u : ℕ) :
      (∏ p ∈ s, if p ∈ sourceShiftTwoBadFour P u then (1:ℝ) else 0) =
        if (∏ p ∈ s, p) ∣ 4*u+1 then 1 else 0 := by
          classical
    calc
      _ = ∏ p ∈ s, if p ∣ 4*u+1 then (1:ℝ) else 0 := by
        classical
        apply Finset.prod_congr rfl
        intro p hps
        simp [sourceShiftTwoBadFour, hs hps]
      _ = if ∀ p ∈ s, p ∣ 4*u+1 then 1 else 0 := by
        by_cases hi : ∀ p ∈ s, p ∣ 4*u+1
        · rw [if_pos hi]
          exact Finset.prod_eq_one (fun p hps => if_pos (hi p hps))
        · rw [if_neg hi]
          push_neg at hi
          obtain ⟨p,hps,hnd⟩ := hi
          exact Finset.prod_eq_zero hps (if_neg hnd)
      _ = _ := by
        have hi := shift_two_prime_product_dvd_iff_four s (fun p hps => hp p (hs hps)) u
        by_cases hd : (∏ p ∈ s, p) ∣ 4*u+1
        · rw [if_pos hd, if_pos (hi.mp hd)]
        · have hn : ¬∀ p ∈ s, p ∣ 4*u+1 := fun h => hd (hi.mpr h)
          simp [hd, hn]
  simp_rw [hIndicator]
  have hMass : (∑ u ∈ Finset.range (⌊2 * Real.exp L⌋₊+1),
      sourceOriginalMovingWeight r₀ Ψ L u *
        (if (∏ p ∈ s, p) ∣ 4*u+1 then (1:ℝ) else 0)) =
      sourceShiftTwoDivisorMassFour r₀ Ψ L (∏ p ∈ s, p) := by
        classical
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hd : (∏ p ∈ s, p) ∣ 4*u+1 <;> simp [sourceShiftTwoDivisorMassFour, hd]
  rw [hMass, ← source_shift_two_local_density_product s (fun p hps => hp p (hs hps))]
  unfold sourceShiftTwoRemainderFour sourceShiftTwoLocalDensity
  rw [div_eq_mul_inv]
  ring
end Green64Analytic.SourceBlockSieve
end

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
open scoped BigOperators Classical
namespace Green64Analytic.SourceBlockSieve
/-- Exact source-weight specialization of the two-sided block sieve.
The error uses the shifted source remainder; every constant and the level
are kept explicit, including the h=2 case. No Type II theorem is assumed. -/
theorem source_shift_two_block_sieve_four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L z C : ℝ)
    (J h : ℕ) (blocks : Fin J → Finset ℕ)
    (hz : 1 < z) (hh : 2 ≤ h) (heven : Even h) (hC : 0 ≤ C)
    (hΨ : ∀ t, 0 ≤ Ψ t)
    (hp : ∀ j p, p ∈ blocks j → p.Prime ∧ 3 ≤ p ∧
      z^((1/2:ℝ)^(j.val+1)) < (p:ℝ) ∧ (p:ℝ) ≤ z^((1/2:ℝ)^j.val))
    (hblock : ∀ j, (∑ p ∈ blocks j, sourceShiftTwoLocalDensity p) ≤ C) :
    let P := Finset.univ.biUnion blocks
    let XA := sourceOriginalXA r₀
      (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
      (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ
    let V₁ := ∏ p ∈ P, (1-sourceShiftTwoLocalDensity p)
    let ρ := ((Real.exp (Real.exp 1*C)/(1-Real.exp (-1)))/Real.exp (-C/(1/2))) * Real.exp (-(h:ℝ))
    let E := ∑ d ∈ ((∏ p ∈ P, p).divisors.filter
      (fun d : ℕ => Squarefree d ∧ (d:ℝ) ≤ z^(4*(h:ℝ)+2))),
        |sourceShiftTwoRemainderFour r₀ Ψ L d|
    XA*V₁*(1-ρ*Real.exp ρ)-E ≤ sourceShiftTwoSiftedMassFour r₀ Ψ L P ∧
      sourceShiftTwoSiftedMassFour r₀ Ψ L P ≤ XA*V₁*Real.exp ρ+E := by
        classical
  dsimp only
  let P := Finset.univ.biUnion blocks
  have hP : ∀ p ∈ P, p.Prime := by
    classical
    intro p hpm
    obtain ⟨j,_,hpj⟩ := Finset.mem_biUnion.mp hpm
    exact (hp j p hpj).1
  have hg : ∀ j p, p ∈ blocks j →
      0 ≤ sourceShiftTwoLocalDensity p ∧ sourceShiftTwoLocalDensity p ≤ 1-(1/2:ℝ) := by
        classical
    intro j p hpj
    have hprime := (hp j p hpj).1
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (hp j p hpj).2.1
    have hg : sourceShiftTwoLocalDensity p = ((p:ℝ)-1)⁻¹ := by
      classical
      simp [sourceShiftTwoLocalDensity, Nat.totient_prime hprime, Nat.cast_sub hprime.one_le]
    rw [hg, inv_eq_one_div]
    have hpos : 0 < (p:ℝ)-1 := by linarith
    constructor
    · exact div_nonneg (by norm_num) hpos.le
    · apply (div_le_iff₀ hpos).mpr
      nlinarith
  have hS : (∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
      sourceOriginalMovingWeight r₀ Ψ L u *
        (if ∀ j, blocks j ∩ sourceShiftTwoBadFour P u = ∅ then (1:ℝ) else 0)) =
        sourceShiftTwoSiftedMassFour r₀ Ψ L P := by
          classical
    unfold sourceShiftTwoSiftedMassFour
    apply Finset.sum_congr rfl
    intro u hu
    have hi : (∀ j, blocks j ∩ sourceShiftTwoBadFour P u = ∅) ↔
        ∀ p ∈ P, ¬p ∣ 4*u+1 := by
          classical
      constructor
      · intro h p hpm hdiv
        obtain ⟨j,_,hpj⟩ := Finset.mem_biUnion.mp hpm
        have hm : p ∈ blocks j ∩ sourceShiftTwoBadFour P u := by
          classical
          simp [hpj, sourceShiftTwoBadFour, hpm, hdiv]
        rw [h j] at hm
        exact Finset.notMem_empty _ hm
      · intro h j
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hpm
        have hm := Finset.mem_inter.mp hpm
        have hb := Finset.mem_filter.mp hm.2
        exact h p hb.1 hb.2
    rw [if_congr hi rfl rfl]
    by_cases h : ∀ p ∈ P, ¬p ∣ 4*u+1 <;> simp [h]
  have hresult := Green64Analytic.SieveContinuation.weighted_block_sieve
    h J blocks z C (1/2) (Finset.range (⌊2*Real.exp L⌋₊+1))
    (sourceOriginalMovingWeight r₀ Ψ L) (sourceShiftTwoBadFour P)
    sourceShiftTwoLocalDensity (sourceShiftTwoRemainderFour r₀ Ψ L)
    (sourceOriginalXA r₀
      (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
      (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ)
    hz hh heven hC (by norm_num)
    (source_original_XA_nonneg _ _ _ _ _ hΨ)
    (fun u hu => mul_nonneg (source_original_parity_pointwise _ _ _ _).1 (hΨ _))
    (fun j p hpj => ⟨(hp j p hpj).1,(hp j p hpj).2.2⟩) hg hblock
    (fun s hs => source_shift_two_exact_block_moment_four r₀ Ψ L P s hP hs)
  dsimp only at hresult
  rw [hS] at hresult
  exact hresult
end Green64Analytic.SourceBlockSieve
end
