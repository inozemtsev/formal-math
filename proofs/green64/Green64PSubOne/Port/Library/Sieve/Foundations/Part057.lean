module

public import Green64.Library.Sieve.Foundations.Part057
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part056

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part057` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
open Filter
open scoped BigOperators Classical
namespace Green64Analytic.SourceBlockSieve
open SourceCRT
/-- Actual source assignments and uniform Boolean masks, with the exact
product-two sieve error at each assignment. -/
noncomputable def parityOriginalAssignmentBoxErrorAverage434Four
    {T G : Type} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
    (r : ℕ) (Q : T → Finset ℕ) (P : G → Finset ℕ) (z : ℝ)
    (J A B C E : ℕ) (rough : ℕ → Bool) : ℝ :=
  ∑ a : (j : T) → Fin r → {p // p ∈ Q j},
    ∑ marks : (g : G) → {p // p ∈ P g},
      parityAssignmentNormalization434 T r P *
        ∑ S ∈ (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks)).powerset,
          (1/2 : ℝ)^(parityAssignmentMaskUniverse434 P
            (parityAssignmentModulus434 r Q P a marks)).card *
          parityOriginalShiftTwoSieveError434Four 2
            (parityAssignmentModulus434 r Q P a marks) A B C E z
            (Finset.univ.biUnion (fun j : Fin J =>
              sourceNaturalOddPrimeBlock (parityAssignmentModulus434 r Q P a marks) z j.val))
            rough
            (fun p => decide (p ∈
              parityAssignmentDetBans434 z (Finset.univ.biUnion P)
                (parityAssignmentModulus434 r Q P a marks) ∪
              (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S)))
end Green64Analytic.SourceBlockSieve
end

section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
open Filter
open scoped BigOperators Classical
namespace Green64Analytic.SourceBlockSieve
open SourceCRT
/-- Uniform mask averaging spends no factor equal to the number of masks.
The statement uses the actual finite error support, not an assumed ledger. -/
theorem parity_assignment_box_error_average_two_moments434_four
    {T G : Type} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
    (r : ℕ) (Q : T → Finset ℕ) (P : G → Finset ℕ) (z : ℝ) (hz : 1 < z)
    (J A B C E : ℕ) (rough : ℕ → Bool) (hAB : A ≤ B) (hCE : C ≤ E)
    (hD : ∀ (a : (j : T) → Fin r → {p // p ∈ Q j})
      (marks : (g : G) → {p // p ∈ P g}),
      0 < parityAssignmentModulus434 r Q P a marks ∧
        Nat.Coprime 2 (parityAssignmentModulus434 r Q P a marks))
    (hTwo : ∀ (a : (j : T) → Fin r → {p // p ∈ Q j})
      (marks : (g : G) → {p // p ∈ P g})
      S, S ∈ (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks)).powerset →
      2 ∉ parityAssignmentDetBans434 z (Finset.univ.biUnion P)
        (parityAssignmentModulus434 r Q P a marks) ∪
        (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S))
    (M0 M1 : ℝ)
    (hm0 : (∑ _a : (j : T) → Fin r → {p // p ∈ Q j},
      ∑ _marks : (g : G) → {p // p ∈ P g}, parityAssignmentNormalization434 T r P) ≤ M0)
    (hm1 : (∑ a : (j : T) → Fin r → {p // p ∈ Q j},
      ∑ marks : (g : G) → {p // p ∈ P g},
        parityAssignmentNormalization434 T r P *
          (parityAssignmentModulus434 r Q P a marks : ℝ)) ≤ M1) :
    let Z := ⌊z^(10 : ℝ)⌋₊
    parityOriginalAssignmentBoxErrorAverage434Four r Q P z J A B C E rough ≤
      (2 * (((B-A : ℕ) : ℝ) + ((E-C : ℕ) : ℝ)) * (Z : ℝ) * M0 +
        4 * (Z : ℝ)^2 * M1) * (1+Real.log (Z : ℝ))^3 := by
  classical
  dsimp only
  let Z := ⌊z^(10 : ℝ)⌋₊
  let eta := parityAssignmentNormalization434 T r P
  let c0 : ℝ := 2 * (((B-A : ℕ) : ℝ) + ((E-C : ℕ) : ℝ)) * (Z : ℝ)
  let c1 : ℝ := 4 * (Z : ℝ)^2
  let F : ℝ := (1+Real.log (Z : ℝ))^3
  have hzpow : 1 ≤ z^(10 : ℝ) := Real.one_le_rpow hz.le (by norm_num)
  have hZ : 1 ≤ Z := Nat.le_floor
    (show ((1 : ℕ) : ℝ) ≤ z^(10 : ℝ) by simpa only [Nat.cast_one] using hzpow)
  have hZR : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hF : 0 ≤ F := pow_nonneg (by linarith [Real.log_nonneg hZR]) _
  have he : 0 ≤ eta := parity_assignment_normalization_nonneg434 T r P
  have havg (a : (j : T) → Fin r → {p // p ∈ Q j})
      (marks : (g : G) → {p // p ∈ P g}) :
      (∑ S ∈ (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks)).powerset,
        (1/2 : ℝ)^(parityAssignmentMaskUniverse434 P
          (parityAssignmentModulus434 r Q P a marks)).card *
        parityOriginalShiftTwoSieveError434Four 2
          (parityAssignmentModulus434 r Q P a marks) A B C E z
          (Finset.univ.biUnion (fun j : Fin J =>
            sourceNaturalOddPrimeBlock (parityAssignmentModulus434 r Q P a marks) z j.val))
          rough (fun p => decide (p ∈ parityAssignmentDetBans434 z (Finset.univ.biUnion P)
            (parityAssignmentModulus434 r Q P a marks) ∪
              (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S)))) ≤
      (c0 + c1*(parityAssignmentModulus434 r Q P a marks : ℝ))*F := by
    calc
      _ ≤ ∑ _S ∈ (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks)).powerset,
          (1/2 : ℝ)^(parityAssignmentMaskUniverse434 P
            (parityAssignmentModulus434 r Q P a marks)).card *
          ((c0+c1*(parityAssignmentModulus434 r Q P a marks : ℝ))*F) := by
        apply Finset.sum_le_sum
        intro S hS
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hb := parity_original_shift_two_box_sieve_error_bound434_four 2 J
          (parityAssignmentModulus434 r Q P a marks) A B C E z hz
          (hD a marks).1 (hD a marks).2 rough
          (fun p => decide (p ∈ parityAssignmentDetBans434 z (Finset.univ.biUnion P)
            (parityAssignmentModulus434 r Q P a marks) ∪
              (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S)))
          (by simp only [hTwo a marks S hS, decide_false]) hAB hCE
        dsimp only at hb
        norm_num only [Nat.cast_ofNat] at hb
        calc
          _ ≤ (2 * (((B-A : ℕ) : ℝ) + ((E-C : ℕ) : ℝ)) * (Z : ℝ) +
              4 * (parityAssignmentModulus434 r Q P a marks : ℝ) * (Z : ℝ)^2) * F := hb
          _ = _ := by dsimp [c0,c1]; ring
      _ = _ := by rw [← Finset.sum_mul, parity_uniform_half_mask_normalized434, one_mul]
  have htotal :
      parityOriginalAssignmentBoxErrorAverage434Four r Q P z J A B C E rough ≤
      ∑ a : (j : T) → Fin r → {p // p ∈ Q j},
        ∑ marks : (g : G) → {p // p ∈ P g},
          eta * ((c0+c1*(parityAssignmentModulus434 r Q P a marks : ℝ))*F) := by
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro marks hm
    exact mul_le_mul_of_nonneg_left (havg a marks) he
  have halgebra :
      (∑ a : (j : T) → Fin r → {p // p ∈ Q j},
        ∑ marks : (g : G) → {p // p ∈ P g},
          eta * ((c0+c1*(parityAssignmentModulus434 r Q P a marks : ℝ))*F)) =
      (c0*(∑ _a : (j : T) → Fin r → {p // p ∈ Q j},
          ∑ _marks : (g : G) → {p // p ∈ P g}, eta) +
       c1*(∑ a : (j : T) → Fin r → {p // p ∈ Q j},
          ∑ marks : (g : G) → {p // p ∈ P g},
            eta*(parityAssignmentModulus434 r Q P a marks : ℝ)))*F := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro marks hm
    ring
  rw [halgebra] at htotal
  exact htotal.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hm0 (by dsimp [c0]; positivity))
      (mul_le_mul_of_nonneg_left hm1 (by dsimp [c1]; positivity))) hF)
end Green64Analytic.SourceBlockSieve
end

section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
open Filter
open scoped BigOperators Classical
namespace Green64Analytic.SourceBlockSieve
open SourceCRT
/-- Actual original6.9 assignment/mask error aggregation at literal depth.
Every assignment premise comes from the source; both factor lengths remain. -/
theorem parity_original_literal_assignment_box_errors434_four :
    ∀ᶠ L : ℝ in atTop, ∀ (J A B C E : ℕ) (rough : ℕ → Bool),
      A ≤ B → C ≤ E →
      let d := sourceOriginalLiteralDepth 20 L
      let Q := fun j : parityOriginalAssignmentTail434 d => sourceOriginalQActualBands 20 d L j.val
      let P := sourceOriginalPAllActualBands 20 L
      let z := Real.exp (parityOriginalAssignmentTheta434 * L)
      let Z := ⌊z^(10 : ℝ)⌋₊
      parityOriginalAssignmentBoxErrorAverage434Four 20 Q P z J A B C E rough ≤
        (200 : ℝ)^400 * sourceOriginalQActualHQ 20 d L *
          (2 * (((B-A : ℕ) : ℝ) + ((E-C : ℕ) : ℝ)) * (Z : ℝ) * Real.exp (L/20) +
            4 * (Z : ℝ)^2 * Real.exp (L/10)) * (1+Real.log (Z : ℝ))^3 := by
  filter_upwards [parity_original_literal_assignment_three_moments434,
    parity_original_literal_assignment_CRT_inputs_eventually434,
    eventually_gt_atTop (0 : ℝ)] with L hm hc hL
  intro J A B C E rough hAB hCE
  dsimp only at hm hc ⊢
  have htheta : 0 < parityOriginalAssignmentTheta434 := by
    norm_num [parityOriginalAssignmentTheta434]
  have hz : 1 < Real.exp (parityOriginalAssignmentTheta434*L) :=
    Real.one_lt_exp_iff.mpr (mul_pos htheta hL)
  have h := parity_assignment_box_error_average_two_moments434_four 20
    (fun j : parityOriginalAssignmentTail434 (sourceOriginalLiteralDepth 20 L) =>
      sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L j.val)
    (sourceOriginalPAllActualBands 20 L)
    (Real.exp (parityOriginalAssignmentTheta434*L)) hz J A B C E rough hAB hCE
    (fun a marks => ⟨(hc a marks).1,(hc a marks).2.1⟩)
    (by
      intro a marks S hS htwo
      have h3 := ((hc a marks).2.2 S hS 2 htwo).2.1
      omega)
    _ _ hm.2.2.1 hm.2.2.2
  convert h using 1 <;> ring
end Green64Analytic.SourceBlockSieve
end

section
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
open Filter
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
theorem parity_assignment_rough_pairs_le_actual_box_sieve434_four
    {T G : Type} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
    (r : ℕ) (Q : T → Finset ℕ) (P : G → Finset ℕ) (z W : ℝ) (hz : 1 < z)
    (K N : Finset ℕ) (J A B C E : ℕ)
    (hK : K ⊆ Finset.Ico A B) (hN : N ⊆ Finset.Ico C E)
    (hD : ∀ (a : (j : T) → Fin r → {p // p ∈ Q j})
      (marks : (g : G) → {p // p ∈ P g}), 0 < parityAssignmentModulus434 r Q P a marks) :
    parityOriginalAssignmentPairBound434Four r Q P z K N
      (fun xy => sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2) ≤
    parityOriginalAssignmentBoxMainAverage434 r Q P z W J A B C E +
    parityOriginalAssignmentBoxErrorAverage434Four r Q P z J A B C E
      (fun p => decide ((p : ℝ) ≤ W)) := by
  classical
  unfold parityOriginalAssignmentPairBound434Four parityOriginalAssignmentBoxMainAverage434
    parityOriginalAssignmentBoxErrorAverage434Four
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro marks hm
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (parity_assignment_normalization_nonneg434 T r P)
  apply Finset.sum_le_sum
  intro S hS
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let D := parityAssignmentModulus434 r Q P a marks
  let Bans := parityAssignmentDetBans434 z (Finset.univ.biUnion P) D ∪
    (parityAssignmentMaskUniverse434 P D \ S)
  let PP := Finset.univ.biUnion (fun j : Fin J => sourceNaturalOddPrimeBlock D z j.val)
  have hpp (p : ℕ) (hp : p ∈ PP) : p.Prime := by
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    exact (source_natural_block_prime D z j.val p hpj).1
  have hpp3 (p : ℕ) (hp : p ∈ PP) : 3 ≤ p := by
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    exact source_natural_block_odd D z j.val p hpj
  have hs :
      ((parityOriginalAssignmentSiftedPairs434Four K N
        (fun xy => sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2) D Bans).card : ℝ) ≤
      (parityOriginalShiftTwoBoxSifted434Four D A B C E PP
        (fun p => decide ((p : ℝ) ≤ W)) (fun p => decide (p ∈ Bans))).card := by
    exact_mod_cast Finset.card_le_card
      (parity_original_assignment_pairs_subset_box434_four K N A B C E D W Bans PP hK hN hpp hpp3)
  exact hs.trans (parity_original_shift_two_box_sieve434_four 2 J D A B C E z hz
    (by norm_num) (by norm_num) (hD a marks)
    (fun p => decide ((p : ℝ) ≤ W)) (fun p => decide (p ∈ Bans)))
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
open Filter
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- Genuine weighted Parity source in arbitrary unchanged integer rectangles.
The exact source-to-sieve chain and all assignment/mask errors are discharged.
Only the explicit Euler main term is left for the subsequent analytic bound. -/
theorem parity_original_literal_weighted_box_sieve434_four :
    ∀ᶠ L : ℝ in atTop,
      ∀ (rho : ℝ), |rho| ≤ 1 →
      ∀ (Psi : ℝ → ℝ), Psi 0 = 0 → (∀ x, 0 ≤ Psi x) → (∀ x, Psi x ≤ 1) →
      ∀ (W : ℝ) (K N : Finset ℕ) (J A B C E Y : ℕ),
      K ⊆ Finset.Ico A B → N ⊆ Finset.Ico C E → A ≤ B → C ≤ E →
      let d := sourceOriginalLiteralDepth 20 L
      let Q := fun j : parityOriginalAssignmentTail434 d => sourceOriginalQActualBands 20 d L j.val
      let P := sourceOriginalPAllActualBands 20 L
      let z := Real.exp (parityOriginalAssignmentTheta434 * L)
      let Z := ⌊z^(10 : ℝ)⌋₊
      (∑ u ∈ Finset.range (Y+1),
        (parityWeight d L rho u * Psi ((u : ℝ)/Real.exp L)) *
          ∑ xy ∈ parityOriginalShiftTwoPositivePairFibre434Four K N u,
            if sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2 then (1 : ℝ) else 0) ≤
      parityOriginalAssignmentBoxMainAverage434 20 Q P z W J A B C E +
      (200 : ℝ)^400 * sourceOriginalQActualHQ 20 d L *
        (2 * (((B-A : ℕ) : ℝ) + ((E-C : ℕ) : ℝ)) * (Z : ℝ) * Real.exp (L/20) +
          4 * (Z : ℝ)^2 * Real.exp (L/10)) * (1+Real.log (Z : ℝ))^3 := by
  filter_upwards [parity_original_literal_assignment_box_errors434_four,
    parity_original_literal_assignment_CRT_inputs_eventually434,
    eventually_gt_atTop (0 : ℝ)] with L herr hcrt hL
  intro rho hrho Psi hPsi0 hPsiNonneg hPsiOne W K N J A B C E Y hK hN hAB hCE
  dsimp only at hcrt ⊢
  have htheta : 0 < parityOriginalAssignmentTheta434 := by norm_num [parityOriginalAssignmentTheta434]
  have hz : 1 < Real.exp (parityOriginalAssignmentTheta434*L) :=
    Real.one_lt_exp_iff.mpr (mul_pos htheta hL)
  have hs := parity_original_weighted_fibre_le_assignment_pairs434_four
    (sourceOriginalLiteralDepth 20 L) L hL rho hrho Psi hPsi0 hPsiNonneg hPsiOne K N
    (fun xy => sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2) Y
  have hb := parity_assignment_rough_pairs_le_actual_box_sieve434_four 20
    (fun j : parityOriginalAssignmentTail434 (sourceOriginalLiteralDepth 20 L) =>
      sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L j.val)
    (sourceOriginalPAllActualBands 20 L) (Real.exp (parityOriginalAssignmentTheta434*L)) W hz
    K N J A B C E hK hN (fun a marks => (hcrt a marks).1)
  have hfinal := (hs.trans hb).trans
    (add_le_add le_rfl (herr J A B C E (fun p => decide ((p : ℝ) ≤ W)) hAB hCE))
  refine le_trans ?_ hfinal
  apply Finset.sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (parity_original_parity_A_nonneg434 (sourceOriginalLiteralDepth 20 L) L rho hrho u)
    (hPsiNonneg _))
  apply Finset.sum_le_sum
  intro xy hxy
  by_cases hr : sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2
  · simp only [hr, ite_true, le_refl]
  · simp only [hr, ite_false, le_refl]
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
open Filter
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- The genuine original A_rho Psi source has a fully normalized Euler main
bound and the proved finite total assignment error. The analytic conversion
to Xrho and the vanishing remainder are deliberately not assumptions here. -/
theorem parity_original_literal_weighted_box_normalized434_four :
    ∀ᶠ L : ℝ in atTop,
      ∃ J : ℕ,
      ∀ (rho : ℝ), |rho| ≤ 1 →
      ∀ (Psi : ℝ → ℝ), Psi 0 = 0 → (∀ x, 0 ≤ Psi x) → (∀ x, Psi x ≤ 1) →
      ∀ (W : ℝ), 2 ≤ W → W ≤ Real.exp (parityOriginalAssignmentTheta434*L) →
      ∀ (K N : Finset ℕ) (A B C E Y : ℕ),
      K ⊆ Finset.Ico A B → N ⊆ Finset.Ico C E → A ≤ B → C ≤ E →
      let d := sourceOriginalLiteralDepth 20 L
      let z := Real.exp (parityOriginalAssignmentTheta434*L)
      let Z := ⌊z^(10 : ℝ)⌋₊
      (∑ u ∈ Finset.range (Y+1),
        (parityWeight d L rho u * Psi ((u : ℝ)/Real.exp L)) *
          ∑ xy ∈ parityOriginalShiftTwoPositivePairFibre434Four K N u,
            if sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2 then (1 : ℝ) else 0) ≤
      parityOriginalNormalizedBoxMainBound434 d L W A B C E +
      (200 : ℝ)^400 * sourceOriginalQActualHQ 20 d L *
        (2 * (((B-A : ℕ) : ℝ) + ((E-C : ℕ) : ℝ)) * (Z : ℝ) * Real.exp (L/20) +
          4 * (Z : ℝ)^2 * Real.exp (L/10)) * (1+Real.log (Z : ℝ))^3 := by
  filter_upwards [parity_original_literal_box_main_normalized434,
    parity_original_literal_weighted_box_sieve434_four] with L hmain hsource
  obtain ⟨J,hJ,hm⟩ := hmain
  refine ⟨J,?_⟩
  intro rho hrho Psi hPsi0 hPsiNonneg hPsiOne W hW hWz K N A B C E Y hK hN hAB hCE
  exact (hsource rho hrho Psi hPsi0 hPsiNonneg hPsiOne W K N J A B C E Y hK hN hAB hCE).trans
    (add_le_add (hm W hW hWz A B C E) le_rfl)
end Green64Analytic.Parity
end
