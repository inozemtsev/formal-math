module

public import Green64.Library.Sieve.Foundations.Part056
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part055

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part056` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
/-- The genuine weighted ordered double-W-rough balanced pair mass.
It uses exactly the original positive fibre m*n=4u+1, both closed B_kappa
factor restrictions, the original parity coefficient and the original Psi.
The diagonal is retained. No box-count or sieve estimate is in this definition. -/
def balancedRoughPairMassFour
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (kappa : ℝ) (Y : ℕ) : ℝ :=
  ∑ u∈Finset.range (Y+1),
    (parityWeight d L rho u*Psi ((u:ℝ)/Real.exp L))*
    ∑ z∈parityOriginalShiftTwoPositivePairFibre434Four
      ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
      ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa)) u,
      if sourceD20Rough (Real.exp (Real.sqrt L)) z.1 ∧
        sourceD20Rough (Real.exp (Real.sqrt L)) z.2 then (1:ℝ) else 0
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
/-- The existing Cpr=3 bound applies on the actual original closed B_kappa
carrier. The constant is independent of kappa, gamma, Y and S; the eventual
threshold only depends on the already fixed S. -/
theorem parity_original_balanced_fullcell_prime_cap434_four
    (S : ℝ) (hS : 0<S) :
    ∀ᶠ L : ℝ in atTop,∀ (kappa gamma : ℝ) (Y n : ℕ),
      kappa<1/50 →
      n∈((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa)) →
      0≤(parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1) n).re ∧
      (parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1) n).re≤
        3/(L*sourceNaturalEuler ⌊Real.exp (Real.sqrt L)⌋₊) := by
  filter_upwards [b631_actual_prime_fine_density_uniform_constant434 S hS,
    eventually_gt_atTop (0:ℝ)] with L hDensity hL kappa gamma Y n hKappa hn
  have hIn := (Finset.mem_filter.mp hn).1
  have hBal := (Finset.mem_filter.mp hn).2
  have hLow : Real.exp ((2/5:ℝ)*L)≤(n:ℝ) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith : (2/5:ℝ)≤1/2-2*kappa) hL.le)).trans hBal.1
  have hExact :
      parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1) n=
        ((b627PrimeFullProxy434 (L^(-S)) (Real.exp (Real.sqrt L)) n:ℝ):ℂ) := by
    simp [parityOriginalFullCellCoefficient434,parityOriginalActualFullCellProxyBeta434,hIn]
  simpa only [hExact,Complex.ofReal_re] using hDensity n hLow
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
/-- Exact real source expression for the two original full-cell prime
proxies. This is proved by the source coefficient congruence, without an
assumed equality to a model pair sum. -/
theorem parity_original_balanced_proxy_source_re434_four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (S gamma kappa : ℝ) (Y : ℕ) :
    (balancedFactorSumFour true true d L rho Psi S gamma kappa Y).re =
      ∑ u∈Finset.range (Y+1),
        (parityWeight d L rho u*Psi ((u:ℝ)/Real.exp L))*
        ∑ z∈parityOriginalShiftTwoPositivePairFibre434Four
          ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
          ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa)) u,
          (parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1) z.1).re*
          (parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1) z.2).re := by
  unfold balancedFactorSumFour
  have h := parity_original_parity_source_coeff_congr434_four d L rho Psi
    ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
    ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
    (parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1))
    (parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1))
    (fun m => ((parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1) m).re:ℂ))
    (fun n => ((parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1) n).re:ℂ))
    Y
    (by intro m hm
        exact (parity_original_fullcell_coefficient_real434 true true L S gamma 1 (4*Y+1) m).symm)
    (by intro n hn
        exact (parity_original_fullcell_coefficient_real434 true true L S gamma 1 (4*Y+1) n).symm)
  rw [h,parity_original_parity_source_real_coeff_re434_four]
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
/-- Closed source domination needed next in (8.4). Both parity branches
are valid under |rho|<=1. The remaining analytic obligation is an upper
bound on THIS actual double-rough mass with O(kappa*L+1), not a model CRT
box or the already known quadratic dyad count. -/
theorem parity_original_balanced_proxy_le_double_rough_mass434_four
    (Psi : ℝ → ℝ) (hNonneg : ∀ t,0≤Psi t) (S : ℝ) (hS : 0<S) :
    ∀ᶠ L : ℝ in atTop,∀ (d Y : ℕ) (rho gamma kappa : ℝ),
      |rho|≤1 → kappa<1/50 →
      (balancedFactorSumFour true true d L rho Psi S gamma kappa Y).re≤
        (9/(L^2*(sourceNaturalEuler ⌊Real.exp (Real.sqrt L)⌋₊)^2))*
          balancedRoughPairMassFour d L rho Psi kappa Y := by
  filter_upwards [parity_original_balanced_fullcell_prime_cap434_four S hS,
    eventually_gt_atTop (0:ℝ)] with L hCap hL d Y rho gamma kappa hRho hKappa
  let C := 3/(L*sourceNaturalEuler ⌊Real.exp (Real.sqrt L)⌋₊)
  let K := 9/(L^2*(sourceNaturalEuler ⌊Real.exp (Real.sqrt L)⌋₊)^2)
  have hV := parity_original_subpower_natural_euler_pos434 L
  have hC : 0≤C := div_nonneg (by norm_num) (mul_pos hL hV).le
  have hK : 0≤K := by dsimp [K]; positivity
  have hSquare : C*C=K := by
    dsimp [C,K]
    field_simp [ne_of_gt hL,ne_of_gt hV] <;> ring
  rw [parity_original_balanced_proxy_source_re434_four]
  unfold balancedRoughPairMassFour
  change _≤K*_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  have hw := mul_nonneg (parity_original_parity_A_nonneg434 d L rho hRho u)
    (hNonneg ((u:ℝ)/Real.exp L))
  rw [mul_left_comm K]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have hPair := (Finset.mem_filter.mp hz).1
  have hm := (Finset.mem_product.mp hPair).1
  have hn := (Finset.mem_product.mp hPair).2
  have hmCap := hCap kappa gamma Y z.1 hKappa hm
  have hnCap := hCap kappa gamma Y z.2 hKappa hn
  by_cases hBoth :
      sourceD20Rough (Real.exp (Real.sqrt L)) z.1 ∧
        sourceD20Rough (Real.exp (Real.sqrt L)) z.2
  · rw [if_pos hBoth,mul_one]
    exact (mul_le_mul hmCap.2 hnCap.2 hnCap.1 hC).trans_eq hSquare
  · rw [if_neg hBoth,mul_zero]
    by_cases hmZero :
        (parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1) z.1).re=0
    · simp only [hmZero,zero_mul,le_refl]
    · have hnZero :
          (parityOriginalFullCellCoefficient434 true true L S gamma 1 (4*Y+1) z.2).re=0 := by
        by_contra hnZero
        exact hBoth
          ⟨parity_original_fullcell_prime_proxy_support434 L S gamma 1 (4*Y+1) z.1 hmZero,
            parity_original_fullcell_prime_proxy_support434 L S gamma 1 (4*Y+1) z.2 hnZero⟩
      simp only [hnZero,mul_zero,le_refl]
end Green64Analytic.Parity
end
end

section
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve
/-- Original integer coordinates are retained. This is the actual shifted
sifted pair set after removing only the u cutoff, with u=(mn-1)/4. -/
noncomputable def parityOriginalAssignmentSiftedPairs434Four
    (K J : Finset ℕ) (R : ℕ × ℕ → Prop) (D : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (K.product J).filter (fun z =>
    0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2 % 4 = 1 ∧
    D ∣ (z.1*z.2-1)/4 ∧ R z ∧ ∀ p ∈ B, ¬ p ∣ (z.1*z.2-1)/4)
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve
theorem parity_original_fibre_assignment_indicator434_four
    (K J : Finset ℕ) (R : ℕ × ℕ → Prop) (D u : ℕ) (B : Finset ℕ) :
    (if D ∣ u then ∏ p ∈ B, if p ∣ u then (0 : ℝ) else 1 else 0) *
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        if R z then (1 : ℝ) else 0) =
    ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
      if D ∣ u ∧ R z ∧ (∀ p ∈ B, ¬ p ∣ u) then (1 : ℝ) else 0 := by
  classical
  rw [parity_no_banned_indicator434, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hD : D ∣ u <;>
    by_cases hR : R z <;>
    by_cases hB : ∀ p ∈ B, ¬ p ∣ u <;> simp [hD, hR, hB]
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve
/-- Source triples inject into integer pairs because mn=4u+1 determines u.
No inverse-two transformation of the box or assumed source equality is used. -/
theorem parity_original_fibre_assignment_count_le_pairs434_four
    (K J : Finset ℕ) (R : ℕ × ℕ → Prop) (D Y : ℕ) (B : Finset ℕ) :
    (∑ u ∈ Finset.range (Y+1),
      ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        if D ∣ u ∧ R z ∧ (∀ p ∈ B, ¬ p ∣ u) then (1 : ℝ) else 0) ≤
    (parityOriginalAssignmentSiftedPairs434Four K J R D B).card := by
  classical
  let C := fun u => (parityOriginalShiftTwoPositivePairFibre434Four K J u).filter
    (fun z => D ∣ u ∧ R z ∧ (∀ p ∈ B, ¬ p ∣ u))
  have hc (u : ℕ) :
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        if D ∣ u ∧ R z ∧ (∀ p ∈ B, ¬ p ∣ u) then (1 : ℝ) else 0) =
        ((C u).card : ℝ) := by
    simp [C, Finset.sum_ite]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Y+1))) C := by
    intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro z hzu hzv
    have hfu := (Finset.mem_filter.mp (Finset.mem_filter.mp hzu).1).2.2.2
    have hfv := (Finset.mem_filter.mp (Finset.mem_filter.mp hzv).1).2.2.2
    exact huv (by omega)
  have hcard : ((Finset.range (Y+1)).biUnion C).card =
      ∑ u ∈ Finset.range (Y+1), (C u).card :=
    Finset.card_biUnion hdisj
  have hsub : (Finset.range (Y+1)).biUnion C ⊆ parityOriginalAssignmentSiftedPairs434Four K J R D B := by
    intro z hz
    obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hf, hD, hR, hB⟩ := Finset.mem_filter.mp hzu
    obtain ⟨hKJ, hm, hn, hshift⟩ := Finset.mem_filter.mp hf
    have hsub : (z.1*z.2-1)/4 = u := by omega
    exact Finset.mem_filter.mpr ⟨hKJ, hm, hn, by omega, by simpa [hsub] using hD,
      hR, by simpa [hsub] using hB⟩
  calc
    _ = ∑ u ∈ Finset.range (Y+1), ((C u).card : ℝ) :=
      Finset.sum_congr rfl (fun u hu => hc u)
    _ = (((Finset.range (Y+1)).biUnion C).card : ℝ) := by exact_mod_cast hcard.symm
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 500000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve
noncomputable def parityOriginalAssignmentPairBound434Four
    {T G : Type} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
    (r : ℕ) (Q : T → Finset ℕ) (P : G → Finset ℕ) (z : ℝ)
    (K J : Finset ℕ) (R : ℕ × ℕ → Prop) : ℝ :=
  ∑ a : (j : T) → Fin r → {p // p ∈ Q j},
    ∑ marks : (g : G) → {p // p ∈ P g},
      parityAssignmentNormalization434 T r P *
        ∑ S ∈ (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks)).powerset,
          (1/2 : ℝ)^(parityAssignmentMaskUniverse434 P
            (parityAssignmentModulus434 r Q P a marks)).card *
          (parityOriginalAssignmentSiftedPairs434Four K J R
            (parityAssignmentModulus434 r Q P a marks)
            (parityAssignmentDetBans434 z (Finset.univ.biUnion P)
              (parityAssignmentModulus434 r Q P a marks) ∪
              (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S))).card
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 500000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve
/-- Exact finite distribution of the proved source majorant through its
original positive shifted fibre. -/
theorem parity_assignment_majorant_fibre_expansion434_four
    {T G : Type} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
    (r : ℕ) (Q : T → Finset ℕ) (P : G → Finset ℕ) (z : ℝ)
    (K J : Finset ℕ) (R : ℕ × ℕ → Prop) (u : ℕ) :
    parityAssignmentMajorant434 r Q P z u *
      (∑ v ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
        if R v then (1 : ℝ) else 0) =
    ∑ a : (j : T) → Fin r → {p // p ∈ Q j},
      ∑ marks : (g : G) → {p // p ∈ P g},
        parityAssignmentNormalization434 T r P *
          ∑ S ∈ (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks)).powerset,
            (1/2 : ℝ)^(parityAssignmentMaskUniverse434 P
              (parityAssignmentModulus434 r Q P a marks)).card *
            ∑ v ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
              if parityAssignmentModulus434 r Q P a marks ∣ u ∧ R v ∧
                (∀ p ∈ parityAssignmentDetBans434 z (Finset.univ.biUnion P)
                  (parityAssignmentModulus434 r Q P a marks) ∪
                    (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S),
                  ¬ p ∣ u) then (1 : ℝ) else 0 := by
  classical
  unfold parityAssignmentMajorant434
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro marks hm
  by_cases hd : parityAssignmentModulus434 r Q P a marks ∣ u
  · rw [if_pos hd]
    unfold parityAssignmentMaskAverage434
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    rw [mul_assoc]
    congr 1
    have hi := parity_original_fibre_assignment_indicator434_four K J R
      (parityAssignmentModulus434 r Q P a marks) u
      (parityAssignmentDetBans434 z (Finset.univ.biUnion P)
        (parityAssignmentModulus434 r Q P a marks) ∪
        (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S))
    by_cases hB : ∀ p ∈ parityAssignmentDetBans434 z (Finset.univ.biUnion P)
        (parityAssignmentModulus434 r Q P a marks) ∪
        (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S), ¬ p ∣ u
    · simpa [hd, hB] using hi
    · simpa [hd, hB] using hi
  · simp only [if_neg hd, zero_mul, hd, false_and, if_false,
      Finset.sum_const_zero, mul_zero]
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 500000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve
/-- Sum the genuine source fibres, then drop their cutoff by the proved
mn=4u+1 injection. This is an upper bound, not a stipulated carrier identity. -/
theorem parity_assignment_majorant_fibre_sum_le_pairs434_four
    {T G : Type} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
    (r : ℕ) (Q : T → Finset ℕ) (P : G → Finset ℕ) (z : ℝ)
    (K J : Finset ℕ) (R : ℕ × ℕ → Prop) (Y : ℕ) :
    (∑ u ∈ Finset.range (Y+1),
      parityAssignmentMajorant434 r Q P z u *
        ∑ v ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
          if R v then (1 : ℝ) else 0) ≤
    parityOriginalAssignmentPairBound434Four r Q P z K J R := by
  classical
  simp_rw [parity_assignment_majorant_fibre_expansion434_four]
  rw [Finset.sum_comm]
  unfold parityOriginalAssignmentPairBound434Four
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro marks hm
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (parity_assignment_normalization_nonneg434 T r P)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S hS
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := parity_original_fibre_assignment_count_le_pairs434_four K J R
    (parityAssignmentModulus434 r Q P a marks) Y
    (parityAssignmentDetBans434 z (Finset.univ.biUnion P)
      (parityAssignmentModulus434 r Q P a marks) ∪
      (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S))
  refine le_trans ?_ hc
  apply Finset.sum_le_sum
  intro u hu
  apply Finset.sum_le_sum
  intro v hv
  by_cases hb : parityAssignmentModulus434 r Q P a marks ∣ u ∧ R v ∧
      ∀ p ∈ parityAssignmentDetBans434 z (Finset.univ.biUnion P)
        (parityAssignmentModulus434 r Q P a marks) ∪
        (parityAssignmentMaskUniverse434 P (parityAssignmentModulus434 r Q P a marks) \ S), ¬ p ∣ u
  · simp only [hb, ite_true, le_refl]
  · simp only [hb, ite_false, le_refl]
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 500000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve
/-- The original AρΨ source, including its u=0 term, is bounded by actual
assignment/mask sifted integer pairs. Both parity signs and multiplicities remain. -/
theorem parity_original_weighted_fibre_le_assignment_pairs434_four
    (d : ℕ) (L : ℝ) (hL : 0 < L) (rho : ℝ) (hRho : |rho| ≤ 1)
    (Psi : ℝ → ℝ) (hPsi0 : Psi 0 = 0)
    (hPsiNonneg : ∀ x, 0 ≤ Psi x) (hPsiOne : ∀ x, Psi x ≤ 1)
    (K J : Finset ℕ) (R : ℕ × ℕ → Prop) (Y : ℕ) :
    (∑ u ∈ Finset.range (Y+1),
      (parityWeight d L rho u * Psi ((u : ℝ)/Real.exp L)) *
        ∑ v ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
          if R v then (1 : ℝ) else 0) ≤
    parityOriginalAssignmentPairBound434Four 20
      (fun j : parityOriginalAssignmentTail434 d => sourceOriginalQActualBands 20 d L j.val)
      (sourceOriginalPAllActualBands 20 L)
      (Real.exp (parityOriginalAssignmentTheta434 * L)) K J R := by
  classical
  let Q := fun j : parityOriginalAssignmentTail434 d => sourceOriginalQActualBands 20 d L j.val
  let P := sourceOriginalPAllActualBands 20 L
  let z := Real.exp (parityOriginalAssignmentTheta434 * L)
  have hcount (u : ℕ) : 0 ≤ ∑ v ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
      if R v then (1 : ℝ) else 0 :=
    Finset.sum_nonneg (fun v hv => by split_ifs <;> norm_num)
  calc
    _ ≤ ∑ u ∈ Finset.range (Y+1),
        parityAssignmentMajorant434 20 Q P z u *
          ∑ v ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
            if R v then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases hu0 : u = 0
      · subst u
        simp only [Nat.cast_zero, zero_div, hPsi0, mul_zero, zero_mul]
        exact mul_nonneg (parity_assignment_majorant_nonneg434 20 Q P z 0) (hcount 0)
      · apply mul_le_mul_of_nonneg_right _ (hcount u)
        calc
          parityWeight d L rho u * Psi ((u : ℝ)/Real.exp L) ≤
            parityWeight d L rho u := by
              simpa only [mul_one] using mul_le_mul_of_nonneg_left
                (hPsiOne ((u : ℝ)/Real.exp L)) (parity_original_parity_A_nonneg434 d L rho hRho u)
          _ ≤ parityAssignmentMajorant434 20 Q P z u :=
            parity_original_parity_assignment_mask_majorant434 d L hL rho hRho u hu0
    _ ≤ _ := parity_assignment_majorant_fibre_sum_le_pairs434_four 20 Q P z K J R Y
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.SourceCRT
noncomputable def parityOriginalShiftTwoBoxObjects434Four
    (D A B C E : ℕ) : Finset (ℕ × ℕ) :=
  parityOriginalShiftTwoIntegerBox434Four D 1 (fun _ => True) A B C E
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.SourceCRT
noncomputable def parityOriginalShiftTwoBoxBad434Four
    (P : Finset ℕ) (rough banned : ℕ → Bool) (xy : ℕ × ℕ) : Finset ℕ :=
  P.filter (fun p => parityOriginalShiftTwoLocalFlag434Four p (rough p) (banned p)
    ((xy.1 : ZMod p), (xy.2 : ZMod p)))
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.SourceCRT
/-- Projection for every integer pair, including pairs below the shifted
positive source. It makes no transformation of the rectangle. -/
theorem parity_original_squarefree_bad_nat_flags434_four
    (d m n : ℕ) (hd : Squarefree d) (rough banned : ℕ → Bool) :
    parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned
      ((m : ZMod d), (n : ZMod d)) ↔
      ∀ p ∈ d.primeFactors, parityOriginalShiftTwoLocalFlag434Four p (rough p) (banned p)
        ((m : ZMod p), (n : ZMod p)) := by
  constructor
  · intro h p hp
    have ht := h ⟨p,hp⟩
    simpa only [parity_original_squarefree_pair_projection_nat434] using ht
  · intro h p
    rw [parity_original_squarefree_pair_projection_nat434]
    exact h p.val p.property
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.SourceCRT
/-- Every finite moment is the genuine product-two masked-box count. The
moment identity is proved from original coordinates, not supplied as a premise. -/
theorem parity_original_shift_two_box_moment434_four
    (D A B C E : ℕ) (hD : 0 < D)
    (P s : Finset ℕ) (hs : s ⊆ P) (hp : ∀ p ∈ s, p.Prime)
    (rough banned : ℕ → Bool) :
    (∑ xy ∈ parityOriginalShiftTwoBoxObjects434Four D A B C E,
      (1 : ℝ) * ∏ p ∈ s,
        if p ∈ parityOriginalShiftTwoBoxBad434Four P rough banned xy then 1 else 0) =
    parityOriginalShiftTwoBoxMass434 D A B C E *
      (∏ p ∈ s, parityOriginalShiftTwoBoxDensity434 rough banned p) +
      parityOriginalShiftTwoMaskedRemainder434Four D (∏ p ∈ s, p) A B C E rough banned := by
  classical
  let d := ∏ p ∈ s, p
  have hd : Squarefree d := parity_prime_finset_product_squarefree434 s hp
  have hpf : d.primeFactors = s := Nat.primeFactors_prod hp
  let pred : ℕ × ℕ → Prop := fun xy =>
    parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned
      ((xy.1 : ZMod d), (xy.2 : ZMod d))
  have hind (xy : ℕ × ℕ) :
      (∏ p ∈ s, if p ∈ parityOriginalShiftTwoBoxBad434Four P rough banned xy then (1 : ℝ) else 0) =
      if pred xy then 1 else 0 := by
    rw [parity_boolean_product_indicator434]
    have hi : (∀ p ∈ s, p ∈ parityOriginalShiftTwoBoxBad434Four P rough banned xy) ↔ pred xy := by
      dsimp only [pred]
      rw [parity_original_squarefree_bad_nat_flags434_four, hpf]
      constructor
      · intro h p hps
        exact (Finset.mem_filter.mp (h p hps)).2
      · intro h p hps
        exact Finset.mem_filter.mpr ⟨hs hps, h p hps⟩
    exact if_congr hi rfl rfl
  have hf :
      (parityOriginalShiftTwoBoxObjects434Four D A B C E).filter pred =
      parityOriginalShiftTwoIntegerBox434Four D d
        (parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned) A B C E := by
    ext xy
    simp only [parityOriginalShiftTwoBoxObjects434Four, parityOriginalShiftTwoIntegerBox434Four,
      Finset.mem_filter, and_true, pred, and_assoc]
  have hcount :
      (∑ xy ∈ parityOriginalShiftTwoBoxObjects434Four D A B C E,
        (1 : ℝ) * ∏ p ∈ s,
          if p ∈ parityOriginalShiftTwoBoxBad434Four P rough banned xy then 1 else 0) =
      ((parityOriginalShiftTwoIntegerBox434Four D d
        (parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned) A B C E).card : ℝ) := by
    simp_rw [one_mul, hind]
    rw [← hf]
    simp [Finset.sum_filter]
  have hmain :
      parityOriginalShiftTwoBoxMass434 D A B C E *
        (∏ p ∈ s, parityOriginalShiftTwoBoxDensity434 rough banned p) =
      ((D.totient * ∏ p ∈ d.primeFactors, localNu p (rough p) (banned p) : ℕ) : ℝ) *
        (((B-A : ℕ) : ℝ) * ((E-C : ℕ) : ℝ) / ((D*d : ℕ) : ℝ)^2) := by
    rw [hpf]
    simp only [parityOriginalShiftTwoBoxMass434, parityOriginalShiftTwoBoxDensity434,
      Finset.prod_div_distrib, ← Finset.prod_pow, d, Nat.cast_mul, Nat.cast_prod, mul_pow]
    ring
  rw [hcount]
  change _ = _ + parityOriginalShiftTwoMaskedRemainder434Four D d A B C E rough banned
  rw [parityOriginalShiftTwoMaskedRemainder434Four, dif_pos hd, hmain]
  ring
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.SourceCRT
open SourceBlockSieve
noncomputable def parityOriginalShiftTwoBoxSifted434Four
    (D A B C E : ℕ) (P : Finset ℕ) (rough banned : ℕ → Bool) : Finset (ℕ × ℕ) :=
  (parityOriginalShiftTwoBoxObjects434Four D A B C E).filter (fun xy =>
    ∀ p ∈ P, ¬ parityOriginalShiftTwoLocalFlag434Four p (rough p) (banned p)
      ((xy.1 : ZMod p), (xy.2 : ZMod p)))
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.SourceCRT
open SourceBlockSieve
noncomputable def parityOriginalShiftTwoSieveError434Four
    (h D A B C E : ℕ) (z : ℝ) (P : Finset ℕ) (rough banned : ℕ → Bool) : ℝ :=
  ∑ d ∈ (∏ p ∈ P, p).divisors.filter
    (fun d : ℕ => Squarefree d ∧ (d : ℝ) ≤ z^(4*(h : ℝ)+2)),
    |parityOriginalShiftTwoMaskedRemainder434Four D d A B C E rough banned|
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.SourceCRT
open SourceBlockSieve
theorem parity_original_shift_two_box_survival434_four
    (J D A B C E : ℕ) (blocks : Fin J → Finset ℕ) (rough banned : ℕ → Bool) :
    let P := Finset.univ.biUnion blocks
    (∑ xy ∈ parityOriginalShiftTwoBoxObjects434Four D A B C E,
      (1 : ℝ) * (if ∀ j, blocks j ∩ parityOriginalShiftTwoBoxBad434Four P rough banned xy = ∅
        then 1 else 0)) =
    ((parityOriginalShiftTwoBoxSifted434Four D A B C E P rough banned).card : ℝ) := by
  classical
  dsimp only
  let P := Finset.univ.biUnion blocks
  have hi (xy : ℕ × ℕ) :
      (∀ j, blocks j ∩ parityOriginalShiftTwoBoxBad434Four P rough banned xy = ∅) ↔
      (∀ p ∈ P, ¬ parityOriginalShiftTwoLocalFlag434Four p (rough p) (banned p)
        ((xy.1 : ZMod p), (xy.2 : ZMod p))) := by
    constructor
    · intro h p hp hb
      obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
      have hm : p ∈ blocks j ∩ parityOriginalShiftTwoBoxBad434Four P rough banned xy :=
        Finset.mem_inter.mpr ⟨hpj, Finset.mem_filter.mpr ⟨hp,hb⟩⟩
      rw [h j] at hm
      exact Finset.notMem_empty p hm
    · intro h j
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpj,hpb⟩ := Finset.mem_inter.mp hp
      exact h p (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hpj⟩)
        (Finset.mem_filter.mp hpb).2
  have hind (xy : ℕ × ℕ) :
      (1 : ℝ) * (if ∀ j, blocks j ∩ parityOriginalShiftTwoBoxBad434Four P rough banned xy = ∅
        then 1 else 0) =
      if ∀ p ∈ P, ¬ parityOriginalShiftTwoLocalFlag434Four p (rough p) (banned p)
        ((xy.1 : ZMod p), (xy.2 : ZMod p)) then 1 else 0 := by
    rw [one_mul]
    exact if_congr (hi xy) rfl rfl
  calc
    _ = ∑ xy ∈ parityOriginalShiftTwoBoxObjects434Four D A B C E,
        if ∀ p ∈ P, ¬ parityOriginalShiftTwoLocalFlag434Four p (rough p) (banned p)
          ((xy.1 : ZMod p), (xy.2 : ZMod p)) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun xy hxy => hind xy)
    _ = _ := by simp [parityOriginalShiftTwoBoxSifted434Four, Finset.sum_filter, P]
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.SourceCRT
open SourceBlockSieve
/-- Actual product-two Brun--Hooley upper bound on unchanged rectangles.
All finite moments are discharged by the preceding CRT identity. No
abstract distribution premise, inverse-two coordinates, or squarefree D. -/
theorem parity_original_shift_two_box_sieve434_four
    (h J D A B C E : ℕ) (z : ℝ) (hz : 1 < z) (hh : 2 ≤ h) (heven : Even h)
    (hD : 0 < D) (rough banned : ℕ → Bool) :
    let blocks := fun j : Fin J => sourceNaturalOddPrimeBlock D z j.val
    let P := Finset.univ.biUnion blocks
    ((parityOriginalShiftTwoBoxSifted434Four D A B C E P rough banned).card : ℝ) ≤
      parityOriginalShiftTwoBoxMass434 D A B C E *
        (∏ p ∈ P, (1-parityOriginalShiftTwoBoxDensity434 rough banned p)) *
        Real.exp (parityOriginalShiftTwoSieveRho434 h) +
      parityOriginalShiftTwoSieveError434Four h D A B C E z P rough banned := by
  classical
  dsimp only
  let blocks := fun j : Fin J => sourceNaturalOddPrimeBlock D z j.val
  let P := Finset.univ.biUnion blocks
  let g := parityOriginalShiftTwoBoxDensity434 rough banned
  have hg (j : Fin J) (p : ℕ) (hp : p ∈ blocks j) :
      0 ≤ g p ∧ g p ≤ 1-(2/9 : ℝ) ∧ g p ≤ 3/(p : ℝ) := by
    have hpPrime := (source_natural_block_prime D z j.val p hp).1
    have hodd := source_natural_block_odd D z j.val p hp
    have htwo : p = 2 → banned p = false := by intro he; omega
    have hb := parity_original_shift_two_local_density_bounds434_four p hpPrime (rough p) (banned p) htwo
    rw [parity_original_shift_two_local_flag_card434_four p hpPrime (rough p) (banned p) htwo] at hb
    refine ⟨by dsimp [g,parityOriginalShiftTwoBoxDensity434]; positivity, ?_, hb.2⟩
    change (localNu p (rough p) (banned p) : ℝ)/(p : ℝ)^2 ≤ _
    linarith [hb.1]
  have hsum (j : Fin J) : (∑ p ∈ blocks j, g p) ≤ 12 := by
    calc
      _ ≤ ∑ p ∈ blocks j, 3/(p : ℝ) := Finset.sum_le_sum (fun p hp => (hg j p hp).2.2)
      _ = 3 * ∑ p ∈ blocks j, (p : ℝ)⁻¹ := by simp only [div_eq_mul_inv, Finset.mul_sum]
      _ ≤ 3 * 4 := mul_le_mul_of_nonneg_left
        (source_dyadic_prime_mass_le_four z j.val (blocks j) hz
          (fun p hp => source_natural_block_prime D z j.val p hp)) (by norm_num)
      _ = 12 := by norm_num
  have hpP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    exact (source_natural_block_prime D z j.val p hpj).1
  have hmain := SieveContinuation.weighted_block_sieve h J blocks z 12 (2/9)
    (parityOriginalShiftTwoBoxObjects434Four D A B C E) (fun _ => 1)
    (parityOriginalShiftTwoBoxBad434Four P rough banned) g
    (fun d => parityOriginalShiftTwoMaskedRemainder434Four D d A B C E rough banned)
    (parityOriginalShiftTwoBoxMass434 D A B C E)
    hz hh heven (by norm_num) (by norm_num)
    (by unfold parityOriginalShiftTwoBoxMass434; positivity)
    (by intro xy hxy; norm_num)
    (fun j p hp => source_natural_block_prime D z j.val p hp)
    (fun j p hp => ⟨(hg j p hp).1,(hg j p hp).2.1⟩) hsum
    (fun s hs => parity_original_shift_two_box_moment434_four D A B C E hD P s hs
      (fun p hp => hpP p (hs hp)) rough banned)
  dsimp only at hmain
  rw [parity_original_shift_two_box_survival434_four] at hmain
  exact hmain.2
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.SourceCRT
open SourceBlockSieve
/-- Native original6.7 applied to the exact divisor support emitted by the
product-two Brun--Hooley sieve. Repeated primes in assignment D remain. -/
theorem parity_original_shift_two_box_sieve_error_bound434_four
    (h J D A B C E : ℕ) (z : ℝ) (hz : 1 < z)
    (hD : 0 < D) (h2D : Nat.Coprime 2 D)
    (rough banned : ℕ → Bool) (hTwo : banned 2 = false)
    (hAB : A ≤ B) (hCE : C ≤ E) :
    let P := Finset.univ.biUnion (fun j : Fin J => sourceNaturalOddPrimeBlock D z j.val)
    let Z := ⌊z^(4*(h : ℝ)+2)⌋₊
    parityOriginalShiftTwoSieveError434Four h D A B C E z P rough banned ≤
      (2 * (((B-A : ℕ) : ℝ) + ((E-C : ℕ) : ℝ)) * (Z : ℝ) +
        4 * (D : ℝ) * (Z : ℝ)^2) * (1+Real.log (Z : ℝ))^3 := by
  classical
  dsimp only
  let P := Finset.univ.biUnion (fun j : Fin J => sourceNaturalOddPrimeBlock D z j.val)
  let Z := ⌊z^(4*(h : ℝ)+2)⌋₊
  let T := (∏ p ∈ P, p).divisors.filter
    (fun d : ℕ => Squarefree d ∧ (d : ℝ) ≤ z^(4*(h : ℝ)+2))
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    exact (source_natural_block_prime D z j.val p hpj).1
  have hcop : D.Coprime (∏ p ∈ P, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    exact source_natural_block_coprime D z j.val p hpj
  have hpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hT : T ⊆ Finset.Ioc 0 Z := by
    intro d hd
    obtain ⟨hdv,hds,hlevel⟩ := Finset.mem_filter.mp hd
    have hdvd := (Nat.mem_divisors.mp hdv).1
    have hdpos : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hd0
      obtain ⟨k,hk⟩ := hdvd
      rw [hd0, zero_mul] at hk
      exact (Nat.ne_of_gt hpos) hk
    exact Finset.mem_Ioc.mpr ⟨hdpos, Nat.le_floor hlevel⟩
  have hsq : ∀ d ∈ T, Squarefree d := fun d hd => (Finset.mem_filter.mp hd).2.1
  have hcp : ∀ d ∈ T, D.Coprime d := by
    intro d hd
    exact Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hcop
  exact parity_original_shift_two_masked_remainder_sum434_four D Z A B C E hD h2D
    rough banned hTwo hAB hCE T hT hsq hcp
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- Actual source rough pairs are a subset of the genuine product-two
sifted rectangle. All shifts, closed rough thresholds and original integer
coordinates are checked; removing positivity and source region cuts only enlarges. -/
theorem parity_original_assignment_pairs_subset_box434_four
    (K N : Finset ℕ) (A B C E D : ℕ) (W : ℝ) (Bans P : Finset ℕ)
    (hK : K ⊆ Finset.Ico A B) (hN : N ⊆ Finset.Ico C E)
    (hP : ∀ p ∈ P, p.Prime) (hP3 : ∀ p ∈ P, 3 ≤ p) :
    parityOriginalAssignmentSiftedPairs434Four K N
      (fun xy => sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2) D Bans ⊆
    parityOriginalShiftTwoBoxSifted434Four D A B C E P
      (fun p => decide ((p : ℝ) ≤ W)) (fun p => decide (p ∈ Bans)) := by
  classical
  intro xy hxy
  simp only [parityOriginalAssignmentSiftedPairs434Four, Finset.mem_filter] at hxy
  obtain ⟨hKN, hm, hn, hfour, hD, hrough, hbans⟩ := hxy
  have hshift : xy.1*xy.2 = 4*((xy.1*xy.2-1)/4)+1 := by omega
  have hres : (xy.1 : ZMod D)*(xy.2 : ZMod D) = 1 :=
    parity_original_shift_two_product_residue_of_dvd434_four D
      ((xy.1*xy.2-1)/4) xy.1 xy.2 hshift hD
  simp only [parityOriginalShiftTwoBoxSifted434Four, parityOriginalShiftTwoBoxObjects434Four,
    parityOriginalShiftTwoIntegerBox434Four, Finset.mem_filter, and_true]
  constructor
  · exact ⟨Finset.mem_product.mpr
      ⟨hK (Finset.mem_product.mp hKN).1, hN (Finset.mem_product.mp hKN).2⟩, hres⟩
  · intro p hp hbad
    rcases hbad with ⟨hflag,hzero⟩ | ⟨hflag,htwores⟩
    · have hpW : (p : ℝ) ≤ W := of_decide_eq_true hflag
      have hd : p ∣ xy.1*xy.2 := (ZMod.natCast_eq_zero_iff (xy.1*xy.2) p).mp
        (by simpa only [Nat.cast_mul] using hzero)
      rcases (hP p hp).dvd_mul.mp hd with hdm | hdn
      · exact parity_original_D20_no_closed_small_prime434 W xy.1 p hrough.1 (hP p hp) hpW hdm
      · exact parity_original_D20_no_closed_small_prime434 W xy.2 p hrough.2 (hP p hp) hpW hdn
    · have hpB : p ∈ Bans := of_decide_eq_true hflag
      have hp4 : Nat.Coprime p 4 := by
        have h2 : Nat.Coprime p 2 :=
          (Nat.coprime_primes (hP p hp) Nat.prime_two).mpr (by have := hP3 p hp; omega)
        rw [show (4:ℕ) = 2^2 by norm_num]
        exact Nat.Coprime.pow_right 2 h2
      exact hbans p hpB ((parity_original_shift_two_product_residue_iff_dvd434_four p
        ((xy.1*xy.2-1)/4) xy.1 xy.2 hp4 hshift).mp htwores)
end Green64Analytic.Parity
end
