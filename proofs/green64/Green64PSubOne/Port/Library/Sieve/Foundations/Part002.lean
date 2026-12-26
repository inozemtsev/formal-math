module

public import Green64.Library.Sieve.Foundations.Part002

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part002` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
set_option maxHeartbeats 3200000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
/-- The true union of the two disjoint modular bad events contains
exactly 3p-2 residue pairs; ℓ=2 is valid algebraically, though the
source sieve intentionally ranges over odd ℓ. -/
theorem card_local_bad_prime_pairs_four (p : ℕ) [Fact p.Prime] :
    Fintype.card (LocalBadPair p) = 3*p - 2 := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  calc
    _ = Fintype.card (ZeroPair p ⊕ UnitPair p) :=
      Fintype.card_congr (badPairEquiv p)
    _ = (2*p-1)+(p-1) := by
      rw [Fintype.card_sum, card_zero_prime_pairs, card_one_prime_pairs]
    _ = 3*p-2 := by omega
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3000000
namespace Green64Analytic.SourceCRT
/-- Literal ordered product-two pairs. The assignment modulus may have
repeated prime factors; no squarefree condition is imposed. -/
def parityOriginalProductTwoPair434Four (D : ℕ) [NeZero D] :=
  {z : ZMod D × ZMod D // z.1 * z.2 = (1 : ZMod D)}
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3000000
namespace Green64Analytic.SourceCRT
noncomputable instance parityOriginalProductTwoPairFintype434Four
    (D : ℕ) [NeZero D] : Fintype (parityOriginalProductTwoPair434Four D) := by
  classical
  unfold parityOriginalProductTwoPair434Four
  infer_instance
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3000000
namespace Green64Analytic.SourceCRT
/-- This is an equivalence of finite residue sets only. It will never
be used to rescale the integer coordinates of a source box. -/
noncomputable def parityOriginalProductTwoEquivUnitPair434Four
    (D : ℕ) [NeZero D] (h2D : Nat.Coprime 2 D) :
    parityOriginalProductTwoPair434Four D ≃ UnitPair D :=
  Equiv.refl _
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3000000
namespace Green64Analytic.SourceCRT
/-- The actual h=-2 assignment congruence has phi(D) roots for every
positive odd D, including D=1 and nonsquarefree D. -/
theorem parity_original_product_two_pairs_card434_four
    (D : ℕ) [NeZero D] (h2D : Nat.Coprime 2 D) :
    Fintype.card (parityOriginalProductTwoPair434Four D) = D.totient := by
  calc
    _ = Fintype.card (UnitPair D) :=
      Fintype.card_congr (parityOriginalProductTwoEquivUnitPair434Four D h2D)
    _ = _ := card_unit_pairs_eq_totient D
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3000000
namespace Green64Analytic.SourceCRT
/-- Exact original shift-two semantics, valid in both directions and
without squarefreeness, coprimality of m,n, or cancellation of factors. -/
theorem parity_original_shift_two_product_residue_of_dvd434_four
    (D u m n : ℕ) (hShift : m * n = 4 * u + 1) (hDu : D ∣ u) :
    (m : ZMod D) * (n : ZMod D) = (1 : ZMod D) := by
  have hcast :
      ((m : ZMod D) * (n : ZMod D) = (1 : ZMod D)) ↔
        Nat.ModEq D (m * n) 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (m * n) 1 D)
  rw [hcast, hShift]
  simpa using Nat.ModEq.add_right 1
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hDu 4))

/-- For mn = 4u+1 and D coprime to 4, the product residue is one exactly
when D divides u. -/
theorem parity_original_shift_two_product_residue_iff_dvd434_four
    (D u m n : ℕ) (hD : Nat.Coprime D 4) (hShift : m * n = 4 * u + 1) :
    (m : ZMod D) * (n : ZMod D) = (1 : ZMod D) ↔ D ∣ u := by
  refine ⟨fun hz => ?_,
    parity_original_shift_two_product_residue_of_dvd434_four D u m n hShift⟩
  have hcast :
      ((m : ZMod D) * (n : ZMod D) = (1 : ZMod D)) ↔
        Nat.ModEq D (m * n) 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (m * n) 1 D)
  rw [hcast, hShift] at hz
  have hz' : Nat.ModEq D (4 * u + 1) (0 + 1) := by simpa using hz
  exact hD.dvd_of_dvd_mul_left
    (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hz'))
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
namespace Green64Analytic.SourceCRT
/-- The literal product-two assignment condition and an arbitrary
independent predicate on the second CRT component. -/
def parityOriginalShiftTwoCRTRestricted434Four
    (D d : ℕ) [NeZero D] [NeZero d]
    (hDd : D.Coprime d) (P : ZMod d × ZMod d → Prop) :=
  {xy : ZMod (D * d) × ZMod (D * d) //
    (pairCRT D d hDd xy).1.1 * (pairCRT D d hDd xy).1.2 = (1 : ZMod D) ∧
      P (pairCRT D d hDd xy).2}
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
namespace Green64Analytic.SourceCRT
noncomputable instance parityOriginalShiftTwoCRTRestrictedFintype434Four
    (D d : ℕ) [NeZero D] [NeZero d]
    (hDd : D.Coprime d) (P : ZMod d × ZMod d → Prop) :
    Fintype (parityOriginalShiftTwoCRTRestricted434Four D d hDd P) := by
  classical
  unfold parityOriginalShiftTwoCRTRestricted434Four
  infer_instance
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
namespace Green64Analytic.SourceCRT
def parityOriginalShiftTwoCRTRestrictedEquiv434Four
    (D d : ℕ) [NeZero D] [NeZero d]
    (hDd : D.Coprime d) (P : ZMod d × ZMod d → Prop) :
    parityOriginalShiftTwoCRTRestricted434Four D d hDd P ≃
      parityOriginalProductTwoPair434Four D × {z : ZMod d × ZMod d // P z} where
  toFun xy :=
    (⟨(pairCRT D d hDd xy.val).1, xy.property.1⟩,
      ⟨(pairCRT D d hDd xy.val).2, xy.property.2⟩)
  invFun xy :=
    ⟨(pairCRT D d hDd).symm (xy.1.val, xy.2.val), by
      simpa using And.intro xy.1.property xy.2.property⟩
  left_inv := by
    intro xy
    apply Subtype.ext
    exact (pairCRT D d hDd).left_inv xy.val
  right_inv := by
    intro xy
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((pairCRT D d hDd).right_inv (xy.1.val, xy.2.val))
    · apply Subtype.ext
      exact congrArg Prod.snd ((pairCRT D d hDd).right_inv (xy.1.val, xy.2.val))
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
namespace Green64Analytic.SourceCRT
theorem parity_original_shift_two_restricted_card434_four
    (D d : ℕ) [NeZero D] [NeZero d]
    (hDd : D.Coprime d) (h2D : Nat.Coprime 2 D)
    (P : ZMod d × ZMod d → Prop) :
    Fintype.card (parityOriginalShiftTwoCRTRestricted434Four D d hDd P) =
      D.totient * Fintype.card {z : ZMod d × ZMod d // P z} := by
  classical
  calc
    _ = Fintype.card
        (parityOriginalProductTwoPair434Four D × {z : ZMod d × ZMod d // P z}) :=
      Fintype.card_congr (parityOriginalShiftTwoCRTRestrictedEquiv434Four D d hDd P)
    _ = _ := by
      rw [Fintype.card_prod, parity_original_product_two_pairs_card434_four D h2D]
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
namespace Green64Analytic.SourceCRT
noncomputable def parityOriginalShiftTwoCRTClasses434Four
    (D d : ℕ) [NeZero D] [NeZero d]
    (hDd : D.Coprime d) (P : ZMod d × ZMod d → Prop) :
    Finset (ZMod (D * d) × ZMod (D * d)) := by
  classical
  exact Finset.univ.filter (fun xy =>
    (pairCRT D d hDd xy).1.1 * (pairCRT D d hDd xy).1.2 = (1 : ZMod D) ∧
      P (pairCRT D d hDd xy).2)
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
namespace Green64Analytic.SourceCRT
theorem parity_original_shift_two_crt_classes_card434_four
    (D d : ℕ) [NeZero D] [NeZero d]
    (hDd : D.Coprime d) (h2D : Nat.Coprime 2 D)
    (P : ZMod d × ZMod d → Prop) :
    (parityOriginalShiftTwoCRTClasses434Four D d hDd P).card =
      D.totient * Fintype.card {z : ZMod d × ZMod d // P z} := by
  classical
  have hsub :
      (parityOriginalShiftTwoCRTClasses434Four D d hDd P).card =
        Fintype.card (parityOriginalShiftTwoCRTRestricted434Four D d hDd P) := by
    simpa only [parityOriginalShiftTwoCRTClasses434Four, parityOriginalShiftTwoCRTRestricted434Four] using
      (Fintype.card_subtype (fun xy : ZMod (D * d) × ZMod (D * d) =>
        (pairCRT D d hDd xy).1.1 * (pairCRT D d hDd xy).1.2 = (1 : ZMod D) ∧
          P (pairCRT D d hDd xy).2)).symm
  exact hsub.trans (parity_original_shift_two_restricted_card434_four D d hDd h2D P)
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
namespace Green64Analytic.SourceCRT
/-- Natural coordinates are reduced, not changed. This is the exact
membership identity needed before applying an integer-box estimate. -/
theorem parity_original_shift_two_crt_classes_nat_mem434_four
    (D d : ℕ) [NeZero D] [NeZero d]
    (hDd : D.Coprime d) (P : ZMod d × ZMod d → Prop) (m n : ℕ) :
    ((m : ZMod (D * d)), (n : ZMod (D * d))) ∈
        parityOriginalShiftTwoCRTClasses434Four D d hDd P ↔
      (m : ZMod D) * (n : ZMod D) = (1 : ZMod D) ∧
        P ((m : ZMod d), (n : ZMod d)) := by
  classical
  have hCRT :
      (pairCRT D d hDd ((m : ZMod (D * d)), (n : ZMod (D * d)))).1 =
        ((m : ZMod D), (n : ZMod D)) ∧
      (pairCRT D d hDd ((m : ZMod (D * d)), (n : ZMod (D * d)))).2 =
        ((m : ZMod d), (n : ZMod d)) := by
    simp [pairCRT, map_natCast]
  unfold parityOriginalShiftTwoCRTClasses434Four
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hCRT.1, hCRT.2]
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
/-- The actual integer rectangle with the product-two assignment
congruence and the unchanged local predicate. Endpoints are literal. -/
noncomputable def parityOriginalShiftTwoIntegerBox434Four
    (D d : ℕ) (P : ZMod d × ZMod d → Prop) (A B C E : ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Ico A B ×ˢ Finset.Ico C E).filter (fun ij =>
    (ij.1 : ZMod D) * (ij.2 : ZMod D) = (1 : ZMod D) ∧
      P ((ij.1 : ZMod d), (ij.2 : ZMod d)))
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
theorem parity_original_shift_two_integer_box_eq_residue_sum434_four
    (D d : ℕ) [NeZero D] [NeZero d]
    (hDd : D.Coprime d) (P : ZMod d × ZMod d → Prop) (A B C E : ℕ) :
    ((parityOriginalShiftTwoIntegerBox434Four D d P A B C E).card : ℝ) =
      residueClassBoxSum (D * d)
        (parityOriginalShiftTwoCRTClasses434Four D d hDd P) A B C E := by
  classical
  have h := residueClassBoxSum_eq_integer_filter
    (D * d) A B C E (parityOriginalShiftTwoCRTClasses434Four D d hDd P)
  simp_rw [parity_original_shift_two_crt_classes_nat_mem434_four] at h
  exact h.symm
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 3500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
/-- Genuine fixed integer-box estimate. The residue equivalence is
used solely to count classes; the original integer box is unchanged. -/
theorem parity_original_shift_two_integer_box_error434_four
    (D d A B C E : ℕ) [NeZero D] [NeZero d]
    (hDd : D.Coprime d) (h2D : Nat.Coprime 2 D)
    (P : ZMod d × ZMod d → Prop) (hAB : A ≤ B) (hCE : C ≤ E) :
    |((parityOriginalShiftTwoIntegerBox434Four D d P A B C E).card : ℝ) -
      ((D.totient * Fintype.card {z : ZMod d × ZMod d // P z} : ℕ) : ℝ) *
        (((B - A : ℕ) : ℝ) * ((E - C : ℕ) : ℝ) / ((D * d : ℕ) : ℝ) ^ 2)| ≤
      ((D.totient * Fintype.card {z : ZMod d × ZMod d // P z} : ℕ) : ℝ) *
        (4 + 2 * (((B - A : ℕ) : ℝ) + ((E - C : ℕ) : ℝ)) /
          ((D * d : ℕ) : ℝ)) := by
  classical
  rw [parity_original_shift_two_integer_box_eq_residue_sum434_four D d hDd]
  have h := residueClassBoxSum_error (D * d)
    (parityOriginalShiftTwoCRTClasses434Four D d hDd P) A B C E hAB hCE
  rw [parity_original_shift_two_crt_classes_card434_four D d hDd h2D P] at h
  exact h
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4000000
namespace Green64Analytic.SourceCRT
/-- For the relation mn=4u+1, roughness excludes product zero and the
banned-prime condition (p odd, p ∣ u) excludes product ONE. -/
def parityOriginalShiftTwoLocalFlag434Four (p : ℕ) (rough banned : Bool)
    (xy : ZMod p × ZMod p) : Prop :=
  (rough = true ∧ xy.1 * xy.2 = 0) ∨
    (banned = true ∧ xy.1 * xy.2 = 1)
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4000000
namespace Green64Analytic.SourceCRT
/-- Exact local count, including prime two. At p=2 the banned flag
must vanish; otherwise the two events overlap and old nu is false. -/
theorem parity_original_shift_two_local_flag_card434_four
    (p : ℕ) (hp : p.Prime) (rough banned : Bool)
    (hTwo : p = 2 → banned = false) :
    Nat.card {xy : ZMod p × ZMod p //
      parityOriginalShiftTwoLocalFlag434Four p rough banned xy} =
      localNu p rough banned := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hcard :
      Nat.card {xy : ZMod p × ZMod p //
        parityOriginalShiftTwoLocalFlag434Four p rough banned xy} =
      Nat.card (FlaggedBadPair p rough banned) := rfl
  rw [hcard, Nat.card_eq_fintype_card]
  exact cardinal_flagged_prime_pairs p rough banned
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4000000
namespace Green64Analytic.SourceCRT
/-- Source local sieve-density constants remain valid at prime two
when its banned flag is false; no deletion of prime two is used. -/
theorem parity_original_shift_two_local_density_bounds434_four
    (p : ℕ) (hp : p.Prime) (rough banned : Bool)
    (hTwo : p = 2 → banned = false) :
    (Nat.card {xy : ZMod p × ZMod p //
      parityOriginalShiftTwoLocalFlag434Four p rough banned xy} : ℝ) / (p : ℝ) ^ 2 ≤ 7 / 9 ∧
    (Nat.card {xy : ZMod p × ZMod p //
      parityOriginalShiftTwoLocalFlag434Four p rough banned xy} : ℝ) / (p : ℝ) ^ 2 ≤ 3 / (p : ℝ) := by
  rw [parity_original_shift_two_local_flag_card434_four p hp rough banned hTwo]
  by_cases hpTwo : p = 2
  · subst p
    have hb := hTwo rfl
    subst banned
    cases rough <;> norm_num [localNu]
  · have hpThree : 3 ≤ p := by
      have := hp.two_le
      omega
    exact ⟨local_density_le_seven_ninths p hpThree rough banned,
      local_density_le_three_div p hpThree rough banned⟩
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def parityOriginalShiftTwoAllFlaggedPairs434Four
    (q : ι → ℕ) (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (rough banned : ι → Bool) :=
  {xy : ZMod (∏ i, q i) × ZMod (∏ i, q i) //
    ∀ i, parityOriginalShiftTwoLocalFlag434Four (q i) (rough i) (banned i)
      ((pairCRTAll q hc xy) i)}
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem parity_original_shift_two_all_flagged_card434_four
    (q : ι → ℕ) (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hPrime : ∀ i, (q i).Prime) (rough banned : ι → Bool)
    (hTwo : ∀ i, q i = 2 → banned i = false) :
    Nat.card (parityOriginalShiftTwoAllFlaggedPairs434Four q hc rough banned) =
      ∏ i, localNu (q i) (rough i) (banned i) := by
  classical
  letI : NeZero (∏ i, q i) := ⟨by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (hPrime i).ne_zero⟩
  letI : ∀ i, NeZero (q i) := fun i => ⟨(hPrime i).ne_zero⟩
  letI : Fintype (parityOriginalShiftTwoAllFlaggedPairs434Four q hc rough banned) := by
    unfold parityOriginalShiftTwoAllFlaggedPairs434Four
    infer_instance
  let e : parityOriginalShiftTwoAllFlaggedPairs434Four q hc rough banned ≃
      ((i : ι) → {xy : ZMod (q i) × ZMod (q i) //
        parityOriginalShiftTwoLocalFlag434Four (q i) (rough i) (banned i) xy}) :=
    { toFun := fun x i => ⟨(pairCRTAll q hc x.val) i, x.property i⟩
      invFun := fun fam => ⟨(pairCRTAll q hc).symm (fun i => (fam i).val), by
        intro i
        simpa only [(pairCRTAll q hc).apply_symm_apply] using (fam i).property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact (pairCRTAll q hc).left_inv x.val
      right_inv := by
        intro fam
        funext i
        apply Subtype.ext
        exact congrArg (fun f => f i)
          ((pairCRTAll q hc).right_inv (fun i => (fam i).val)) }
  calc
    _ = Fintype.card (parityOriginalShiftTwoAllFlaggedPairs434Four q hc rough banned) :=
      Nat.card_eq_fintype_card
    _ = Fintype.card
        ((i : ι) → {xy : ZMod (q i) × ZMod (q i) //
          parityOriginalShiftTwoLocalFlag434Four (q i) (rough i) (banned i) xy}) :=
      Fintype.card_congr e
    _ = ∏ i, Fintype.card {xy : ZMod (q i) × ZMod (q i) //
        parityOriginalShiftTwoLocalFlag434Four (q i) (rough i) (banned i) xy} := by
      rw [Fintype.card_pi]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Nat.card_eq_fintype_card]
      exact parity_original_shift_two_local_flag_card434_four
        (q i) (hPrime i) (rough i) (banned i) (hTwo i)
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Literal original product0/product2 local conditions on ZMod d.
Even squarefree d and the empty prime family d=1 are retained. -/
def parityOriginalShiftTwoSquarefreeBad434Four
    (d : ℕ) (hd : Squarefree d) (rough banned : ℕ → Bool)
    (xy : ZMod d × ZMod d) : Prop :=
  ∀ p : d.primeFactors,
    parityOriginalShiftTwoLocalFlag434Four p.val (rough p.val) (banned p.val)
      ((pairCRTAll (fun q : d.primeFactors => (q : ℕ))
        (primeFamilyPairwise d)
        (squarefreePairToPrimeProduct d hd xy)) p)
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem parity_original_shift_two_squarefree_bad_card434_four
    (d : ℕ) (hd : Squarefree d) (rough banned : ℕ → Bool)
    (hBannedTwo : banned 2 = false) :
    Nat.card {xy : ZMod d × ZMod d //
      parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned xy} =
      ∏ p ∈ d.primeFactors, localNu p (rough p) (banned p) := by
  have htransport :
      Nat.card {xy : ZMod d × ZMod d //
        parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned xy} =
      Nat.card (parityOriginalShiftTwoAllFlaggedPairs434Four
        (fun p : d.primeFactors => (p : ℕ)) (primeFamilyPairwise d)
        (fun p => rough (p : ℕ)) (fun p => banned (p : ℕ))) := by
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (squarefreePairToPrimeProduct d hd) (by intro xy; rfl)
  rw [htransport]
  have hPrime (p : d.primeFactors) : (p : ℕ).Prime :=
    Nat.prime_of_mem_primeFactors p.property
  have hTwo (p : d.primeFactors) : (p : ℕ) = 2 → banned (p : ℕ) = false := by
    intro h
    rw [h]
    exact hBannedTwo
  have h := parity_original_shift_two_all_flagged_card434_four
    (fun p : d.primeFactors => (p : ℕ)) (primeFamilyPairwise d)
    hPrime (fun p => rough (p : ℕ)) (fun p => banned (p : ℕ)) hTwo
  exact h.trans ((Finset.prod_subtype d.primeFactors (fun _ => Iff.rfl)
    (fun p : ℕ => localNu p (rough p) (banned p))).symm)
end Green64Analytic.SourceCRT
end

section
set_option maxHeartbeats 4500000
open scoped BigOperators
namespace Green64Analytic.SourceCRT
/-- Fixed integer box with every local rough/banned source condition,
including the exact ordinary prime-two factor. -/
theorem parity_original_shift_two_masked_integer_box_error434_four
    (D d A B C E : ℕ) (hD : 0 < D) (hd : Squarefree d)
    (hDd : D.Coprime d) (h2D : Nat.Coprime 2 D)
    (rough banned : ℕ → Bool) (hBannedTwo : banned 2 = false)
    (hAB : A ≤ B) (hCE : C ≤ E) :
    |((parityOriginalShiftTwoIntegerBox434Four D d
        (parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned) A B C E).card : ℝ) -
      ((D.totient * ∏ p ∈ d.primeFactors, localNu p (rough p) (banned p) : ℕ) : ℝ) *
        (((B - A : ℕ) : ℝ) * ((E - C : ℕ) : ℝ) / ((D * d : ℕ) : ℝ) ^ 2)| ≤
      ((D.totient * ∏ p ∈ d.primeFactors, localNu p (rough p) (banned p) : ℕ) : ℝ) *
        (4 + 2 * (((B - A : ℕ) : ℝ) + ((E - C : ℕ) : ℝ)) /
          ((D * d : ℕ) : ℝ)) := by
  classical
  letI : NeZero D := ⟨Nat.ne_of_gt hD⟩
  letI : NeZero d := ⟨hd.ne_zero⟩
  have h := parity_original_shift_two_integer_box_error434_four
    D d A B C E hDd h2D
    (parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned) hAB hCE
  have hc :
      Fintype.card {xy : ZMod d × ZMod d //
        parityOriginalShiftTwoSquarefreeBad434Four d hd rough banned xy} =
      ∏ p ∈ d.primeFactors, localNu p (rough p) (banned p) :=
    Nat.card_eq_fintype_card.symm.trans
      (parity_original_shift_two_squarefree_bad_card434_four d hd rough banned hBannedTwo)
  rw [hc] at h
  exact h
end Green64Analytic.SourceCRT
end
