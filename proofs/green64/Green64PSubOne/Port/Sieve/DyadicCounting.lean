module

public import Green64.Sieve.DyadicCounting
public import Green64PSubOne.Port.Sieve.DyadicGeometry

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Sieve.DyadicCounting` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
set_option maxHeartbeats 2200000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- Finite compatible pairs in a ratio-sixteen product window centred at an
arbitrary scale x (the 4u+1 window is centred at 9e^L/4). -/
theorem compatible_dyad_labels_card_four
    (L kappa x : ℝ) (hL : 0 ≤ L) (hkappa : 0 ≤ kappa)
    (S : Finset (ℕ × ℕ))
    (hWindow : ∀ s ∈ S,
      x / 4 < (2 : ℝ) ^ s.1 * (2 : ℝ) ^ s.2 ∧
      (2 : ℝ) ^ s.1 * (2 : ℝ) ^ s.2 ≤ 4 * x)
    (hFirst : ∀ s ∈ S,
      Real.exp (((1 / 2 : ℝ) - 2 * kappa) * L) < (2 : ℝ) ^ (s.1 + 1) ∧
      (2 : ℝ) ^ s.1 ≤ Real.exp (((1 / 2 : ℝ) + 2 * kappa) * L)) :
    (S.card : ℝ) ≤ balancedDyadCountConstant * (kappa * L + 1) := by
  have hfib : ∀ k ∈ S.image Prod.fst, (S.filter (fun s => s.1 = k)).card ≤ 5 := by
    intro k hk
    let F := S.filter (fun s => s.1 = k)
    let T := F.image Prod.snd
    have hw : ∀ j ∈ T, x / 4 < (2 : ℝ) ^ k * (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ k * (2 : ℝ) ^ j ≤ 4 * x := by
      intro j hj
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
      have hh := Finset.mem_filter.mp hs
      simpa only [hh.2] using hWindow s hh.1
    have hc := compatible_second_labels_card T
      ((2 : ℝ) ^ k) x (pow_pos (by norm_num) _) hw
    have heq : T.card = F.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      apply Prod.ext
      · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      · exact hab
    rw [heq] at hc
    exact hc
  have hn := Finset.card_le_mul_card_image (f := Prod.fst) S 5 hfib
  have hc : (S.card : ℝ) ≤ 5 * ((S.image Prod.fst).card : ℝ) := by exact_mod_cast hn
  have hf : ∀ k ∈ S.image Prod.fst,
      Real.exp (((1 / 2 : ℝ) - 2 * kappa) * L) < (2 : ℝ) ^ (k + 1) ∧
      (2 : ℝ) ^ k ≤ Real.exp (((1 / 2 : ℝ) + 2 * kappa) * L) := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
    exact hFirst s hs
  have hfirst := first_dyad_labels_card L kappa hL hkappa _ hf
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl : 0 ≤ kappa * L := mul_nonneg hkappa hL
  calc
    _ ≤ 5 * ((S.image Prod.fst).card : ℝ) := hc
    _ ≤ 5 * (4 * kappa * L / Real.log 2 + 2) := mul_le_mul_of_nonneg_left hfirst (by norm_num)
    _ ≤ balancedDyadCountConstant * (kappa * L + 1) := by
      unfold balancedDyadCountConstant
      have hinv : 0 ≤ 4 / Real.log 2 := div_nonneg (by norm_num) hlog.le
      have he : 4 * kappa * L / Real.log 2 = (4 / Real.log 2) * (kappa * L) := by ring
      rw [he]
      nlinarith

/-- Psi-active balanced source labels have linear cardinality.
All source factors and the product window are discharged. -/
theorem active_balanced_dyads_card_four
    (L kappa : ℝ) (hL : 0 ≤ L) (hkappa : 0 ≤ kappa)
    (Psi : ℝ → ℝ) (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (K N : Finset ℕ) (Y : ℕ)
    (hK : ∀ m ∈ K, balancedFactor L kappa m)
    (hN : ∀ n ∈ N, balancedFactor L kappa n) :
    ((psiActiveDyadLabelsFour L Psi K N Y).card : ℝ) ≤
      balancedDyadCountConstant * (kappa * L + 1) := by
  apply compatible_dyad_labels_card_four L kappa ((9 / 4) * Real.exp L) hL hkappa
  · intro s hs
    have h := active_dyad_product_window_four L hL Psi hSupport K N Y s hs
    have hx := Real.exp_pos L
    constructor <;> linarith [h.1, h.2]
  · intro s hs
    exact (active_dyad_balanced_ranges_four L kappa Psi K N Y hK hN s hs).1
end Green64Analytic.Parity
end
