module

public import Green64.Sieve.DyadicGeometry
public import Green64PSubOne.Port.Sieve.WeightedBoxes

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Sieve.DyadicGeometry` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
set_option maxHeartbeats 1800000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- positive pairs for which the compact Psi is active.
No positivity of A_rho or source witness is inferred from this geometry. -/
noncomputable def psiActiveBoxPairsFour
    (L : ℝ) (Psi : ℝ → ℝ) (K N : Finset ℕ) (Y : ℕ) : Finset (ℕ × ℕ) :=
  (K.product N).filter (fun xy =>
    ∃ u ∈ Finset.range (Y + 1),
      0 < xy.1 ∧ 0 < xy.2 ∧ xy.1 * xy.2 = 4 * u + 1 ∧
        Psi ((u : ℝ) / Real.exp L) ≠ 0)
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1800000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
noncomputable def psiActiveDyadLabelsFour
    (L : ℝ) (Psi : ℝ → ℝ) (K N : Finset ℕ) (Y : ℕ) : Finset (ℕ × ℕ) :=
  (psiActiveBoxPairsFour L Psi K N Y).image
    (fun xy => (Nat.log 2 xy.1, Nat.log 2 xy.2))
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1800000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- Psi/product localization is imposed before dyadic counting. -/
theorem active_dyad_product_window_four
    (L : ℝ) (hL : 0 ≤ L) (Psi : ℝ → ℝ)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (K N : Finset ℕ) (Y : ℕ) (s : ℕ × ℕ)
    (hs : s ∈ psiActiveDyadLabelsFour L Psi K N Y) :
    Real.exp L < (2 : ℝ) ^ s.1 * (2 : ℝ) ^ s.2 ∧
      (2 : ℝ) ^ s.1 * (2 : ℝ) ^ s.2 ≤ 9 * Real.exp L := by
  unfold psiActiveDyadLabelsFour at hs
  obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp hs
  have hactive : xy ∈ K.product N ∧ (∃ u ∈ Finset.range (Y + 1),
      0 < xy.1 ∧ 0 < xy.2 ∧ xy.1 * xy.2 = 4 * u + 1 ∧ Psi ((u : ℝ) / Real.exp L) ≠ 0) := by
    simpa only [psiActiveBoxPairsFour, Finset.mem_filter] using hxy
  obtain ⟨u, hu, hm, hn, hprod, hPsi⟩ := hactive.2
  have hloc := hSupport (show (u : ℝ) / Real.exp L ∈ Function.support Psi from hPsi)
  have hx := Real.exp_pos L
  have hx1 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp_iff.mpr hL
  have hul : Real.exp L ≤ (u : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ hx).mp hloc.1
  have huu : (u : ℝ) ≤ 2 * Real.exp L := (div_le_iff₀ hx).mp hloc.2
  have hp : (xy.1 : ℝ) * (xy.2 : ℝ) = 4 * (u : ℝ) + 1 := by exact_mod_cast hprod
  have hpl : 4 * Real.exp L < (xy.1 : ℝ) * (xy.2 : ℝ) := by linarith
  have hpu : (xy.1 : ℝ) * (xy.2 : ℝ) ≤ 9 * Real.exp L := by linarith
  have hmB := positive_binary_log_bounds xy.1 hm
  have hnB := positive_binary_log_bounds xy.2 hn
  have hml : (2 : ℝ) ^ (Nat.log 2 xy.1) ≤ (xy.1 : ℝ) := by exact_mod_cast hmB.1
  have hnl : (2 : ℝ) ^ (Nat.log 2 xy.2) ≤ (xy.2 : ℝ) := by exact_mod_cast hnB.1
  have hmu : (xy.1 : ℝ) < (2 : ℝ) ^ (Nat.log 2 xy.1 + 1) := by exact_mod_cast hmB.2
  have hnu : (xy.2 : ℝ) < (2 : ℝ) ^ (Nat.log 2 xy.2 + 1) := by exact_mod_cast hnB.2
  have htop : (xy.1 : ℝ) * (xy.2 : ℝ) <
      4 * ((2 : ℝ) ^ (Nat.log 2 xy.1) * (2 : ℝ) ^ (Nat.log 2 xy.2)) := by
    calc
      _ < (2 : ℝ) ^ (Nat.log 2 xy.1 + 1) * (xy.2 : ℝ) :=
        mul_lt_mul_of_pos_right hmu (by exact_mod_cast hn)
      _ < (2 : ℝ) ^ (Nat.log 2 xy.1 + 1) * (2 : ℝ) ^ (Nat.log 2 xy.2 + 1) :=
        mul_lt_mul_of_pos_left hnu (pow_pos (by norm_num) _)
      _ = _ := by rw [pow_succ, pow_succ]; ring
  constructor
  · dsimp only
    linarith
  · exact (mul_le_mul hml hnl (by positivity) (Nat.cast_nonneg _)).trans hpu
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1800000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- Both closed balanced restrictions constrain the attained
binary labels; the lower scale endpoint is strictly one dyad below. -/
theorem active_dyad_balanced_ranges_four
    (L kappa : ℝ) (Psi : ℝ → ℝ) (K N : Finset ℕ) (Y : ℕ)
    (hK : ∀ m ∈ K, balancedFactor L kappa m)
    (hN : ∀ n ∈ N, balancedFactor L kappa n)
    (s : ℕ × ℕ)
    (hs : s ∈ psiActiveDyadLabelsFour L Psi K N Y) :
    (Real.exp (((1 / 2 : ℝ) - 2 * kappa) * L) < (2 : ℝ) ^ (s.1 + 1) ∧
      (2 : ℝ) ^ s.1 ≤ Real.exp (((1 / 2 : ℝ) + 2 * kappa) * L)) ∧
    (Real.exp (((1 / 2 : ℝ) - 2 * kappa) * L) < (2 : ℝ) ^ (s.2 + 1) ∧
      (2 : ℝ) ^ s.2 ≤ Real.exp (((1 / 2 : ℝ) + 2 * kappa) * L)) := by
  unfold psiActiveDyadLabelsFour at hs
  obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp hs
  have hactive : xy ∈ K.product N ∧ (∃ u ∈ Finset.range (Y + 1),
      0 < xy.1 ∧ 0 < xy.2 ∧ xy.1 * xy.2 = 4 * u + 1 ∧ Psi ((u : ℝ) / Real.exp L) ≠ 0) := by
    simpa only [psiActiveBoxPairsFour, Finset.mem_filter] using hxy
  obtain ⟨u, hu, hm, hn, hprod, hPsi⟩ := hactive.2
  have hKN := Finset.mem_product.mp hactive.1
  have hmb := hK xy.1 hKN.1
  have hnb := hN xy.2 hKN.2
  have hmB := positive_binary_log_bounds xy.1 hm
  have hnB := positive_binary_log_bounds xy.2 hn
  have hml : (2 : ℝ) ^ (Nat.log 2 xy.1) ≤ (xy.1 : ℝ) := by exact_mod_cast hmB.1
  have hnl : (2 : ℝ) ^ (Nat.log 2 xy.2) ≤ (xy.2 : ℝ) := by exact_mod_cast hnB.1
  have hmu : (xy.1 : ℝ) < (2 : ℝ) ^ (Nat.log 2 xy.1 + 1) := by exact_mod_cast hmB.2
  have hnu : (xy.2 : ℝ) < (2 : ℝ) ^ (Nat.log 2 xy.2 + 1) := by exact_mod_cast hnB.2
  exact ⟨⟨hmb.1.trans_lt hmu, hml.trans hmb.2⟩,
    ⟨hnb.1.trans_lt hnu, hnl.trans hnb.2⟩⟩
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1800000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- Every actually attained balanced dyad satisfies the fixed box
constants Carea=9,Cside=2, uniformly before kappa is chosen. -/
theorem active_balanced_box_geometry_four
    (L kappa : ℝ) (hL : 0 ≤ L) (hkappa : kappa ≤ 1 / 50)
    (Psi : ℝ → ℝ) (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (K N : Finset ℕ) (Y : ℕ)
    (hK : ∀ m ∈ K, balancedFactor L kappa m)
    (hN : ∀ n ∈ N, balancedFactor L kappa n)
    (s : ℕ × ℕ) (hs : s ∈ psiActiveDyadLabelsFour L Psi K N Y) :
    (((2 ^ (s.1 + 1) - 2 ^ s.1 : ℕ) : ℝ) *
      ((2 ^ (s.2 + 1) - 2 ^ s.2 : ℕ) : ℝ)) ≤ 9 * Real.exp L ∧
    (((2 ^ (s.1 + 1) - 2 ^ s.1 : ℕ) : ℝ) +
      ((2 ^ (s.2 + 1) - 2 ^ s.2 : ℕ) : ℝ)) ≤ 2 * Real.exp ((27 / 50 : ℝ) * L) := by
  rw [binary_box_length, binary_box_length]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hprod := active_dyad_product_window_four L hL Psi hSupport K N Y s hs
  have hr := active_dyad_balanced_ranges_four L kappa Psi K N Y hK hN s hs
  have he : Real.exp (((1 / 2 : ℝ) + 2 * kappa) * L) ≤ Real.exp ((27 / 50 : ℝ) * L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL)
  constructor
  · exact hprod.2
  · simpa only [two_mul] using add_le_add (hr.1.2.trans he) (hr.2.2.trans he)
end Green64Analytic.Parity
end
