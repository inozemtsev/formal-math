module

public import Green64.Sieve.DyadicPartition
public import Green64PSubOne.Port.Sieve.DyadicCounting

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Sieve.DyadicPartition` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
set_option maxHeartbeats 1800000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- Exact positive shifted fibres, including every endpoint and diagonal.
No replacement of the source weight or roughness tests is involved. -/
theorem binary_fibre_eq_label_filter_four
    (K N : Finset ℕ) (u : ℕ) (s : ℕ × ℕ) :
    parityOriginalShiftTwoPositivePairFibre434Four
        (parityOriginalTypeIIBinaryDyadCut434 K s.1)
        (parityOriginalTypeIIBinaryDyadCut434 N s.2) u =
      (parityOriginalShiftTwoPositivePairFibre434Four K N u).filter
        (fun xy => (Nat.log 2 xy.1, Nat.log 2 xy.2) = s) := by
  ext xy
  constructor
  · intro h
    have hp := Finset.mem_filter.mp h
    have hKN := Finset.mem_product.mp hp.1
    have hm := Finset.mem_filter.mp hKN.1
    have hn := Finset.mem_filter.mp hKN.2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.1, hn.1⟩, hp.2⟩, ?_⟩
    apply Prod.ext
    · exact (positive_log_bin_iff xy.1 s.1 hp.2.1).mpr hm.2
    · exact (positive_log_bin_iff xy.2 s.2 hp.2.2.1).mpr hn.2
  · intro h
    have hl := Finset.mem_filter.mp h
    have hp := Finset.mem_filter.mp hl.1
    have hKN := Finset.mem_product.mp hp.1
    have hmEq := congrArg (fun z : ℕ × ℕ => z.1) hl.2
    have hnEq := congrArg (fun z : ℕ × ℕ => z.2) hl.2
    have hm : 2 ^ s.1 ≤ xy.1 ∧ xy.1 < 2 ^ (s.1 + 1) :=
      (positive_log_bin_iff xy.1 s.1 hp.2.1).mp
        hmEq
    have hn : 2 ^ s.2 ≤ xy.2 ∧ xy.2 < 2 ^ (s.2 + 1) :=
      (positive_log_bin_iff xy.2 s.2 hp.2.2.1).mp
        hnEq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hKN.1, hm⟩, Finset.mem_filter.mpr ⟨hKN.2, hn⟩⟩, hp.2⟩
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1800000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
theorem nonzero_fibre_label_active_four
    (L : ℝ) (Psi : ℝ → ℝ) (K N : Finset ℕ) (Y u : ℕ)
    (hu : u ∈ Finset.range (Y + 1)) (hPsi : Psi ((u : ℝ) / Real.exp L) ≠ 0)
    (xy : ℕ × ℕ) (hxy : xy ∈ parityOriginalShiftTwoPositivePairFibre434Four K N u) :
    (Nat.log 2 xy.1, Nat.log 2 xy.2) ∈
      psiActiveDyadLabelsFour L Psi K N Y := by
  apply Finset.mem_image.mpr
  refine ⟨xy, ?_, rfl⟩
  have hp := Finset.mem_filter.mp hxy
  simp only [psiActiveBoxPairsFour, Finset.mem_filter]
  exact ⟨hp.1, ⟨u, hu, hp.2.1, hp.2.2.1, hp.2.2.2, hPsi⟩⟩
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1800000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- Per-u exact weighted partition. The Psi=0 branch is discharged
before using active-label membership, so inactive pairs are not dropped. -/
theorem weighted_fibre_active_partition_four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (W : ℝ)
    (K N : Finset ℕ) (Y u : ℕ) (hu : u ∈ Finset.range (Y + 1)) :
    (parityWeight d L rho u * Psi ((u : ℝ) / Real.exp L)) *
        (∑ xy ∈ parityOriginalShiftTwoPositivePairFibre434Four K N u,
          if sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2 then (1 : ℝ) else 0) =
      ∑ s ∈ psiActiveDyadLabelsFour L Psi K N Y,
        (parityWeight d L rho u * Psi ((u : ℝ) / Real.exp L)) *
          ∑ xy ∈ parityOriginalShiftTwoPositivePairFibre434Four
              (parityOriginalTypeIIBinaryDyadCut434 K s.1)
              (parityOriginalTypeIIBinaryDyadCut434 N s.2) u,
            if sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2 then (1 : ℝ) else 0 := by
  by_cases hPsi : Psi ((u : ℝ) / Real.exp L) = 0
  · simp only [hPsi, mul_zero, zero_mul, Finset.sum_const_zero]
  have hmap : ∀ xy ∈ parityOriginalShiftTwoPositivePairFibre434Four K N u,
      (Nat.log 2 xy.1, Nat.log 2 xy.2) ∈
        psiActiveDyadLabelsFour L Psi K N Y :=
    fun xy hxy => nonzero_fibre_label_active_four L Psi K N Y u hu hPsi xy hxy
  have hpart :
      (∑ xy ∈ parityOriginalShiftTwoPositivePairFibre434Four K N u,
        if sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2 then (1 : ℝ) else 0) =
      ∑ s ∈ psiActiveDyadLabelsFour L Psi K N Y,
        ∑ xy ∈ parityOriginalShiftTwoPositivePairFibre434Four
            (parityOriginalTypeIIBinaryDyadCut434 K s.1)
            (parityOriginalTypeIIBinaryDyadCut434 N s.2) u,
          if sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap
      (fun xy => if sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2 then (1 : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [binary_fibre_eq_label_filter_four]
  rw [hpart, Finset.mul_sum]
end Green64Analytic.Parity
end

section
set_option maxHeartbeats 1800000
set_option autoImplicit false
open Filter
open scoped BigOperators Classical Topology
namespace Green64Analytic.Parity
open SourceBlockSieve SourceCRT
/-- Exact weighted source identity, not an asserted model
identification. The same A_rho, Psi, both rough tests, positive fibre,
outer cutoff and each binary interval occur on both sides. -/
theorem source_rough_box_active_partition_four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (W : ℝ)
    (K N : Finset ℕ) (Y : ℕ) :
    sourceRoughBoxFour d L rho Psi W K N Y =
      ∑ s ∈ psiActiveDyadLabelsFour L Psi K N Y,
        sourceRoughBoxFour d L rho Psi W
          (parityOriginalTypeIIBinaryDyadCut434 K s.1)
          (parityOriginalTypeIIBinaryDyadCut434 N s.2) Y := by
  unfold sourceRoughBoxFour
  calc
    _ = ∑ u ∈ Finset.range (Y + 1),
        ∑ s ∈ psiActiveDyadLabelsFour L Psi K N Y,
          (parityWeight d L rho u * Psi ((u : ℝ) / Real.exp L)) *
            ∑ xy ∈ parityOriginalShiftTwoPositivePairFibre434Four
                (parityOriginalTypeIIBinaryDyadCut434 K s.1)
                (parityOriginalTypeIIBinaryDyadCut434 N s.2) u,
              if sourceD20Rough W xy.1 ∧ sourceD20Rough W xy.2 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      exact weighted_fibre_active_partition_four d L rho Psi W K N Y u hu
    _ = _ := Finset.sum_comm
end Green64Analytic.Parity
end
