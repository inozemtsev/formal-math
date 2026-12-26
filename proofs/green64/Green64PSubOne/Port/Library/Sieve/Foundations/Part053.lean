module

public import Green64.Library.Sieve.Foundations.Part053
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part052

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part053` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 6000000
/-- The original section 8.3 bin source, specified before any dyadic regrouping:
positive ordered factors, the literal real bin, A_rho Psi, and the actual
rough/prime full-cell tests. No least-prime equality is built into this source. -/
def parityOriginalSieveUnbalancedBinSource434Four
    (proxyM proxyN : Bool) (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ)
    (S gamma gamma' : ℝ) (Y : ℕ) : ℂ :=
  parityOriginalParityBilinearSource434Four d L rho Psi
    (Finset.Icc 1 (4*Y+1))
    ((Finset.Icc 1 (4*Y+1)).filter (parityOriginalExponentBin434 L gamma gamma'))
    (parityOriginalFullCellCoefficient434 proxyM false L S gamma 1 (4*Y+1))
    (parityOriginalFullCellCoefficient434 proxyN true L S gamma 1 (4*Y+1)) Y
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
set_option maxHeartbeats 6000000
/-- The original positive ORDERED balanced factor source; the diagonal is retained. -/
def balancedFactorSumFour
    (proxyM proxyN : Bool) (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ)
    (S gamma kappa : ℝ) (Y : ℕ) : ℂ :=
  parityOriginalParityBilinearSource434Four d L rho Psi
    ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
    ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
    (parityOriginalFullCellCoefficient434 proxyM true L S gamma 1 (4*Y+1))
    (parityOriginalFullCellCoefficient434 proxyN true L S gamma 1 (4*Y+1)) Y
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
set_option maxHeartbeats 6000000
/-- Literal weighted least-prime composite mass for one original bin. -/
def parityOriginalUnbalancedLeastPrimeMass434Four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (gamma gamma' : ℝ) (Y : ℕ) : ℝ :=
  ∑ u ∈ (Finset.range (Y+1)).filter
    (fun u => ¬(4*u+1).Prime ∧ parityOriginalExponentBin434 L gamma gamma' (4*u+1).minFac),
      parityWeight d L rho u * Psi ((u:ℝ)/Real.exp L)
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
set_option maxHeartbeats 6000000
/-- Literal residual composite mass after the unbalanced least-prime region. -/
def balancedCompositeMassFour
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (kappa : ℝ) (Y : ℕ) : ℝ :=
  ∑ u ∈ (Finset.range (Y+1)).filter
    (fun u => ¬(4*u+1).Prime ∧
      Real.exp (((1/2:ℝ)-kappa)*L)<((4*u+1).minFac:ℝ)),
      parityWeight d L rho u * Psi ((u:ℝ)/Real.exp L)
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
set_option maxHeartbeats 6000000
/-- Taking the real part is exact for genuine real source coefficients. -/
theorem parity_original_parity_source_real_coeff_re434_four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (K J : Finset ℕ)
    (alpha beta : ℕ → ℝ) (Y : ℕ) :
    (parityOriginalParityBilinearSource434Four d L rho Psi K J
      (fun m => (alpha m:ℂ)) (fun n => (beta n:ℂ)) Y).re =
      ∑ u ∈ Finset.range (Y+1),
        (parityWeight d L rho u * Psi ((u:ℝ)/Real.exp L)) *
          ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u, alpha z.1*beta z.2 := by
  have h : parityOriginalParityBilinearSource434Four d L rho Psi K J
      (fun m => (alpha m:ℂ)) (fun n => (beta n:ℂ)) Y =
      ((∑ u ∈ Finset.range (Y+1),
        (parityWeight d L rho u * Psi ((u:ℝ)/Real.exp L)) *
          ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u, alpha z.1*beta z.2 : ℝ):ℂ) := by
    unfold parityOriginalParityBilinearSource434Four
    push_cast
    rfl
  rw [h]
  rfl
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
set_option maxHeartbeats 6000000
/-- Source-exact real form of the original unbalanced sharp test sum. -/
theorem parity_original_unbalanced_sharp_source_re434_four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (S gamma gamma' : ℝ) (Y : ℕ) :
    (parityOriginalSieveUnbalancedBinSource434Four false false d L rho Psi S gamma gamma' Y).re =
      ∑ u ∈ Finset.range (Y+1),
        (parityWeight d L rho u * Psi ((u:ℝ)/Real.exp L)) *
          ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four
            (Finset.Icc 1 (4*Y+1))
            ((Finset.Icc 1 (4*Y+1)).filter (parityOriginalExponentBin434 L gamma gamma')) u,
              sourceD19RoughTest ((Real.exp L)^gamma) z.1 *
                (if z.2.Prime then (1:ℝ) else 0) := by
  unfold parityOriginalSieveUnbalancedBinSource434Four
  have h := parity_original_parity_source_coeff_congr434_four d L rho Psi
    (Finset.Icc 1 (4*Y+1))
    ((Finset.Icc 1 (4*Y+1)).filter (parityOriginalExponentBin434 L gamma gamma'))
    (parityOriginalFullCellCoefficient434 false false L S gamma 1 (4*Y+1))
    (parityOriginalFullCellCoefficient434 false true L S gamma 1 (4*Y+1))
    (fun m => (sourceD19RoughTest ((Real.exp L)^gamma) m:ℂ))
    (fun n => Complex.ofReal (if n.Prime then (1:ℝ) else 0)) Y
    (by intro m hm; simp [parityOriginalFullCellCoefficient434,
      parityOriginalActualFullCellSharpTest434,hm])
    (by intro n hn; have hn' := (Finset.mem_filter.mp hn).1
        by_cases hp : n.Prime <;> simp [parityOriginalFullCellCoefficient434,parityOriginalActualFullCellSharpTest434,hn',hp])
  rw [h,parity_original_parity_source_real_coeff_re434_four]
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
set_option maxHeartbeats 6000000
/-- Source-exact real form of the original balanced ordered prime-pair sum. -/
theorem parity_original_balanced_sharp_source_re434_four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (S gamma kappa : ℝ) (Y : ℕ) :
    (balancedFactorSumFour false false d L rho Psi S gamma kappa Y).re =
      ∑ u ∈ Finset.range (Y+1),
        (parityWeight d L rho u * Psi ((u:ℝ)/Real.exp L)) *
          ∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four
            ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
            ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa)) u,
              (if z.1.Prime then (1:ℝ) else 0) *
                (if z.2.Prime then (1:ℝ) else 0) := by
  unfold balancedFactorSumFour
  have h := parity_original_parity_source_coeff_congr434_four d L rho Psi
    ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
    ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
    (parityOriginalFullCellCoefficient434 false true L S gamma 1 (4*Y+1))
    (parityOriginalFullCellCoefficient434 false true L S gamma 1 (4*Y+1))
    (fun m => Complex.ofReal (if m.Prime then (1:ℝ) else 0))
    (fun n => Complex.ofReal (if n.Prime then (1:ℝ) else 0)) Y
    (by intro m hm; have hm' := (Finset.mem_filter.mp hm).1
        by_cases hp : m.Prime <;> simp [parityOriginalFullCellCoefficient434,parityOriginalActualFullCellSharpTest434,hm',hp])
    (by intro n hn; have hn' := (Finset.mem_filter.mp hn).1
        by_cases hp : n.Prime <;> simp [parityOriginalFullCellCoefficient434,parityOriginalActualFullCellSharpTest434,hn',hp])
  rw [h,parity_original_parity_source_real_coeff_re434_four]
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
set_option maxHeartbeats 6000000
/-- The actual section 8.3 composite mass is DOMINATED by the literal rough/prime
source. The proof constructs the least-prime pair; other divisors remain positive
overcounting. Repeated prime factors require no exception. -/
theorem parity_original_unbalanced_composite_mass_le_source434_four
    (d : ℕ) (L rho : ℝ) (hRho : |rho|≤1)
    (Psi : ℝ → ℝ) (hPsiPos : ∀t,0≤Psi t) (hPsi0 : Psi 0=0)
    (S gamma gamma' : ℝ) (Y : ℕ) :
    parityOriginalUnbalancedLeastPrimeMass434Four d L rho Psi gamma gamma' Y ≤
      (parityOriginalSieveUnbalancedBinSource434Four false false
        d L rho Psi S gamma gamma' Y).re := by
  classical
  rw [parity_original_unbalanced_sharp_source_re434_four]
  unfold parityOriginalUnbalancedLeastPrimeMass434Four
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro u hu
  have huY : u≤Y := by have h := Finset.mem_range.mp hu; omega
  have hWeight : 0≤parityWeight d L rho u*Psi ((u:ℝ)/Real.exp L) :=
    mul_nonneg (parity_original_parity_A_nonneg434 d L rho hRho u) (hPsiPos _)
  let T := parityOriginalShiftTwoPositivePairFibre434Four
    (Finset.Icc 1 (4*Y+1))
    ((Finset.Icc 1 (4*Y+1)).filter (parityOriginalExponentBin434 L gamma gamma')) u
  let f : ℕ×ℕ → ℝ := fun z =>
    sourceD19RoughTest ((Real.exp L)^gamma) z.1 *
      (if z.2.Prime then 1 else 0)
  have hPos : ∀z∈T,0≤f z := by
    intro z hz
    dsimp [f]
    unfold sourceD19RoughTest
    split_ifs <;> norm_num
  by_cases hSelected : ¬(4*u+1).Prime ∧
      parityOriginalExponentBin434 L gamma gamma' (4*u+1).minFac
  · rw [if_pos hSelected]
    by_cases hu0 : u=0
    · subst hu0
      simp [hPsi0]
    obtain ⟨hp,hm,hprod,hmin,hmUpper,hpUpper⟩ :=
      parity_original_composite_least_prime_factorization434 (4*u+1) (by omega) hSelected.1
    have hz : ((4*u+1)/(4*u+1).minFac,(4*u+1).minFac)∈T := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_,hp.pos,hprod⟩
      · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,by omega⟩,hSelected.2⟩
      · omega
    have hOne : f ((4*u+1)/(4*u+1).minFac,(4*u+1).minFac)=1 := by
      dsimp [f]
      rw [parity_original_unbalanced_minfac_rough_test_one434
        (4*u+1) (by omega) hSelected.1 L gamma hSelected.2.1]
      simp [hp]
    have hSum : 1≤∑z∈T,f z := by
      rw [←hOne]
      exact Finset.single_le_sum hPos hz
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hSum hWeight
  · rw [if_neg hSelected]
    exact mul_nonneg hWeight (Finset.sum_nonneg hPos)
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
set_option maxHeartbeats 6000000
/-- The actual section 8.4 residual composite mass is dominated by the positive
ordered prime-pair source on B_kappa, including its diagonal. -/
theorem parity_eventually_original_balanced_composite_mass_le_source434_four
    (kappa : ℝ) (hkappa : 0<kappa) (hkappaSmall : kappa<(1/50:ℝ))
    (Psi : ℝ → ℝ) (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t,0≤Psi t) :
    ∀ᶠ L : ℝ in atTop, ∀ (d Y : ℕ) (rho S gamma : ℝ), |rho|≤1 →
      balancedCompositeMassFour d L rho Psi kappa Y ≤
        (balancedFactorSumFour false false d L rho Psi S gamma kappa Y).re := by
  classical
  filter_upwards [parity_eventually_original_balanced_composite_prime_pair434_four
    kappa hkappa hkappaSmall Psi hPsi] with L hPairs
  intro d Y rho S gamma hRho
  rw [parity_original_balanced_sharp_source_re434_four]
  unfold balancedCompositeMassFour
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro u hu
  have huY : u≤Y := by have h := Finset.mem_range.mp hu; omega
  have hWeight : 0≤parityWeight d L rho u*Psi ((u:ℝ)/Real.exp L) :=
    mul_nonneg (parity_original_parity_A_nonneg434 d L rho hRho u) (hPsiPos _)
  let T := parityOriginalShiftTwoPositivePairFibre434Four
    ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa))
    ((Finset.Icc 1 (4*Y+1)).filter (balancedFactor L kappa)) u
  let f : ℕ×ℕ → ℝ := fun z =>
    (if z.1.Prime then 1 else 0)*(if z.2.Prime then 1 else 0)
  have hPos : ∀z∈T,0≤f z := by
    intro z hz
    dsimp [f]
    split_ifs <;> norm_num
  by_cases hSelected : ¬(4*u+1).Prime ∧
      Real.exp (((1/2:ℝ)-kappa)*L)<((4*u+1).minFac:ℝ)
  · rw [if_pos hSelected]
    by_cases hZero : Psi ((u:ℝ)/Real.exp L)=0
    · simp [hZero]
    · obtain ⟨m,n,hm,hn,hprod,hBalM,hBalN⟩ := hPairs u hZero hSelected.1 hSelected.2
      have hmN : m≤4*u+1 := by
        have hh := Nat.mul_le_mul_left m hn.pos
        simpa [hprod] using hh
      have hnN : n≤4*u+1 := by
        have hh := Nat.mul_le_mul_right n hm.pos
        simpa [hprod] using hh
      have hz : (m,n)∈T := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hm.pos,hn.pos,hprod⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.pos,by omega⟩,hBalM⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn.pos,by omega⟩,hBalN⟩
      have hOne : f (m,n)=1 := by simp [f,hm,hn]
      have hSum : 1≤∑z∈T,f z := by
        rw [←hOne]
        exact Finset.single_le_sum hPos hz
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hSum hWeight
  · rw [if_neg hSelected]
    exact mul_nonneg hWeight (Finset.sum_nonneg hPos)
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
set_option maxHeartbeats 5000000
/-- Restricting the large factor to its lower source range is exact for ANY
coefficients, including both nonsmooth proxies. It follows from mn=4u+1 and
the same nonzero compact Psi, not from the support of a sharp test. -/
theorem parity_original_unbalanced_bin_source_trim_large_factor434_four
    (d : ℕ) (L rho b1 kappa gamma gamma' : ℝ) (hL : 0≤L)
    (hkappa : 0≤kappa) (hb1 : b1≤(1/2:ℝ)-kappa)
    (hGamma : b1≤gamma) (hGamma' : gamma'≤(1/2:ℝ)-kappa)
    (Psi : ℝ → ℝ) (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (alpha beta : ℕ → ℂ) (Y : ℕ) :
    parityOriginalParityBilinearSource434Four d L rho Psi
      (Finset.Icc 1 (4*Y+1))
      ((Finset.Icc 1 (4*Y+1)).filter (parityOriginalExponentBin434 L gamma gamma'))
      alpha beta Y =
    parityOriginalParityBilinearSource434Four d L rho Psi
      (Finset.Icc (max 1 ⌈Real.exp (b1*L)⌉₊) (4*Y+1))
      ((Finset.Icc 1 (4*Y+1)).filter (parityOriginalExponentBin434 L gamma gamma'))
      alpha beta Y := by
  classical
  unfold parityOriginalParityBilinearSource434Four
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hZero : Psi ((u:ℝ)/Real.exp L)=0
  · simp [hZero]
  · congr 1
    apply Finset.sum_congr
    · ext ⟨m,n⟩
      constructor
      · intro hz
        obtain ⟨hprod,hmpos,hnpos,hEq⟩ := Finset.mem_filter.mp hz
        obtain ⟨hm,hn⟩ := Finset.mem_product.mp hprod
        have hBin := (Finset.mem_filter.mp hn).2
        have hLower : Real.exp (b1*L)≤(n:ℝ) :=
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hGamma hL)).trans hBin.1.le
        have hUpper : (n:ℝ)≤Real.exp (((1/2:ℝ)-kappa)*L) :=
          hBin.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hGamma' hL))
        have hM := (parity_original_unbalanced_true_physical_factor_range434_four
          L b1 kappa Psi hL hPsi m n u hEq hZero hLower hUpper).1
        have hMlow : Real.exp (b1*L)≤(m:ℝ) :=
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL)).trans hM
        have hm' : m∈Finset.Icc (max 1 ⌈Real.exp (b1*L)⌉₊) (4*Y+1) :=
          Finset.mem_Icc.mpr ⟨max_le hmpos (Nat.ceil_le.mpr hMlow),(Finset.mem_Icc.mp hm).2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm',hn⟩,hmpos,hnpos,hEq⟩
      · intro hz
        obtain ⟨hprod,hmpos,hnpos,hEq⟩ := Finset.mem_filter.mp hz
        obtain ⟨hm,hn⟩ := Finset.mem_product.mp hprod
        have hm' : m∈Finset.Icc 1 (4*Y+1) :=
          Finset.mem_Icc.mpr ⟨hmpos,(Finset.mem_Icc.mp hm).2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm',hn⟩,hmpos,hnpos,hEq⟩
    · intro z hz
      rfl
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
set_option maxHeartbeats 5000000
/-- The literal unbalanced bin source equals the exact integer rectangle stage
with its original full-cell values. All three replacement stages use this identity. -/
theorem parity_original_sieve_unbalanced_bin_eq_rectangle434_four
    (proxyM proxyN : Bool) (d : ℕ) (L rho b1 kappa gamma gamma' : ℝ) (hL : 0≤L)
    (hkappa : 0≤kappa) (hb1 : b1≤(1/2:ℝ)-kappa)
    (hGamma : b1≤gamma) (hGamma' : gamma'≤(1/2:ℝ)-kappa)
    (Psi : ℝ → ℝ) (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (S : ℝ) (Y : ℕ) :
    parityOriginalSieveUnbalancedBinSource434Four proxyM proxyN d L rho Psi S gamma gamma' Y =
      parityOriginalFullCellPairStage434Four proxyM proxyN false true
        d L rho Psi S gamma gamma
        (max 1 ⌈Real.exp (b1*L)⌉₊) (4*Y+1)
        (max 1 (⌊Real.exp (gamma*L)⌋₊+1))
        (min (4*Y+1) ⌊Real.exp (gamma'*L)⌋₊) Y := by
  unfold parityOriginalSieveUnbalancedBinSource434Four parityOriginalFullCellPairStage434Four
  rw [parity_original_unbalanced_bin_source_trim_large_factor434_four
    d L rho b1 kappa gamma gamma' hL hkappa hb1 hGamma hGamma' Psi hPsi]
  rw [parity_original_exponent_bin_filter_Icc_exact434]
  apply parity_original_parity_source_coeff_congr434_four
  · intro m hm
    exact parity_original_fullcell_coefficient_nested_eq434 proxyM false L S gamma
      1 (4*Y+1) _ _ m (le_max_left _ _) le_rfl hm
  · intro n hn
    exact parity_original_fullcell_coefficient_nested_eq434 proxyN true L S gamma
      1 (4*Y+1) _ _ n (le_max_left _ _) (min_le_left _ _) hn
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
set_option maxHeartbeats 5000000
/-- Exact closed balanced rectangle for every original sharp/proxy stage. -/
theorem parity_original_sieve_balanced_eq_rectangle434_four
    (proxyM proxyN : Bool) (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ)
    (S gamma kappa : ℝ) (Y : ℕ) :
    balancedFactorSumFour proxyM proxyN d L rho Psi S gamma kappa Y =
      parityOriginalFullCellPairStage434Four proxyM proxyN true true
        d L rho Psi S gamma gamma
        (max 1 ⌈Real.exp (((1/2:ℝ)-2*kappa)*L)⌉₊)
        (min (4*Y+1) ⌊Real.exp (((1/2:ℝ)+2*kappa)*L)⌋₊)
        (max 1 ⌈Real.exp (((1/2:ℝ)-2*kappa)*L)⌉₊)
        (min (4*Y+1) ⌊Real.exp (((1/2:ℝ)+2*kappa)*L)⌋₊) Y := by
  unfold balancedFactorSumFour parityOriginalFullCellPairStage434Four
  rw [parity_original_balanced_filter_Icc_exact434]
  apply parity_original_parity_source_coeff_congr434_four
  · intro m hm
    exact parity_original_fullcell_coefficient_nested_eq434 proxyM true L S gamma
      1 (4*Y+1) _ _ m (le_max_left _ _) (min_le_left _ _) hm
  · intro n hn
    exact parity_original_fullcell_coefficient_nested_eq434 proxyN true L S gamma
      1 (4*Y+1) _ _ n (le_max_left _ _) (min_le_left _ _) hn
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
set_option maxHeartbeats 5000000
/-- The quarter shifted factor cap 4*floor(2 e^L)+1 stays below e^(2L). -/
theorem parity_original_shifted_factor_cap_le_exp_two_L434_four
    (L : ℝ) (hL : 8≤L) :
    ((4*⌊2*Real.exp L⌋₊+1:ℕ):ℝ)≤Real.exp (2*L) := by
  have hFloor := Nat.floor_le (by positivity : 0≤2*Real.exp L)
  have hx : 9≤Real.exp L := by nlinarith [Real.add_one_le_exp L]
  have hExp : Real.exp (2*L)=Real.exp L*Real.exp L := by
    rw [show 2*L=L+L by ring,Real.exp_add]
  rw [hExp]
  push_cast
  nlinarith

/-- Literal bin endpoints satisfy the required full-cell lower and upper gates.
There is no free dyadic admissibility assumption here. -/
theorem parity_original_unbalanced_bin_rectangle_endpoints434_four
    (L b1 gamma gamma' : ℝ) (hL : 8≤L) (hb1 : 0<b1) (hGamma : b1≤gamma) :
    let Y := ⌊2*Real.exp L⌋₊
    Real.exp (2*(b1/3)*L)≤((max 1 ⌈Real.exp (b1*L)⌉₊:ℕ):ℝ) ∧
    Real.exp (2*(b1/3)*L)≤((max 1 (⌊Real.exp (gamma*L)⌋₊+1):ℕ):ℝ) ∧
    ((4*Y+1:ℕ):ℝ)≤Real.exp (2*L) ∧
    ((min (4*Y+1) ⌊Real.exp (gamma'*L)⌋₊:ℕ):ℝ)≤Real.exp (2*L) := by
  dsimp only
  have hL0 : 0≤L := by linarith
  have hExp : Real.exp (2*(b1/3)*L)≤Real.exp (b1*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL0)
  have ha : Real.exp (b1*L)≤((max 1 ⌈Real.exp (b1*L)⌉₊:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.exp (b1*L)⌉₊)
  have hFloor : Real.exp (gamma*L)≤((⌊Real.exp (gamma*L)⌋₊+1:ℕ):ℝ) := by
    have h := (Nat.lt_floor_add_one (Real.exp (gamma*L))).le
    simpa using h
  have hc : Real.exp (b1*L)≤((max 1 (⌊Real.exp (gamma*L)⌋₊+1):ℕ):ℝ) :=
    ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hGamma hL0)).trans hFloor).trans
      (by exact_mod_cast le_max_right 1 (⌊Real.exp (gamma*L)⌋₊+1))
  have hCap := parity_original_shifted_factor_cap_le_exp_two_L434_four L hL
  refine ⟨hExp.trans ha,hExp.trans hc,hCap,?_⟩
  have hh : ((min (4*⌊2*Real.exp L⌋₊+1) ⌊Real.exp (gamma'*L)⌋₊:ℕ):ℝ) ≤
      ((4*⌊2*Real.exp L⌋₊+1:ℕ):ℝ) := by
    exact_mod_cast (min_le_left (4*⌊2*Real.exp L⌋₊+1) (⌊Real.exp (gamma'*L)⌋₊))
  exact hh.trans hCap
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
set_option maxHeartbeats 5000000
/-- The source choices b1<1/100 and kappa<1/50 imply every balanced endpoint gate. -/
theorem parity_original_balanced_rectangle_endpoints434_four
    (L b1 kappa : ℝ) (hL : 8≤L)
    (hb1 : 0<b1) (hb1Small : b1<(1/100:ℝ)) (hkappaSmall : kappa<(1/50:ℝ)) :
    let Y := ⌊2*Real.exp L⌋₊
    Real.exp (2*(b1/3)*L)≤
      ((max 1 ⌈Real.exp (((1/2:ℝ)-2*kappa)*L)⌉₊:ℕ):ℝ) ∧
    ((min (4*Y+1) ⌊Real.exp (((1/2:ℝ)+2*kappa)*L)⌋₊:ℕ):ℝ)≤Real.exp (2*L) := by
  dsimp only
  have hL0 : 0≤L := by linarith
  have hGap : 2*(b1/3)≤(1/2:ℝ)-2*kappa := by linarith
  have ha : Real.exp (2*(b1/3)*L)≤
      Real.exp (((1/2:ℝ)-2*kappa)*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hGap hL0)
  refine ⟨ha.trans ((Nat.le_ceil _).trans
    (by exact_mod_cast le_max_right 1 ⌈Real.exp (((1/2:ℝ)-2*kappa)*L)⌉₊)),?_⟩
  have hh : ((min (4*⌊2*Real.exp L⌋₊+1) ⌊Real.exp (((1/2:ℝ)+2*kappa)*L)⌋₊:ℕ):ℝ) ≤
      ((4*⌊2*Real.exp L⌋₊+1:ℕ):ℝ) := by
    exact_mod_cast (min_le_left (4*⌊2*Real.exp L⌋₊+1) (⌊Real.exp (((1/2:ℝ)+2*kappa)*L)⌋₊))
  exact hh.trans (parity_original_shifted_factor_cap_le_exp_two_L434_four L hL)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
/-- Exact source factor exchange; there is no half factor in an ordered pair sum. -/
theorem parity_original_parity_source_swap_factors434_four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ) (Y : ℕ) :
    parityOriginalParityBilinearSource434Four d L rho Psi K J alpha beta Y =
      parityOriginalParityBilinearSource434Four d L rho Psi J K beta alpha Y := by
  unfold parityOriginalParityBilinearSource434Four
  apply Finset.sum_congr rfl
  intro u hu
  rw [parity_original_positive_shifted_fibre_swap_factors434_four]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
theorem parity_original_fullcell_pair_stage_swap434_four
    (pm pn primeM primeN : Bool) (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ)
    (S gm gn : ℝ) (a b c e Y : ℕ) :
    parityOriginalFullCellPairStage434Four pm pn primeM primeN d L rho Psi S gm gn a b c e Y =
      parityOriginalFullCellPairStage434Four pn pm primeN primeM d L rho Psi S gn gm c e a b Y := by
  unfold parityOriginalFullCellPairStage434Four
  exact parity_original_parity_source_swap_factors434_four d L rho Psi _ _ _ _ Y
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
/-- The exact finite extraction regions: one actual source for every fixed bin,
and the one balanced ordered-pair source. -/
def parityOriginalSieveRegionStage434Four
    (pm pn : Bool) (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ)
    (S b1 kappa : ℝ) (N : ℕ) (t : ℕ → ℝ) (Y : ℕ) (region : Option (Fin N)) : ℂ :=
  match region with
  | none => balancedFactorSumFour pm pn d L rho Psi S b1 kappa Y
  | some i => parityOriginalSieveUnbalancedBinSource434Four pm pn d L rho Psi S (t i) (t (i+1)) Y
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
/-- The errors actually used by sections 8.3 and 8.4, for BOTH parity signs:
one rough-on-m replacement per bin, and two balanced replacements. -/
def requiredProxyErrorFour
    (d : ℕ) (L : ℝ) (Psi : ℝ → ℝ) (S b1 kappa : ℝ)
    (N : ℕ) (t : ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ sign : Bool, (
    (∑ i : Fin N,
      ‖parityOriginalSieveUnbalancedBinSource434Four false false d L (if sign then 1 else -1)
          Psi S (t i) (t (i+1)) Y -
        parityOriginalSieveUnbalancedBinSource434Four true false d L (if sign then 1 else -1)
          Psi S (t i) (t (i+1)) Y‖) +
    ‖balancedFactorSumFour false false d L (if sign then 1 else -1) Psi S b1 kappa Y -
      balancedFactorSumFour true false d L (if sign then 1 else -1) Psi S b1 kappa Y‖ +
    ‖balancedFactorSumFour true false d L (if sign then 1 else -1) Psi S b1 kappa Y -
      balancedFactorSumFour true true d L (if sign then 1 else -1) Psi S b1 kappa Y‖)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
/-- Stronger ledger: both steps in BOTH factor orders for every actual source region
and BOTH parity signs. This deliberately counts more than the extraction needs. -/
def allOrdersProxyErrorFour
    (d : ℕ) (L : ℝ) (Psi : ℝ → ℝ) (S b1 kappa : ℝ)
    (N : ℕ) (t : ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ sign : Bool, ∑ region : Option (Fin N),
    parityOriginalTwoOrdersProxyError434 (fun pm pn =>
      parityOriginalSieveRegionStage434Four pm pn d L (if sign then 1 else -1)
        Psi S b1 kappa N t Y region)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
/-- Complete error ledger for the actual h=-2 Parity bin and balanced sources.
All first and nonsmooth-second replacements in both orders and parity branches are
proved from the actual analytic source, with fixed finite external bins and exact
physical quarter-dyadic counts. No source mass lower bound is presumed. -/
theorem parity_eventually_original_sieve_all_proxy_errors434_four
    (N : ℕ) (b1 kappa : ℝ) (hb1 : 0<b1) (hb1Small : b1<(1/100:ℝ))
    (hkappa : 0<kappa) (hkappaSmall : kappa<(1/50:ℝ))
    (jQ : ℕ) (goal target C0 beta betaP K0 A R : ℝ)
    (hbetaP : 0<betaP) (hbstar : 2*betaP≤(b1/3))
    (hBeta : beta≤2*(b1/3))
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : (goal+2)+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S C : ℝ, 2*((B:ℝ)+1)+3<S ∧ 0<C ∧
      ∀ (t : ℕ → ℝ), Monotone t → t 0=b1 → t N=(1/2:ℝ)-kappa →
      ∀ᶠ L : ℝ in atTop,
        let d := sourceOriginalLiteralDepth 20 L
        let Y := ⌊2*Real.exp L⌋₊
        let Q := C*
          (((Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1):ℕ):ℝ)*Real.exp L*L^(-goal)
        requiredProxyErrorFour d L Psi S b1 kappa N t Y ≤
          2*((N:ℝ)+3)*Q ∧
        allOrdersProxyErrorFour d L Psi S b1 kappa N t Y ≤
          12*((N:ℝ)+1)*Q := by
  obtain ⟨H,J,B,S,hBS,hSource⟩ :=
    parity_eventually_original_both_parity_full_rectangles_proxy_steps434_four
      (ι := Option (Fin N)) jQ goal target C0 beta betaP (b1/3) K0 A R
      hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
      hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
      Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 1
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434 A R buf hSmooth hSupport 0
  let Cphys := 2250*(1+2/Real.log 2)*(Cmoment+132*C1)
  let Csource := 1+54*(2+Cphys+24*C1)
  let M_H := ∫s : ℝ, ‖s‖^H *
    ‖(𝓕 (parityOriginalLogCutoff434
      (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖
  let Kfix := (1+2/Real.log 2)^2*
    (4+Csource*(∫s : ℝ,
      ‖(𝓕 (parityOriginalLogCutoff434
        (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
        20*(2*Real.pi)^H*M_H)
  let C := |Kfix|+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨H,J,B,S,C,hBS,hC,?_⟩
  intro t ht hFirst hLast
  let gamma : Option (Fin N) → ℝ := fun r =>
    match r with | none => b1 | some i => t i
  have hgamma : ∀r,0<gamma r := by
    intro r
    cases r with
    | none => exact hb1
    | some i =>
        have hh : b1≤t i := by simpa only [hFirst] using ht (Nat.zero_le i.val)
        exact hb1.trans_le hh
  filter_upwards [hSource gamma gamma hgamma hgamma] with L hAll
  have h8 : 8≤L := by have hh := (hAll none).2.1; linarith
  have hL : 0≤L := by linarith
  let Y := ⌊2*Real.exp L⌋₊
  let d := sourceOriginalLiteralDepth 20 L
  let D : ℝ := (((Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1):ℕ):ℝ)
  let Q := C*D*Real.exp L*L^(-goal)
  have hCoef : Kfix≤C := by
    dsimp only [C]
    linarith [le_abs_self Kfix]
  have hBound : D*((1+2/Real.log 2)^2*
      ((4+Csource*(∫s : ℝ,
        ‖(𝓕 (parityOriginalLogCutoff434
          (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
          20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal))) ≤ Q := by
    have hh := mul_le_mul_of_nonneg_right hCoef
      (show 0≤D*Real.exp L*L^(-goal) by dsimp [D]; positivity)
    calc
      _ = Kfix*D*Real.exp L*L^(-goal) := by dsimp only [Kfix]; ring
      _ ≤ C*D*Real.exp L*L^(-goal) := by nlinarith [hh]
      _ = Q := rfl
  have hRect : ∀ (r : Option (Fin N)) (a b c e : ℕ),
      Real.exp (2*(b1/3)*L)≤(a:ℝ) →
      Real.exp (2*(b1/3)*L)≤(c:ℝ) →
      (b:ℝ)≤Real.exp (2*L) → (e:ℝ)≤Real.exp (2*L) →
      ∀ (p q : Bool) (rho : ℝ), rho=1 ∨ rho=(-1) →
      let src := fun pm pn => parityOriginalFullCellPairStage434Four pm pn p q
        d L rho Psi S (gamma r) (gamma r) a b c e Y
      ‖src false false-src true false‖≤Q ∧
      ‖src true false-src true true‖≤2*Q ∧
      ‖src false false-src false true‖≤Q ∧
      ‖src false true-src true true‖≤2*Q := by
    intro r a b c e ha hc hb he p q rho hSigns
    have hRest := (hAll r).2.2.2.2.2
    have hf := hRest a b c e Y ha hc hb he rfl p q rho hSigns
    have hr := hRest c e a b Y hc ha he hb rfl q p rho hSigns
    let src := fun pm pn => parityOriginalFullCellPairStage434Four pm pn p q
      d L rho Psi S (gamma r) (gamma r) a b c e Y
    let raw := D*((1+2/Real.log 2)^2*
      ((4+Csource*(∫s : ℝ,
        ‖(𝓕 (parityOriginalLogCutoff434
          (fun t : ℝ => (Psi t : ℂ)) hPsiSmooth hPsiSupport) : 𝓢(ℝ,ℂ)) s‖) +
          20*(2*Real.pi)^H*M_H)*Real.exp L*L^(-goal)))
    have hf' : ‖src false false-src true false‖≤ raw ∧
        ‖src true false-src true true‖≤2*raw := by
      simpa only [src,raw,D,Y,d,C1,Cmoment,Cphys,Csource,M_H,
        parityOriginalFullCellPairStage434Four,parityOriginalFullCellCoefficient434,
        Bool.false_eq_true,ite_false,ite_true] using And.intro hf.1 hf.2.1
    have hr' :
        ‖parityOriginalFullCellPairStage434Four false false q p d L rho Psi S
            (gamma r) (gamma r) c e a b Y -
          parityOriginalFullCellPairStage434Four true false q p d L rho Psi S
            (gamma r) (gamma r) c e a b Y‖≤ raw ∧
        ‖parityOriginalFullCellPairStage434Four true false q p d L rho Psi S
            (gamma r) (gamma r) c e a b Y -
          parityOriginalFullCellPairStage434Four true true q p d L rho Psi S
            (gamma r) (gamma r) c e a b Y‖≤2*raw := by
      simpa only [raw,D,Y,d,C1,Cmoment,Cphys,Csource,M_H,
        parityOriginalFullCellPairStage434Four,parityOriginalFullCellCoefficient434,
        Bool.false_eq_true,ite_false,ite_true] using And.intro hr.1 hr.2.1
    rw [parity_original_fullcell_pair_stage_swap434_four false false q p,
      parity_original_fullcell_pair_stage_swap434_four true false q p,
      parity_original_fullcell_pair_stage_swap434_four true true q p] at hr'
    change ‖src false false-src true false‖≤Q ∧
      ‖src true false-src true true‖≤2*Q ∧
      ‖src false false-src false true‖≤Q ∧
      ‖src false true-src true true‖≤2*Q
    exact ⟨hf'.1.trans hBound,hf'.2.trans (by linarith),
      hr'.1.trans hBound,hr'.2.trans (by linarith)⟩
  have hRegions : ∀ (r : Option (Fin N)) (rho : ℝ), rho=1 ∨ rho=(-1) →
      let src := fun pm pn =>
        parityOriginalSieveRegionStage434Four pm pn d L rho Psi S b1 kappa N t Y r
      ‖src false false-src true false‖≤Q ∧
      ‖src true false-src true true‖≤2*Q ∧
      ‖src false false-src false true‖≤Q ∧
      ‖src false true-src true true‖≤2*Q := by
    intro r rho hSigns
    cases r with
    | none =>
        have hEnd := parity_original_balanced_rectangle_endpoints434_four
          L b1 kappa h8 hb1 hb1Small hkappaSmall
        have hh := hRect none _ _ _ _ hEnd.1 hEnd.1 hEnd.2 hEnd.2 true true rho hSigns
        dsimp only [parityOriginalSieveRegionStage434Four,gamma] at hh ⊢
        simpa only [parity_original_sieve_balanced_eq_rectangle434_four] using hh
    | some i =>
        have hG : b1≤t i := by simpa only [hFirst] using ht (Nat.zero_le i.val)
        have hG' : t (i+1)≤(1/2:ℝ)-kappa := by
          simpa only [hLast] using ht (show i.val+1≤N by omega)
        have hBandb : b1≤(1/2:ℝ)-kappa := by linarith
        have hEnd := parity_original_unbalanced_bin_rectangle_endpoints434_four
          L b1 (t i) (t (i+1)) h8 hb1 hG
        have hh := hRect (some i) _ _ _ _ hEnd.1 hEnd.2.1 hEnd.2.2.1 hEnd.2.2.2
          false true rho hSigns
        dsimp only [parityOriginalSieveRegionStage434Four,gamma] at hh ⊢
        simpa only [parity_original_sieve_unbalanced_bin_eq_rectangle434_four
          _ _ d L rho b1 kappa (t i) (t (i+1)) hL hkappa.le hBandb hG hG' Psi hPsiSet]
          using hh
  have hSigns : ∀sign : Bool,(if sign then (1:ℝ) else -1)=1 ∨
      (if sign then (1:ℝ) else -1)=(-1) := by intro sign; cases sign <;> simp
  have hRequired : requiredProxyErrorFour d L Psi S b1 kappa N t Y ≤
      2*((N:ℝ)+3)*Q := by
    unfold requiredProxyErrorFour
    calc
      _ ≤ ∑ sign : Bool, ((N:ℝ)+3)*Q := by
        apply Finset.sum_le_sum
        intro sign hs
        have hSum :
            (∑ i : Fin N,
              ‖parityOriginalSieveUnbalancedBinSource434Four false false d L (if sign then 1 else -1)
                  Psi S (t i) (t (i+1)) Y -
                parityOriginalSieveUnbalancedBinSource434Four true false d L (if sign then 1 else -1)
                  Psi S (t i) (t (i+1)) Y‖) ≤ (N:ℝ)*Q := by
          calc
            _ ≤ ∑ _i : Fin N,Q := Finset.sum_le_sum (fun i _ =>
              (hRegions (some i) _ (hSigns sign)).1)
            _ = _ := by simp
        have hBal := hRegions none _ (hSigns sign)
        dsimp only [parityOriginalSieveRegionStage434Four] at hBal
        nlinarith [hSum,hBal.1,hBal.2.1]
      _ = _ := by simp; ring
  have hAllOrders : allOrdersProxyErrorFour d L Psi S b1 kappa N t Y ≤
      12*((N:ℝ)+1)*Q := by
    unfold allOrdersProxyErrorFour
    calc
      _ ≤ ∑ _sign : Bool, ∑ _r : Option (Fin N),6*Q := by
        apply Finset.sum_le_sum
        intro sign hs
        apply Finset.sum_le_sum
        intro r hr
        have hh := hRegions r _ (hSigns sign)
        unfold parityOriginalTwoOrdersProxyError434
        linarith [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
      _ = _ := by simp; ring
  dsimp only
  exact ⟨hRequired,hAllOrders⟩
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem parity_original_sieve_required_proxy_error_nonneg434_four
    (d : ℕ) (L : ℝ) (Psi : ℝ → ℝ) (S b1 kappa : ℝ)
    (N : ℕ) (t : ℕ → ℝ) (Y : ℕ) :
    0≤ requiredProxyErrorFour d L Psi S b1 kappa N t Y := by
  unfold requiredProxyErrorFour
  positivity
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem parity_original_sieve_all_orders_proxy_error_nonneg434_four
    (d : ℕ) (L : ℝ) (Psi : ℝ → ℝ) (S b1 kappa : ℝ)
    (N : ℕ) (t : ℕ → ℝ) (Y : ℕ) :
    0≤allOrdersProxyErrorFour d L Psi S b1 kappa N t Y := by
  unfold allOrdersProxyErrorFour parityOriginalTwoOrdersProxyError434
  positivity
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
/-- The D230 numeric comparison with the quarter binary-log count
Nat.log 2 (4*floor(2 e^L)+1). -/
theorem parity_eventually_original_source_D230_160_quarter_vs_Xrho221434_four
    (C c0 : ℝ) (hC : 0≤C) (hc0 : 0<c0) :
    ∀ᶠ L : ℝ in atTop,
      160*C *
      (((Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1)*
         (Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1):ℕ):ℝ) *
      Real.exp L * L^(-(230:ℝ)) ≤
      c0*Real.exp L*L^(-(222:ℝ)) := by
  let D : ℝ := (1+2/Real.log 2)^2
  have hD : 0≤D := sq_nonneg _
  filter_upwards [eventually_ge_atTop (max 8 (160*C*D/c0))] with L hLarge
  have h8 : 8≤L := (le_max_left _ _).trans hLarge
  have hLp : 0<L := by linarith
  have hOne : 1≤L := by linarith
  have hCoef : 160*C*D≤ c0*L := by
    have hh := (le_max_right (8:ℝ) (160*C*D/c0)).trans hLarge
    have hp := (div_le_iff₀ hc0).mp hh
    nlinarith [hp]
  have hPowSix : L≤L^(6:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hOne
      (by norm_num : (1:ℝ)≤6)
    simpa using hh
  have hCoefSix : 160*C*D≤ c0*L^(6:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hPowSix hc0.le,hCoef]
  have hLog := parity_original_actual_Y0_quarter_log_sq_le_L_sq434_four L h8
  have hMinus : L^(2:ℕ)*L^(-(230:ℝ)) = L^(-(228:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hLp]
    congr 1
    ring
  have hSix : L^(6:ℝ)*L^(-(228:ℝ))=L^(-(222:ℝ)) := by
    rw [←Real.rpow_add hLp]
    congr 1
    ring
  have hNonneg : 0≤160*C*Real.exp L*L^(-(230:ℝ)) := by positivity
  have hBound :
      160*C*D*L^(-(228:ℝ)) ≤ c0*L^(-(222:ℝ)) := by
    calc
      _ ≤ (c0*L^(6:ℝ))*L^(-(228:ℝ)) :=
        mul_le_mul_of_nonneg_right hCoefSix (by positivity)
      _ = c0*L^(-(222:ℝ)) := by rw [mul_assoc,hSix]
  calc
    _ ≤ 160*C*(D*L^2)*Real.exp L*L^(-(230:ℝ)) := by
      have hh := mul_le_mul_of_nonneg_left hLog
        (by positivity : 0≤160*C*Real.exp L*L^(-(230:ℝ)))
      nlinarith [hh]
    _ = (160*C*D)*(L^2*L^(-(230:ℝ)))*Real.exp L := by ring
    _ = (160*C*D*L^(-(228:ℝ)))*Real.exp L := by rw [hMinus]
    _ ≤ (c0*L^(-(222:ℝ)))*Real.exp L :=
      mul_le_mul_of_nonneg_right hBound (Real.exp_pos L).le
    _ = _ := by ring

/-- Fixed ORIGINAL D*=230 now controls the ACTUAL original bin/balanced total error,
with both steps, both factor orders, all physical external dyads and both signs.
The conclusion is little-o of the absolute exp(L)*L^(-222) scale. Conversion to
little-o(Xrho/L) still requires the true localized positive Xrho lower bound. -/
theorem parity_original_sieve_D230_total_proxy_error_littleO_exp222434_four
    (N : ℕ) (b1 kappa : ℝ) (hb1 : 0<b1) (hb1Small : b1<(1/100:ℝ))
    (hkappa : 0<kappa) (hkappaSmall : kappa<(1/50:ℝ))
    (jQ : ℕ) (target C0 beta betaP K0 A R : ℝ)
    (hbetaP : 0<betaP) (hbstar : 2*betaP≤(b1/3))
    (hBeta : beta≤2*(b1/3))
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : ((230:ℝ)+2)+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (t : ℕ → ℝ), Monotone t → t 0=b1 → t N=(1/2:ℝ)-kappa →
      Asymptotics.IsLittleO atTop
        (fun L : ℝ => requiredProxyErrorFour
          (sourceOriginalLiteralDepth 20 L) L Psi S b1 kappa N t ⌊2*Real.exp L⌋₊)
        (fun L : ℝ => Real.exp L*L^(-(222:ℝ))) ∧
      Asymptotics.IsLittleO atTop
        (fun L : ℝ => allOrdersProxyErrorFour
          (sourceOriginalLiteralDepth 20 L) L Psi S b1 kappa N t ⌊2*Real.exp L⌋₊)
        (fun L : ℝ => Real.exp L*L^(-(222:ℝ))) := by
  obtain ⟨H,J,B,S,C,hBS,hC,hSource⟩ :=
    parity_eventually_original_sieve_all_proxy_errors434_four
      N b1 kappa hb1 hb1Small hkappa hkappaSmall
      jQ 230 target C0 beta betaP K0 A R
      hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
      hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
      Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  refine ⟨H,J,B,S,hBS,?_⟩
  intro t ht hFirst hLast
  have hSourceT := hSource t ht hFirst hLast
  have hSmall : ∀ eps : ℝ,0<eps →
      ∀ᶠ L : ℝ in atTop,
        requiredProxyErrorFour
          (sourceOriginalLiteralDepth 20 L) L Psi S b1 kappa N t ⌊2*Real.exp L⌋₊ ≤
          eps*(Real.exp L*L^(-(222:ℝ))) ∧
        allOrdersProxyErrorFour
          (sourceOriginalLiteralDepth 20 L) L Psi S b1 kappa N t ⌊2*Real.exp L⌋₊ ≤
          eps*(Real.exp L*L^(-(222:ℝ))) := by
    intro eps hEps
    have hNum := parity_eventually_original_source_D230_160_quarter_vs_Xrho221434_four
      (12*((N:ℝ)+1)*C/160) eps (by positivity) hEps
    filter_upwards [hSourceT,hNum,eventually_ge_atTop (0:ℝ)] with L hS hN hL
    let D : ℝ := (((Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1)*
      (Nat.log 2 (4*⌊2*Real.exp L⌋₊+1)+1):ℕ):ℝ)
    let Q := C*D*Real.exp L*L^(-(230:ℝ))
    have hQ : 0≤Q := by dsimp [Q,D]; positivity
    have hNum' : 12*((N:ℝ)+1)*Q≤eps*(Real.exp L*L^(-(222:ℝ))) := by
      have hId : 160*(12*((N:ℝ)+1)*C/160)*D*Real.exp L*L^(-(230:ℝ)) =
          12*((N:ℝ)+1)*Q := by dsimp only [Q]; ring
      change 160*(12*((N:ℝ)+1)*C/160)*D*Real.exp L*L^(-(230:ℝ)) ≤
        eps*Real.exp L*L^(-(222:ℝ)) at hN
      rw [hId] at hN
      nlinarith
    have hRequired : 2*((N:ℝ)+3)*Q≤12*((N:ℝ)+1)*Q := by
      have hCoef : 2*((N:ℝ)+3)≤12*((N:ℝ)+1) := by nlinarith [show (0:ℝ) ≤ (N:ℝ) from Nat.cast_nonneg N]
      exact mul_le_mul_of_nonneg_right hCoef hQ
    exact ⟨hS.1.trans (hRequired.trans hNum'),hS.2.trans hNum'⟩
  constructor
  · rw [Asymptotics.isLittleO_iff]
    intro eps hEps
    filter_upwards [hSmall eps hEps,eventually_ge_atTop (0:ℝ)] with L hSmallL hL
    have hErr := parity_original_sieve_required_proxy_error_nonneg434_four
      (sourceOriginalLiteralDepth 20 L) L Psi S b1 kappa N t ⌊2*Real.exp L⌋₊
    have hScale : 0≤Real.exp L*L^(-(222:ℝ)) := by positivity
    simpa only [Real.norm_eq_abs,abs_of_nonneg hErr,abs_of_nonneg hScale] using hSmallL.1
  · rw [Asymptotics.isLittleO_iff]
    intro eps hEps
    filter_upwards [hSmall eps hEps,eventually_ge_atTop (0:ℝ)] with L hSmallL hL
    have hErr := parity_original_sieve_all_orders_proxy_error_nonneg434_four
      (sourceOriginalLiteralDepth 20 L) L Psi S b1 kappa N t ⌊2*Real.exp L⌋₊
    have hScale : 0≤Real.exp L*L^(-(222:ℝ)) := by positivity
    simpa only [Real.norm_eq_abs,abs_of_nonneg hErr,abs_of_nonneg hScale] using hSmallL.2
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical FourierTransform SchwartzMap ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 6000000
/-- Parity section7.3 for the true source: both successive replacements,
both factor orientations, all admitted original bins and balanced region,
both parity signs, with one original D*=230 choice and shared H,J,B,S
chosen before the bin endpoints. The denominator is the actual finite
localized X_rho, whose positive mass has been proved above. -/
theorem parity_original_sieve_D230_total_proxy_error_littleO_Xrho434_four
    (N : ℕ) (b1 kappa : ℝ) (hb1 : 0<b1) (hb1Small : b1<(1/100:ℝ))
    (hkappa : 0<kappa) (hkappaSmall : kappa<(1/50:ℝ))
    (jQ : ℕ) (target C0 beta betaP K0 A R : ℝ)
    (hbetaP : 0<betaP) (hbstar : 2*betaP≤(b1/3))
    (hBeta : beta≤2*(b1/3))
    (hBand : (6/5:ℝ)*sourceOriginalQActualExponent 20 jQ≤betaP/4)
    (hC0 : 0<C0) (hTarget : 0≤target)
    (hK0Target : 2*target+2*parityOriginalW1PolylogExponent434+344≤K0)
    (hPrecision : ((230:ℝ)+2)+parityOriginalSelectedECoefficientPolylogExponent434+
      parityOriginalB590FixedFourierPolynomialExponent434≤target)
    (hbeta : 0<beta)
    (hK0 : 0≤K0) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R)
    (Psi : ℝ → ℝ)
    (hPsiSmooth : ContDiff ℝ ∞ (fun t : ℝ => (Psi t : ℂ)))
    (hPsiSupport : ∀t:ℝ,(Psi t:ℂ)≠0 → (1/64:ℝ)≤t ∧ t≤64)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (hPsiPos : ∀t:ℝ,0≤Psi t)
    (hPsiLe : ∀t:ℝ,Psi t≤1)
    (hPsiInterior : ∃ t : ℝ, 1<t ∧ t<2 ∧ 0<Psi t) :
    ∃ H J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (t : ℕ → ℝ), Monotone t → t 0=b1 → t N=(1/2:ℝ)-kappa →
      ∀ rho : ℝ, (rho=1 ∨ rho=-1) →
      Asymptotics.IsLittleO atTop
        (fun L : ℝ => requiredProxyErrorFour
          (sourceOriginalLiteralDepth 20 L) L Psi S b1 kappa N t ⌊2*Real.exp L⌋₊)
        (fun L : ℝ => localizedMass Psi rho L/L) ∧
      Asymptotics.IsLittleO atTop
        (fun L : ℝ => allOrdersProxyErrorFour
          (sourceOriginalLiteralDepth 20 L) L Psi S b1 kappa N t ⌊2*Real.exp L⌋₊)
        (fun L : ℝ => localizedMass Psi rho L/L) := by
  obtain ⟨H,J,B,S,hBS,hErrors⟩ :=
    parity_original_sieve_D230_total_proxy_error_littleO_exp222434_four
      N b1 kappa hb1 hb1Small hkappa hkappaSmall
      jQ target C0 beta betaP K0 A R
      hbetaP hbstar hBeta hBand hC0 hTarget hK0Target hPrecision
      hbeta hK0 hA hR buf hSmooth hSupport hOne4 hCube
      Psi hPsiSmooth hPsiSupport hPsiSet hPsiPos hPsiLe
  have hPsiCont : Continuous Psi := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.comp hPsiSmooth.continuous
  refine ⟨H,J,B,S,hBS,?_⟩
  intro t ht hFirst hLast rho hRho
  have hE := hErrors t ht hFirst hLast
  constructor
  · exact parity_original_littleO_exp222_to_Xrho434
      Psi hPsiCont hPsiSet hPsiPos hPsiInterior _ hE.1 rho hRho
  · exact parity_original_littleO_exp222_to_Xrho434
      Psi hPsiCont hPsiSet hPsiPos hPsiInterior _ hE.2 rho hRho
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
/-- Actual source congruence error for the shifted equation p=4u+1.
The main term is the very same finite X_rho divided by phi(d). -/
def parityOriginalCongruenceRemainder434Four
    (Psi : ℝ → ℝ) (rho L : ℝ) (d : ℕ) : ℝ :=
  (∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
    if d ∣ 4*u+1 then
      parityWeight (sourceOriginalLiteralDepth 20 L) L rho u *
        Psi ((u:ℝ)/Real.exp L) else 0) -
    localizedMass Psi rho L/(d.totient:ℝ)
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
def parityOriginalCongruenceTotalError434Four
    (Psi : ℝ → ℝ) (rho theta L : ℝ) : ℝ :=
  ∑ d ∈ (Finset.range (⌊(Real.exp L)^theta⌋₊+1)).filter
    (fun d => Odd d ∧ Squarefree d),
    |parityOriginalCongruenceRemainder434Four Psi rho L d|
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
/-- Exact finite-source equality with the independently checked native
Parity5.2 remainder. In particular the residue is -2, not a retuned mask. -/
theorem parity_original_negative_congruence_remainder_eq434_four
    (Psi : ℝ → ℝ) (L : ℝ) (d : ℕ) :
    parityOriginalCongruenceRemainder434Four Psi (-1) L d =
      sourceShiftTwoRemainderFour 20 Psi L d := by
  unfold parityOriginalCongruenceRemainder434Four sourceShiftTwoRemainderFour
    sourceShiftTwoDivisorMassFour sourceOriginalMovingWeight
  rw [parity_original_minus_Xrho_eq_original_XA434]
  simp only [parity_original_minus_parity_A_eq_original_A434]
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
/-- Genuine native odd-source congruence distribution specialized at D=230.
No character, distribution, or desired mass assumption is introduced. -/
theorem parity_original_negative_congruence_D230_bound434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (theta : ℝ) (hTheta : 0<theta) (hThetaUpper : theta<1/2) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ L : ℝ in atTop,
      parityOriginalCongruenceTotalError434Four Psi (-1) theta L ≤
      C*(Real.exp L*L^(-230:ℝ) +
        localizedMass Psi (-1) L*L^(-18:ℝ)) := by
  obtain ⟨C,hC,hBound⟩ := source_shift_two_congruence_input_unconditional_four
    20 (by norm_num) Psi hSmooth hSupport hNonneg
    theta 230 hTheta hThetaUpper (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound] with L hL
  simpa only [parityOriginalCongruenceTotalError434Four,
    parity_original_negative_congruence_remainder_eq434_four,
    parity_original_minus_Xrho_eq_original_XA434] using hL
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
/-- Immediate downstream consequence: the total genuine Parity5.2 remainder
over all odd squarefree d<=x^theta is o(Xminus/L), for every fixed theta<1/2.
Only the negative parity source is asserted; the positive parity
character/congruence extension remains a separate obligation. -/
theorem parity_original_negative_congruence_littleO_Xrho434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (hInterior : ∃ t : ℝ,1<t ∧ t<2 ∧ 0<Psi t)
    (theta : ℝ) (hTheta : 0<theta) (hThetaUpper : theta<1/2) :
    Asymptotics.IsLittleO atTop
      (fun L : ℝ => parityOriginalCongruenceTotalError434Four Psi (-1) theta L)
      (fun L : ℝ => localizedMass Psi (-1) L/L) := by
  obtain ⟨C,hC,hBound⟩ :=
    parity_original_negative_congruence_D230_bound434_four
      Psi hSmooth hSupport hNonneg theta hTheta hThetaUpper
  obtain ⟨c0,hc0,hMass⟩ := localizedMass_lower_bound
    Psi hSmooth.continuous hSupport hNonneg hInterior
  have h8 : Tendsto (fun L : ℝ => L^(-8:ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<8)
  have h17 : Tendsto (fun L : ℝ => L^(-17:ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<17)
  have hCoef : Tendsto
      (fun L : ℝ => (C/c0)*L^(-8:ℝ)+C*L^(-17:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds.mul h8).add (tendsto_const_nhds.mul h17) :
        Tendsto (fun L : ℝ => (C/c0)*L^(-8:ℝ)+C*L^(-17:ℝ))
          atTop (𝓝 ((C/c0)*0+C*0)))
  rw [Asymptotics.isLittleO_iff]
  intro eps hEps
  have hSmall := (tendsto_order.mp hCoef).2 eps hEps
  filter_upwards [hBound,hMass,hSmall,eventually_gt_atTop (0:ℝ)]
    with L hB hM hSmallL hL
  let X := localizedMass Psi (-1) L
  have hMassL : c0*Real.exp L*L^(-221:ℝ)≤X := hM (-1) (Or.inr rfl)
  have hX : 0≤X :=
    (by positivity : 0≤ c0*Real.exp L*L^(-221:ℝ)).trans hMassL
  have hXL : 0≤X/L := div_nonneg hX hL.le
  have hPow (a b : ℝ) : L^a*L^b=L^(a+b) := (Real.rpow_add hL a b).symm
  have hProd : L^(-221:ℝ)*L^(-9:ℝ)=L^(-230:ℝ) := by
    rw [hPow];norm_num
  have hDiv9 : L^(-9:ℝ)=L^(-8:ℝ)/L := by
    apply (eq_div_iff (ne_of_gt hL)).mpr
    calc
      _ = L^(-9:ℝ)*L^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [hPow];norm_num
  have hDiv18 : L^(-18:ℝ)=L^(-17:ℝ)/L := by
    apply (eq_div_iff (ne_of_gt hL)).mpr
    calc
      _ = L^(-18:ℝ)*L^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [hPow];norm_num
  have hFirst : Real.exp L*L^(-230:ℝ)≤ c0⁻¹*L^(-8:ℝ)*(X/L) := by
    have hm := mul_le_mul_of_nonneg_right hMassL
      (by positivity : 0≤ c0⁻¹*L^(-9:ℝ))
    have hLeft : (c0*Real.exp L*L^(-221:ℝ))*(c0⁻¹*L^(-9:ℝ)) =
        Real.exp L*L^(-230:ℝ) := by
      calc
        _ = (c0*c0⁻¹)*Real.exp L*(L^(-221:ℝ)*L^(-9:ℝ)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt hc0),hProd];ring
    have hRight : X*(c0⁻¹*L^(-9:ℝ))=c0⁻¹*L^(-8:ℝ)*(X/L) := by
      rw [hDiv9]
      ring
    rwa [hLeft,hRight] at hm
  have hScaled : C*(Real.exp L*L^(-230:ℝ)+X*L^(-18:ℝ))≤
      ((C/c0)*L^(-8:ℝ)+C*L^(-17:ℝ))*(X/L) := by
    calc
      _ ≤ C*(c0⁻¹*L^(-8:ℝ)*(X/L)+X*L^(-18:ℝ)) :=
        mul_le_mul_of_nonneg_left (_root_.add_le_add hFirst (le_refl _)) hC
      _ = _ := by rw [hDiv18];simp only [div_eq_mul_inv];ring
  have hErrNonneg : 0≤parityOriginalCongruenceTotalError434Four Psi (-1) theta L := by
    unfold parityOriginalCongruenceTotalError434Four
    positivity
  have hFinal : parityOriginalCongruenceTotalError434Four Psi (-1) theta L≤eps*(X/L) :=
    hB.trans (hScaled.trans (mul_le_mul_of_nonneg_right hSmallL.le hXL))
  change ‖parityOriginalCongruenceTotalError434Four Psi (-1) theta L‖ ≤ eps*‖X/L‖
  simpa only [Real.norm_eq_abs,abs_of_nonneg hErrNonneg,abs_of_nonneg hXL] using hFinal
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
open Green64Analytic.Parity
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
/-- The genuine original negative-parity congruence theorem in the exact
unweighted epsilon form consumed by the initial block sieve. -/
theorem parity_original_negative_congruence_error_small434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (hInterior : ∃ t : ℝ,1<t ∧ t<2 ∧ 0<Psi t)
    (theta eps : ℝ) (hTheta : 0<theta) (hThetaUpper : theta<1/2)
    (hEps : 0<eps) :
    ∀ᶠ L : ℝ in atTop,
      (∑ d ∈ (Finset.range (⌊(Real.exp L)^theta⌋₊+1)).filter
        (fun d => Odd d ∧ Squarefree d), |sourceShiftTwoRemainderFour 20 Psi L d|) ≤
        eps * sourceOriginalXA 20
          (sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L)
          (sourceOriginalPAllActualBands 20 L) (Real.exp L) Psi / L := by
  have hSmall := (Asymptotics.isLittleO_iff.mp
    (parity_original_negative_congruence_littleO_Xrho434_four
      Psi hSmooth hSupport hNonneg hInterior theta hTheta hThetaUpper)) hEps
  filter_upwards [hSmall,eventually_gt_atTop (0:ℝ)] with L hErr hL
  have hX : 0≤localizedMass Psi (-1) L := by
    rw [parity_original_minus_Xrho_eq_original_XA434]
    exact source_original_XA_nonneg _ _ _ _ _ hNonneg
  have hE : 0≤parityOriginalCongruenceTotalError434Four Psi (-1) theta L := by
    unfold parityOriginalCongruenceTotalError434Four
    positivity
  have hXL : 0≤localizedMass Psi (-1) L/L := div_nonneg hX hL.le
  change ‖parityOriginalCongruenceTotalError434Four Psi (-1) theta L‖ ≤
    eps*‖localizedMass Psi (-1) L/L‖ at hErr
  rw [Real.norm_eq_abs,abs_of_nonneg hE,Real.norm_eq_abs,abs_of_nonneg hXL] at hErr
  simpa only [parityOriginalCongruenceTotalError434Four,
    parity_original_negative_congruence_remainder_eq434_four,
    parity_original_minus_Xrho_eq_original_XA434,mul_div_assoc] using hErr
end Green64Analytic.SourceBlockSieve
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
open Green64Analytic.Parity
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
/-- Parity's actual h=-2 initial presieve, with both bounds, the full finite
Euler product, and its explicit truncation loss. Distribution and positive
mass are proved imports; no abstract sieve or remainder premise occurs.
The finite block depth is chosen after L and produces no extra error loss. -/
theorem parity_original_negative_sharp_initial_presieve434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (hInterior : ∃ t : ℝ,1<t ∧ t<2 ∧ 0<Psi t)
    (beta theta eps : ℝ) (h : ℕ)
    (hBeta : 0<beta) (hTheta : 0<theta) (hThetaUpper : theta<1/2)
    (hh : 2≤h) (hEven : Even h)
    (hLevel : beta*(4*(h:ℝ)+2)≤theta) (hEps : 0<eps) :
    ∀ᶠ L : ℝ in atTop,
      let P := sourceAllOddPrimeSet ((Real.exp L)^beta)
      let X := sourceOriginalXA 20
        (sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L)
        (sourceOriginalPAllActualBands 20 L) (Real.exp L) Psi
      let V := ∏ q ∈ P,(1-sourceShiftTwoLocalDensity q)
      X*V*(1-parityOriginalPresieveRho434 h*Real.exp (parityOriginalPresieveRho434 h))-
        eps*X/L ≤ sourceShiftTwoSiftedMassFour 20 Psi L P ∧
      sourceShiftTwoSiftedMassFour 20 Psi L P ≤
        X*V*Real.exp (parityOriginalPresieveRho434 h)+eps*X/L := by
  filter_upwards [parity_original_negative_congruence_error_small434_four
    Psi hSmooth hSupport hNonneg hInterior theta eps hTheta hThetaUpper hEps,
    eventually_gt_atTop (0:ℝ)] with L hErr hL
  let z := (Real.exp L)^beta
  have hz : 1<z := Real.one_lt_rpow (Real.one_lt_exp_iff.mpr hL) hBeta
  obtain ⟨J,hJ⟩ := source_exists_natural_halfpower_depth z hz
  let blocks := fun j : Fin J => sourceNaturalOddPrimeBlock 1 z j.val
  have hBlocks : ∀ j q,q∈blocks j → q.Prime ∧ 3≤q ∧
      z^((1/2:ℝ)^(j.val+1))<(q:ℝ) ∧ (q:ℝ)≤z^((1/2:ℝ)^j.val) := by
    intro j q hq
    have ht := source_natural_block_prime 1 z j.val q hq
    exact ⟨ht.1,source_natural_block_odd 1 z j.val q hq,ht.2⟩
  have hP : Finset.univ.biUnion blocks=sourceAllOddPrimeSet z :=
    source_natural_unit_blocks_cover_all_odd_primes J z hz hJ
  have hBound := source_shift_two_block_sieve_four 20 Psi L z 8 J h blocks hz hh hEven
    (by norm_num) hNonneg hBlocks
    (source_shift_two_block_local_density_le_eight z hz J blocks hBlocks)
  dsimp only at hBound
  rw [hP] at hBound
  have hZLevel : z^(4*(h:ℝ)+2)≤(Real.exp L)^theta := by
    rw [←Real.rpow_mul (Real.exp_pos L).le]
    exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hL.le) hLevel
  have hPrime : ∀ p∈sourceAllOddPrimeSet z,p.Prime ∧ 3≤p := by
    intro p hp
    exact ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩
  have hSub := source_shift_two_block_divisors_in_range
    (sourceAllOddPrimeSet z) L z theta h hPrime hZLevel
  have hRaw := Finset.sum_le_sum_of_subset_of_nonneg hSub
    (fun d _ _ => abs_nonneg (sourceShiftTwoRemainderFour 20 Psi L d))
  have hSmall := hRaw.trans hErr
  constructor
  · exact (_root_.sub_le_sub_left hSmall _).trans hBound.1
  · exact hBound.2.trans (_root_.add_le_add (le_refl _) hSmall)
end Green64Analytic.SourceBlockSieve
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
noncomputable def parityOriginalConditionedWeight434Four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ) (p u : ℕ) : ℝ :=
  if p ∣ 4*u+1 then sourceOriginalMovingWeight r₀ Ψ L u else 0
end Green64Analytic.SourceBlockSieve
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
noncomputable def parityOriginalConditionedMass434Four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ) (p : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
    if p ∣ 4*u+1 ∧ ∀ q ∈ P, ¬q ∣ 4*u+1 then sourceOriginalMovingWeight r₀ Ψ L u else 0
end Green64Analytic.SourceBlockSieve
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
/-- Exact prime-conditioned original source moments, with the true p*d remainder. -/
theorem parity_original_conditioned_moment434_four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ) (p : ℕ) (P s : Finset ℕ)
    (hp : p.Prime) (hP : ∀ q ∈ P, q.Prime) (hps : p ∉ P) (hs : s ⊆ P) :
    (∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
      parityOriginalConditionedWeight434Four r₀ Ψ L p u *
        ∏ q ∈ s, if q ∈ sourceShiftTwoBadFour P u then (1:ℝ) else 0) =
    (sourceOriginalXA r₀
      (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
      (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ * sourceShiftTwoLocalDensity p) *
        (∏ q ∈ s, sourceShiftTwoLocalDensity q) +
          sourceShiftTwoRemainderFour r₀ Ψ L (p * ∏ q ∈ s, q) := by
  have hpnot : p ∉ s := fun h => hps (hs h)
  have hPi : ∀ q ∈ insert p P, q.Prime := by
    intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq; exact hp; exact hP q hq
  have hsi : insert p s ⊆ insert p P := Finset.insert_subset_insert p hs
  have h := source_shift_two_exact_block_moment_four r₀ Ψ L (insert p P) (insert p s) hPi hsi
  rw [Finset.prod_insert hpnot, Finset.prod_insert hpnot] at h
  have heq : (∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
      sourceOriginalMovingWeight r₀ Ψ L u *
        ∏ q ∈ insert p s, if q ∈ sourceShiftTwoBadFour (insert p P) u then (1:ℝ) else 0) =
      ∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
        parityOriginalConditionedWeight434Four r₀ Ψ L p u *
          ∏ q ∈ s, if q ∈ sourceShiftTwoBadFour P u then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.prod_insert hpnot]
    have he : (∏ q ∈ s, if q ∈ sourceShiftTwoBadFour (insert p P) u then (1:ℝ) else 0) =
        ∏ q ∈ s, if q ∈ sourceShiftTwoBadFour P u then (1:ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro q hq
      simp only [sourceShiftTwoBadFour, Finset.mem_filter, hs hq,
        Finset.mem_insert_of_mem (hs hq), true_and]
    rw [he]
    by_cases hd : p ∣ 4*u+1 <;> simp [parityOriginalConditionedWeight434Four,sourceShiftTwoBadFour,hd]
  rw [heq] at h
  exact h.trans (by ring)
end Green64Analytic.SourceBlockSieve
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
/-- Exact conditional sifted mass, not a test for 2u+1. -/
theorem parity_original_conditioned_sifted434_four (r₀ : ℕ) (Ψ : ℝ → ℝ) (L : ℝ)
    (p J : ℕ) (blocks : Fin J → Finset ℕ) :
    (∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
      parityOriginalConditionedWeight434Four r₀ Ψ L p u *
        (if ∀ j, blocks j ∩ sourceShiftTwoBadFour (Finset.univ.biUnion blocks) u = ∅
         then (1:ℝ) else 0)) =
      parityOriginalConditionedMass434Four r₀ Ψ L p (Finset.univ.biUnion blocks) := by
  unfold parityOriginalConditionedMass434Four
  apply Finset.sum_congr rfl
  intro u hu
  have he : (∀ j, blocks j ∩ sourceShiftTwoBadFour (Finset.univ.biUnion blocks) u = ∅) ↔
      ∀ q ∈ Finset.univ.biUnion blocks, ¬q ∣ 4*u+1 := by
    constructor
    · intro h q hq hd
      obtain ⟨j,_,hqj⟩ := Finset.mem_biUnion.mp hq
      have hm : q ∈ blocks j ∩ sourceShiftTwoBadFour (Finset.univ.biUnion blocks) u :=
        Finset.mem_inter.mpr ⟨hqj,Finset.mem_filter.mpr ⟨hq,hd⟩⟩
      rw [h j] at hm
      exact Finset.notMem_empty q hm
    · intro h j
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hh := Finset.mem_filter.mp (Finset.mem_inter.mp hq).2
      exact h q hh.1 hh.2
  rw [if_congr he rfl rfl]
  by_cases hd : p ∣ 4*u+1 <;>
    by_cases hq : ∀ q ∈ Finset.univ.biUnion blocks, ¬q ∣ 4*u+1 <;>
    simp [parityOriginalConditionedWeight434Four,hd,hq]
end Green64Analytic.SourceBlockSieve
end
end

section
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
/-- Two-sided source block sieve after conditioning on the large prime p. -/
theorem parity_original_conditioned_block_sieve434_four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L z : ℝ) (p J h : ℕ)
    (blocks : Fin J → Finset ℕ) (hz : 1 < z) (hh : 2 ≤ h) (hev : Even h)
    (hnon : ∀ t, 0 ≤ Ψ t) (hp : p.Prime)
    (hps : p ∉ Finset.univ.biUnion blocks)
    (hblocks : ∀ j q, q ∈ blocks j → q.Prime ∧ 3 ≤ q ∧
      z^((1/2:ℝ)^(j.val+1)) < (q:ℝ) ∧ (q:ℝ) ≤ z^((1/2:ℝ)^j.val)) :
    let P := Finset.univ.biUnion blocks
    let X := sourceOriginalXA r₀
      (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
      (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ
    let V := ∏ q ∈ P, (1-sourceShiftTwoLocalDensity q)
    let E := ∑ d ∈ (∏ q ∈ P,q).divisors.filter
      (fun d : ℕ => Squarefree d ∧ (d:ℝ) ≤ z^(4*(h:ℝ)+2)),
        |sourceShiftTwoRemainderFour r₀ Ψ L (p*d)|
    X*sourceShiftTwoLocalDensity p*V*(1-parityOriginalPresieveRho434 h*Real.exp (parityOriginalPresieveRho434 h))-E ≤
      parityOriginalConditionedMass434Four r₀ Ψ L p P ∧
    parityOriginalConditionedMass434Four r₀ Ψ L p P ≤
      X*sourceShiftTwoLocalDensity p*V*Real.exp (parityOriginalPresieveRho434 h)+E := by
  let P := Finset.univ.biUnion blocks
  have hP : ∀ q ∈ P, q.Prime := by
    intro q hq; obtain ⟨j,_,hq⟩ := Finset.mem_biUnion.mp hq; exact (hblocks j q hq).1
  have hden : ∀ j q, q ∈ blocks j →
      0 ≤ sourceShiftTwoLocalDensity q ∧ sourceShiftTwoLocalDensity q ≤ 1-(1/2:ℝ) := by
    intro j q hq
    have hpq := (hblocks j q hq).1
    have h3 : (3:ℝ) ≤ q := by exact_mod_cast (hblocks j q hq).2.1
    rw [sourceShiftTwoLocalDensity, Nat.totient_prime hpq, Nat.cast_sub hpq.one_le, Nat.cast_one]
    constructor
    · exact inv_nonneg.mpr (by linarith)
    · rw [inv_eq_one_div]
      apply (div_le_iff₀ (by linarith : (0:ℝ)<q-1)).mpr
      norm_num; linarith
  have hX := source_original_XA_nonneg r₀
    (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
    (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ hnon
  have h := Green64Analytic.SieveContinuation.weighted_block_sieve
    h J blocks z 8 (1/2) (Finset.range (⌊2*Real.exp L⌋₊+1))
    (parityOriginalConditionedWeight434Four r₀ Ψ L p) (sourceShiftTwoBadFour P)
    sourceShiftTwoLocalDensity (fun d => sourceShiftTwoRemainderFour r₀ Ψ L (p*d))
    (sourceOriginalXA r₀
      (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
      (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ * sourceShiftTwoLocalDensity p)
    hz hh hev (by norm_num) (by norm_num)
    (mul_nonneg hX (by unfold sourceShiftTwoLocalDensity; positivity))
    (by intro u hu; unfold parityOriginalConditionedWeight434Four; split_ifs
        · exact mul_nonneg (source_original_parity_pointwise _ _ _ _).1 (hnon _)
        · exact le_rfl)
    (fun j q hq => ⟨(hblocks j q hq).1,(hblocks j q hq).2.2⟩) hden
    (source_shift_two_block_local_density_le_eight z hz J blocks hblocks)
    (fun s hs => parity_original_conditioned_moment434_four r₀ Ψ L p P s hp hP hps hs)
  dsimp only at h ⊢
  rw [parity_original_conditioned_sifted434_four] at h
  exact h
end Green64Analytic.SourceBlockSieve
end
end

section
open Filter Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
/-- The actual unweighted congruence range, with each modulus counted once. -/
def parityOriginalShiftedRemainderRange434Four
    (r₀ : ℕ) (Psi : ℝ → ℝ) (L theta : ℝ) : ℝ :=
  ∑ d∈(Finset.range (⌊(Real.exp L)^theta⌋₊+1)).filter
    (fun d => Odd d ∧ Squarefree d),|sourceShiftTwoRemainderFour r₀ Psi L d|
end Green64Analytic.SourceBlockSieve
end
end

section
open Filter Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
/-- Genuine conditioned errors inject into the single actual modulus range.
The large prime is unique above z; no divisor multiplicity or family count
is introduced, and no coprimality of that prime with the cofactor of 4u+1
is imposed. Only the sieve modulus d is squarefree. -/
theorem parity_original_conditioned_error_bound434_four
    (r₀ : ℕ) (Psi : ℝ → ℝ) (L theta z U H : ℝ)
    (P S : Finset ℕ) (hP : ∀ q∈P,q.Prime ∧ 3≤q ∧ (q:ℝ)≤z)
    (hS : ∀ p∈S,p.Prime ∧ 3≤p ∧ z<(p:ℝ) ∧ (p:ℝ)≤U)
    (hH : 0≤H) (hLevel : U*H≤(Real.exp L)^theta) :
    (∑ p∈S,∑ d∈(∏ q∈P,q).divisors.filter
      (fun d : ℕ => Squarefree d ∧ (d:ℝ)≤H),
      |sourceShiftTwoRemainderFour r₀ Psi L (p*d)|) ≤
        parityOriginalShiftedRemainderRange434Four r₀ Psi L theta := by
  let D := (∏ q∈P,q).divisors.filter (fun d : ℕ => Squarefree d ∧ (d:ℝ)≤H)
  let T := S.product D
  let M := (Finset.range (⌊(Real.exp L)^theta⌋₊+1)).filter
    (fun d => Odd d ∧ Squarefree d)
  have hDiv (d : ℕ) (hd : d∈D) : d∣∏ q∈P,q :=
    (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hSmall (p : ℕ) (hp : p∈S) : ∀ q∈P,q.Prime ∧ q<p := by
    intro q hq
    exact ⟨(hP q hq).1,by exact_mod_cast (hP q hq).2.2.trans_lt (hS p hp).2.2.1⟩
  have hInj : Set.InjOn (fun a : ℕ×ℕ => a.1*a.2) (↑T) := by
    rintro ⟨p,d⟩ hpd ⟨p',d'⟩ hp'd' hEq
    have hpD := Finset.mem_product.mp hpd
    have hpD' := Finset.mem_product.mp hp'd'
    have h := parity_original_large_prime_divisor_pair_unique434 p p' d d'
      (hS p hpD.1).1 (hS p' hpD'.1).1 P P
      (hSmall p hpD.1) (hSmall p' hpD'.1)
      (hDiv d hpD.2) (hDiv d' hpD'.2) hEq
    exact Prod.ext h.1 h.2
  have hOddProduct : Odd (∏ q∈P,q) := by
    apply Nat.coprime_two_right.mp
    apply Nat.Coprime.prod_left
    intro q hq
    apply Nat.coprime_two_right.mpr
    exact (hP q hq).1.odd_of_ne_two (by have := (hP q hq).2.1;omega)
  have hImage : ∀ a∈T,a.1*a.2∈M := by
    rintro ⟨p,d⟩ hpd
    have hpD := Finset.mem_product.mp hpd
    obtain ⟨hp,hThree,hzp,hpU⟩ := hS p hpD.1
    have hd := Finset.mem_filter.mp hpD.2
    have hdDiv := hDiv d hpD.2
    have hNot : ¬p∣d := by
      intro hpd'
      obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q : ℕ => q)).mp
        (hpd'.trans hdDiv)
      have hEq : p=q := (Nat.prime_dvd_prime_iff_eq hp (hP q hq).1).mp hpq
      have hlt := (hSmall p hpD.1 q hq).2
      omega
    have hCop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hNot
    have hSF : Squarefree (p*d) := (Nat.squarefree_mul hCop).mpr ⟨hp.squarefree,hd.2.1⟩
    have hOddP : Odd p := hp.odd_of_ne_two (by omega)
    have hOddD : Odd d := hOddProduct.of_dvd_nat hdDiv
    have hU : 0≤U := (Nat.cast_nonneg p).trans hpU
    have hSize : ((p*d:ℕ):ℝ)≤(Real.exp L)^theta := by
      push_cast
      exact (mul_le_mul hpU hd.2.2 (Nat.cast_nonneg d) hU).trans hLevel
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hSize)),hOddP.mul hOddD,hSF⟩
  have hPush := parity_original_injective_indexed_L1_434 T M (fun a : ℕ×ℕ => a.1*a.2)
    hInj hImage (sourceShiftTwoRemainderFour r₀ Psi L)
  have hPush' : (∑ p∈S,∑ d∈D,|sourceShiftTwoRemainderFour r₀ Psi L (p*d)|) ≤
      ∑ d∈M,|sourceShiftTwoRemainderFour r₀ Psi L d| := by
    calc
      _ = ∑ a∈S.product D,|sourceShiftTwoRemainderFour r₀ Psi L (a.1*a.2)| :=
        (Finset.sum_product S D (fun a : ℕ×ℕ => |sourceShiftTwoRemainderFour r₀ Psi L (a.1*a.2)|)).symm
      _ ≤ _ := hPush
  exact hPush' 
end Green64Analytic.SourceBlockSieve
end
end

section
open Filter Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
/-- Source-true two-sided conditional sieve, with ONE global remainder sum. -/
theorem parity_original_conditioned_sum434_four
    (r₀ : ℕ) (Ψ : ℝ → ℝ) (L θ z U : ℝ) (J h : ℕ)
    (blocks : Fin J → Finset ℕ) (S : Finset ℕ)
    (hz : 1 < z) (hh : 2 ≤ h) (hev : Even h) (hnon : ∀ t, 0 ≤ Ψ t)
    (hblocks : ∀ j q, q ∈ blocks j → q.Prime ∧ 3 ≤ q ∧
      z^((1/2:ℝ)^(j.val+1)) < (q:ℝ) ∧ (q:ℝ) ≤ z^((1/2:ℝ)^j.val))
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ z < (p:ℝ) ∧ (p:ℝ) ≤ U)
    (hlevel : U*z^(4*(h:ℝ)+2) ≤ (Real.exp L)^θ) :
    let P := Finset.univ.biUnion blocks
    let X := sourceOriginalXA r₀
      (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
      (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ
    let main : ℝ := X*(∏ q ∈ P, (1-sourceShiftTwoLocalDensity q))*
      (∑ p ∈ S, sourceShiftTwoLocalDensity p)
    main*(1-parityOriginalPresieveRho434 h*Real.exp (parityOriginalPresieveRho434 h))-parityOriginalShiftedRemainderRange434Four r₀ Ψ L θ ≤
      ∑ p ∈ S,parityOriginalConditionedMass434Four r₀ Ψ L p P ∧
    (∑ p ∈ S,parityOriginalConditionedMass434Four r₀ Ψ L p P) ≤
      main*Real.exp (parityOriginalPresieveRho434 h)+parityOriginalShiftedRemainderRange434Four r₀ Ψ L θ := by
  let P := Finset.univ.biUnion blocks
  have hP : ∀ q ∈ P, q.Prime ∧ 3 ≤ q ∧ (q:ℝ) ≤ z := by
    intro q hq
    obtain ⟨j,_,hq⟩ := Finset.mem_biUnion.mp hq
    have he : (1/2:ℝ)^j.val ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨(hblocks j q hq).1,(hblocks j q hq).2.1,?_⟩
    exact (hblocks j q hq).2.2.2.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hz.le he)
  let X := sourceOriginalXA r₀
    (sourceOriginalQActualBands r₀ (sourceOriginalLiteralDepth r₀ L) L)
    (sourceOriginalPAllActualBands r₀ L) (Real.exp L) Ψ
  let V : ℝ := ∏ q ∈ P, (1-sourceShiftTwoLocalDensity q)
  let E := fun p => ∑ d ∈ (∏ q ∈ P,q).divisors.filter
    (fun d : ℕ => Squarefree d ∧ (d:ℝ) ≤ z^(4*(h:ℝ)+2)),
      |sourceShiftTwoRemainderFour r₀ Ψ L (p*d)|
  have hsumE : (∑ p ∈ S,E p) ≤ parityOriginalShiftedRemainderRange434Four r₀ Ψ L θ :=
    parity_original_conditioned_error_bound434_four r₀ Ψ L θ z U _ P S hP hS (by positivity) hlevel
  have hpoint : ∀ p ∈ S,
      X*sourceShiftTwoLocalDensity p*V*(1-parityOriginalPresieveRho434 h*Real.exp (parityOriginalPresieveRho434 h))-E p ≤
        parityOriginalConditionedMass434Four r₀ Ψ L p P ∧
      parityOriginalConditionedMass434Four r₀ Ψ L p P ≤
        X*sourceShiftTwoLocalDensity p*V*Real.exp (parityOriginalPresieveRho434 h)+E p := by
    intro p hp
    simpa only [X,V,E,P,mul_assoc] using
      parity_original_conditioned_block_sieve434_four r₀ Ψ L z p J h blocks hz hh hev hnon (hS p hp).1
        (by intro hpP; have := (hP p hpP).2.2; linarith [(hS p hp).2.2.1]) hblocks
  have hlo := Finset.sum_le_sum (fun p hp => (hpoint p hp).1)
  have hup := Finset.sum_le_sum (fun p hp => (hpoint p hp).2)
  rw [Finset.sum_sub_distrib] at hlo
  rw [Finset.sum_add_distrib] at hup
  have heq (v : ℝ) : (∑ p ∈ S,X*sourceShiftTwoLocalDensity p*V*v) =
      X*V*(∑ p ∈ S,sourceShiftTwoLocalDensity p)*v := by
    calc
      _ = ∑ p ∈ S,(X*V*v)*sourceShiftTwoLocalDensity p := by
        apply Finset.sum_congr rfl; intro p hp; ring
      _ = (X*V*v)*(∑ p ∈ S,sourceShiftTwoLocalDensity p) := by rw [Finset.mul_sum]
      _ = _ := by ring
  rw [heq] at hlo hup
  exact ⟨(sub_le_sub_left hsumE _).trans hlo,
    hup.trans (_root_.add_le_add le_rfl hsumE)⟩
end Green64Analytic.SourceBlockSieve
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
/-- The literal original finite source restricted by the least prime factor
of 4u+1. Its parity weight retains all multiplicities of primes in u. -/
def parityOriginalRoughMass434Four (Psi : ℝ → ℝ) (rho beta L : ℝ) : ℝ :=
  ∑ u ∈ Finset.range (⌊2*Real.exp L⌋₊+1),
    if (Real.exp L)^beta < ((4*u+1).minFac:ℝ) then
      parityWeight (sourceOriginalLiteralDepth 20 L) L rho u *
        Psi ((u:ℝ)/Real.exp L) else 0
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
/-- Every nonzero actual negative source weight sits at u>0: u=0 is even,
and the proved L^20-roughness of the literal Q/P alphabet excludes 2|u.
(For the shift 4u+1 the prime two never divides the shifted integer.) -/
theorem parity_original_negative_weight_prime_two_exclusion434_four
    (Psi : ℝ → ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ u : ℕ,
      sourceOriginalMovingWeight 20 Psi L u ≠ 0 → 0<u := by
  filter_upwards [source_shift_two_actual_weight_roughness 20 (by norm_num) Psi,
    eventually_ge_atTop (2:ℝ)] with L hRough hL u hw
  by_contra hu0
  have hTwoU : 2∣u := by omega
  have hLower := hRough u 2 hw Nat.prime_two hTwoU
  have hPow : (2:ℝ)^20≤L^20 := pow_le_pow_left₀ (by norm_num) hL 20
  norm_num at hPow
  norm_num at hLower
  linarith
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
/-- Exact strict least-prime-factor cutoff. The shifted integer 4u+1 is
always at least two, so no convention for the least prime factor of one
enters. The closed upper prime cutoff excludes a prime exactly at z. -/
theorem parity_original_odd_prime_avoidance_iff_minFac434_four
    (u : ℕ) (z : ℝ) (hz : 0≤z) (hu : 0<u) :
    (∀ p∈sourceAllOddPrimeSet z,¬p∣4*u+1) ↔ z<((4*u+1).minFac:ℝ) := by
  have hTwo : ¬2∣4*u+1 := by omega
  constructor
  · intro hAvoid
    by_contra hNot
    have hLe : ((4*u+1).minFac:ℝ)≤z := le_of_not_gt hNot
    have hPrime : (4*u+1).minFac.Prime := Nat.minFac_prime (by omega)
    have hDvd := Nat.minFac_dvd (4*u+1)
    have hThree : 3≤(4*u+1).minFac := by
      have hAtLeastTwo := hPrime.two_le
      by_contra h
      have he : (4*u+1).minFac=2 := by omega
      exact hTwo (by simpa only [he] using hDvd)
    have hMem : (4*u+1).minFac∈sourceAllOddPrimeSet z :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hThree,Nat.le_floor hLe⟩,hPrime⟩
    exact hAvoid _ hMem hDvd
  · intro hMin p hp hDiv
    have hPrime := (Finset.mem_filter.mp hp).2
    have hNatLe := Nat.minFac_le_of_dvd hPrime.two_le hDiv
    have hRealLe : ((4*u+1).minFac:ℝ)≤(p:ℝ) := by exact_mod_cast hNatLe
    have hpLe : (p:ℝ)≤z := by
      have hFloor : (p:ℝ)≤⌊z⌋₊ := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact hFloor.trans (Nat.floor_le hz)
    exact (not_lt_of_ge (hRealLe.trans hpLe)) hMin
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
/-- Whole finite source equality, uniformly in the cutoff exponent. On
zero-weight terms no equivalence of masks is asserted or required. -/
theorem parity_original_negative_rough_mass_eq_odd_sifted434_four
    (Psi : ℝ → ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ beta : ℝ,
      parityOriginalRoughMass434Four Psi (-1) beta L =
        sourceShiftTwoSiftedMassFour 20 Psi L
          (sourceAllOddPrimeSet ((Real.exp L)^beta)) := by
  filter_upwards [parity_original_negative_weight_prime_two_exclusion434_four Psi]
    with L hTwo beta
  unfold parityOriginalRoughMass434Four sourceShiftTwoSiftedMassFour
  apply Finset.sum_congr rfl
  intro u hu
  have hWeight :
      parityWeight (sourceOriginalLiteralDepth 20 L) L (-1) u *
        Psi ((u:ℝ)/Real.exp L)=sourceOriginalMovingWeight 20 Psi L u := by
    simp only [sourceOriginalMovingWeight,parity_original_minus_parity_A_eq_original_A434]
  rw [hWeight]
  by_cases hw : sourceOriginalMovingWeight 20 Psi L u=0
  · simp only [hw,ite_self]
  · have hMask := parity_original_odd_prime_avoidance_iff_minFac434_four u
      ((Real.exp L)^beta) (Real.rpow_pos_of_pos (Real.exp_pos L) beta).le (hTwo u hw)
    simp only [hMask]
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
/-- The genuine original Parity initial presieve in full roughness notation:
all primes, the same Xminus, the same finite Euler product, and both bounds.
Its negative parity conclusion requires no unproved source sieve input. -/
theorem parity_original_negative_full_rough_presieve434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (hInterior : ∃ t : ℝ,1<t ∧ t<2 ∧ 0<Psi t)
    (beta theta eps : ℝ) (h : ℕ)
    (hBeta : 0<beta) (hTheta : 0<theta) (hThetaUpper : theta<1/2)
    (hh : 2≤h) (hEven : Even h)
    (hLevel : beta*(4*(h:ℝ)+2)≤theta) (hEps : 0<eps) :
    ∀ᶠ L : ℝ in atTop,
      let P := sourceAllOddPrimeSet ((Real.exp L)^beta)
      let X := localizedMass Psi (-1) L
      let V := ∏ q∈P,(1-sourceShiftTwoLocalDensity q)
      X*V*(1-parityOriginalPresieveRho434 h*Real.exp (parityOriginalPresieveRho434 h))-
        eps*X/L ≤ parityOriginalRoughMass434Four Psi (-1) beta L ∧
      parityOriginalRoughMass434Four Psi (-1) beta L ≤
        X*V*Real.exp (parityOriginalPresieveRho434 h)+eps*X/L := by
  filter_upwards [parity_original_negative_sharp_initial_presieve434_four
    Psi hSmooth hSupport hNonneg hInterior beta theta eps h
    hBeta hTheta hThetaUpper hh hEven hLevel hEps,
    parity_original_negative_rough_mass_eq_odd_sifted434_four Psi] with L hSieve hEq
  rw [hEq beta]
  simpa only [parity_original_minus_Xrho_eq_original_XA434] using hSieve
end Green64Analytic.Parity
end
end

section
open Filter Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
/-- Literal prime-conditioned source sum with the full least-prime-factor
mask. No restriction on multiplicities or on the cofactor is present. -/
def parityOriginalConditionedRoughMass434Four
    (Psi : ℝ → ℝ) (rho L z : ℝ) (p : ℕ) : ℝ :=
  ∑ u∈Finset.range (⌊2*Real.exp L⌋₊+1),
    if p∣4*u+1 ∧ z<((4*u+1).minFac:ℝ) then
      parityWeight (sourceOriginalLiteralDepth 20 L) L rho u*
        Psi ((u:ℝ)/Real.exp L) else 0
end Green64Analytic.Parity
end
end

section
open Filter Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
theorem parity_original_negative_conditioned_rough_eq434_four (Psi : ℝ → ℝ) :
    ∀ᶠ L : ℝ in atTop,∀ z : ℝ,0≤z → ∀ p : ℕ,
      parityOriginalConditionedRoughMass434Four Psi (-1) L z p=
        parityOriginalConditionedMass434Four 20 Psi L p (sourceAllOddPrimeSet z) := by
  filter_upwards [parity_original_negative_weight_prime_two_exclusion434_four Psi]
    with L hTwo z hz p
  unfold parityOriginalConditionedRoughMass434Four parityOriginalConditionedMass434Four
  apply Finset.sum_congr rfl
  intro u hu
  have hWeight :
      parityWeight (sourceOriginalLiteralDepth 20 L) L (-1) u*
        Psi ((u:ℝ)/Real.exp L)=sourceOriginalMovingWeight 20 Psi L u := by
    simp only [sourceOriginalMovingWeight,parity_original_minus_parity_A_eq_original_A434]
  rw [hWeight]
  by_cases hw : sourceOriginalMovingWeight 20 Psi L u=0
  · simp only [hw,ite_self]
  · have hMask := parity_original_odd_prime_avoidance_iff_minFac434_four u z hz (hTwo u hw)
    simp only [hMask]
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
open Green64Analytic.SmallB
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
/-- The actual full-roughness initial presieve with Parity's original floor
depth and theta=1/2-kappa, all chosen before L. -/
theorem parity_original_negative_full_rough_source_depth434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (hInterior : ∃ t : ℝ,1<t ∧ t<2 ∧ 0<Psi t)
    (beta kappa eps : ℝ) (hBeta : 0<beta) (hSmall : beta≤1/100)
    (hKappa : 0<kappa) (hKappaUpper : kappa<1/50) (hEps : 0<eps) :
    ∀ᶠ L : ℝ in atTop,
      let P := sourceAllOddPrimeSet ((Real.exp L)^beta)
      let X := localizedMass Psi (-1) L
      let V := ∏ q∈P,(1-sourceShiftTwoLocalDensity q)
      let rho := parityOriginalPresieveRho434 (sourceDepth beta)
      X*V*(1-rho*Real.exp rho)-eps*X/L ≤ parityOriginalRoughMass434Four Psi (-1) beta L ∧
      parityOriginalRoughMass434Four Psi (-1) beta L ≤ X*V*Real.exp rho+eps*X/L := by
  have hDepth := parity_original_presieve_source_depth_budget434 beta kappa hBeta hSmall hKappaUpper
  exact parity_original_negative_full_rough_presieve434_four
    Psi hSmooth hSupport hNonneg hInterior beta (1/2-kappa) eps (sourceDepth beta)
    hBeta (by linarith) (by linarith) hDepth.1 hDepth.2.1 hDepth.2.2.2 hEps
end Green64Analytic.Parity
end
end
