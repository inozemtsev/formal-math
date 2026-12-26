module

public import Green64.Library.Sieve.Foundations.Part049
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part047

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part049` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 3500000
/-- Full original signed factorial/epsilon Mellin source is invariant
under alpha replacing only when the two actual coefficient functions
agree ON its genuine K support; no signed subsum bound, no assumption
about source Q/P or beta normalization. -/
theorem parity_original_signed_source_alpha_congr_on_K434_four
    (d : ℕ) (L : ℝ) (Psi : ℝ → ℝ)
    (K J : Finset ℕ) (alpha alpha' beta : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ)
    (hAlpha : ∀m∈K,alpha m=alpha' m) :
    parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi K J alpha beta signed rho Y =
    parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi K J alpha' beta signed rho Y := by
  classical
  unfold parityOriginalShiftTwoSignedBilinearMellinSource434Four
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hP := (Finset.mem_filter.mp hz).1
  have hm := (Finset.mem_product.mp hP).1
  rw [hAlpha z.1 hm]
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 3500000
/-- Native ORIGINAL Parity §7.3 whole full-cell prime/rough SIGNED
source (actual 20! factorial, ε sign, rho Mellin phase) is exactly
the sum over physically attained quarter dyad K/J nested Icc cuts
with the genuine native b629 fine alpha on each cut, retaining the
same original source full-cell B_I values and unchanged beta.
This closes the actual SIGNED carrier identity; it is stronger than
the earlier separately checked unsigned sourceOriginalA equality. -/
theorem parity_original_signed_fullcell_eq_quarter_b629_cut_sources434_four
    (d : ℕ) (L : ℝ) (Psi : ℝ → ℝ)
    (hL : 0≤L) (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (a b c e Y : ℕ) (ha : 0<a) (hc : 0<c)
    (prime : Bool) (S gamma : ℝ) (beta : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) :
    parityOriginalShiftTwoSignedBilinearMellinSource434Four d L Psi
      (Finset.Icc a b) (Finset.Icc c e)
      (parityOriginalActualFullDyadProxyDifference434 prime L S gamma a b)
      beta signed rho Y =
    ∑ scale ∈ (parityOriginalActualTypeIIDyadicPairScales434
        (parityOriginalTypeIIPhysicalPairs434Four
          (Finset.Icc a b) (Finset.Icc c e) Y)).filter
          (parityOriginalTypeIIQuarterProductGate434Four L),
      parityOriginalShiftTwoSignedBilinearMellinSource434Four d L Psi
        (Finset.Icc (max a scale.1) (min b (2*scale.1-1)))
        (Finset.Icc (max c scale.2) (min e (2*scale.2-1)))
        (restrictSequence
          (Finset.Icc (max a scale.1) (min b (2*scale.1-1)))
          (b629ActualFineAlpha434 prime L S gamma
            (max a scale.1) (min b (2*scale.1-1))))
        beta signed rho Y := by
  classical
  rw [parity_original_signed_positive_Icc_eq_quarter_nested_sources434_four
    d L Psi hL hPsi a b c e Y ha hc
    (parityOriginalActualFullDyadProxyDifference434 prime L S gamma a b)
    beta signed rho]
  apply Finset.sum_congr rfl
  intro scale hs
  apply parity_original_signed_source_alpha_congr_on_K434_four
  intro m hm
  -- The attained literal scale is a power of two; rewrite its
  -- original historical `Nat.log` to this same true source scale.
  have hAttained := (Finset.mem_filter.mp hs).1
  obtain ⟨z,hz,hScale⟩ := Finset.mem_image.mp hAttained
  have hScaleM : scale.1 = 2^(Nat.log 2 z.1) := by
    exact (congrArg Prod.fst hScale).symm
  have hPower : 2^(Nat.log 2 scale.1) = scale.1 := by
    rw [hScaleM]
    have hp := Nat.log_pow (by norm_num : 1<2) (Nat.log 2 z.1)
    simpa only [hp]
  have hh := parity_original_actual_quarter_fullcell_alpha_eq_b629_cut434
    prime L S gamma a b (Nat.log 2 scale.1) m
  simp only [pow_succ,hPower,mul_comm] at hh
  have hmAlt : m ∈ Finset.Icc (max a scale.1) (min b (scale.1*2-1)) := by
    simpa only [mul_comm (2:ℕ) scale.1] using hm
  have hEq :
      parityOriginalActualFullDyadProxyDifference434 prime L S gamma a b m =
      b629ActualFineAlpha434 prime L S gamma
        (max a scale.1) (min b (2*scale.1-1)) m := by
    simpa only [restrictSequence,hmAlt,ite_true,
      mul_comm (2:ℕ) scale.1] using hh
  simpa only [restrictSequence,hm,ite_true] using hEq
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 2300000
/-- Exact source algebra: the original signed second replacement
against an ALREADY nonsmooth first proxy B1 is TWICE the true
source with factors exchanged and B1/2 as bounded beta. All
original signed epsilon factorial Q/P/Mellin arithmetic intact. -/
theorem parity_original_signed_second_proxy_swapped_half_exact434_four
    (d : ℕ) (L : ℝ) (Psi : ℝ → ℝ)
    (K J : Finset ℕ) (proxyM deltaN : ℕ → ℂ)
    (signed : Bool) (rho : ℝ) (Y : ℕ) :
    parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi K J proxyM deltaN signed rho Y =
    2 * parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi J K deltaN (fun m => proxyM m/(2:ℂ)) signed rho Y := by
  rw [parity_original_signed_source_swap_factors434_four]
  unfold parityOriginalShiftTwoSignedBilinearMellinSource434Four
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hPair :
      (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four J K u,
        deltaN z.1 * proxyM z.2) =
      2 * (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four J K u,
        deltaN z.1 * (proxyM z.2/(2:ℂ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  rw [hPair]
  ring
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 1600000
/-- The true original Parity §7.3 UNBALANCED physical factor range:
if the real smooth source Ψ(u/exp L) is nonzero, h=-2 means
m*n=u+2, and the smaller factor n is in its actual source window
exp(b1 L)≤n≤exp((1/2−κ)L), then the larger factor m lies between
exp((1/2+κ)L) and 4 exp((1−b1)L). Unlike an abstract x-scale
intuition, the upper constant 4 pays the literal shifted +2 and
compact Ψ support [1,2]. No η, β, test proxy or source family
cardinality is assumed. -/
theorem parity_original_unbalanced_true_physical_factor_range434_four
    (L b1 kappa : ℝ) (Psi : ℝ → ℝ)
    (hL : 0≤L)
    (hPsi : Function.support Psi ⊆ Set.Icc 1 2)
    (m n u : ℕ)
    (hEq : m*n=4*u+1)
    (hNonzero : Psi ((u:ℝ)/Real.exp L)≠0)
    (hNlower : Real.exp (b1*L)≤(n:ℝ))
    (hNupper : (n:ℝ)≤Real.exp ((1/2-kappa)*L)) :
    Real.exp ((1/2+kappa)*L)≤(m:ℝ) ∧
      (m:ℝ)≤9*Real.exp ((1-b1)*L) := by
  have hePos : 0<Real.exp L := Real.exp_pos _
  have heOne : 1≤Real.exp L := by
    have hh := Real.add_one_le_exp L
    linarith
  have hPsiWindow : (u:ℝ)/Real.exp L∈Set.Icc 1 2 :=
    hPsi (by simpa only [Function.mem_support] using hNonzero)
  have huLower : Real.exp L≤(u:ℝ) :=
    by simpa only [one_mul] using (le_div_iff₀ hePos).mp (Set.mem_Icc.mp hPsiWindow).1
  have huUpper : (u:ℝ)≤2*Real.exp L :=
    (div_le_iff₀ hePos).mp (Set.mem_Icc.mp hPsiWindow).2
  have hProd : (m:ℝ)*(n:ℝ)=4*(u:ℝ)+1 := by
    exact_mod_cast hEq
  have hProdLower : Real.exp L≤(m:ℝ)*(n:ℝ) := by
    linarith
  have hProdUpper : (m:ℝ)*(n:ℝ)≤9*Real.exp L := by
    linarith
  have hNpos : 0<(n:ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hNlower
  have hMp : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hLowFactor :
      Real.exp ((1/2+kappa)*L)*Real.exp ((1/2-kappa)*L)=Real.exp L := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hUpperFactor :
      Real.exp ((1-b1)*L)*Real.exp (b1*L)=Real.exp L := by
    rw [←Real.exp_add]
    congr 1
    ring
  constructor
  · by_contra h
    have hmSmall : (m:ℝ)<Real.exp ((1/2+kappa)*L) := lt_of_not_ge h
    have hnProd := mul_le_mul_of_nonneg_left hNupper hMp
    have hmProd := mul_lt_mul_of_pos_right hmSmall hNpos
    nlinarith [hnProd,hmProd,hLowFactor,hProdLower]
  · by_contra h
    have hmBig : 9*Real.exp ((1-b1)*L)<(m:ℝ) := lt_of_not_ge h
    have hnProd := mul_le_mul_of_nonneg_left hNlower hMp
    have hmProd := mul_lt_mul_of_pos_right hmBig (Real.exp_pos (b1*L))
    nlinarith [hnProd,hmProd,hUpperFactor,hProdUpper]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_B633_full_fourier_fixed_chi_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck : ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs))
          (rho xi1 xi2 xi3 U : ℝ)
          (ζ : EuclideanSpace ℝ (Fin 3)),
          0 < U → |rho| ≤ L^Cfreq →
          |xi1+2*Real.pi*(ζ 0)| ≤ L^Cfreq →
          |xi2+2*Real.pi*(ζ 1)| ≤ L^Cfreq →
          |xi3+2*Real.pi*(ζ 2)| ≤ L^Cfreq →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine →
          (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (signed : Bool),
        let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L)
          L band slot delta freq (Finset.Icc a b)
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
          (2*(8*k).natAbs) chi 0 0
        let N := Finset.Icc 1 ⌊64*Z⌋₊
        let original := parityOriginalHistoricalActualB633FullFourierCofactor434
          L rho xi1 xi2 xi3 U Z k N F.alpha F.residual
          (2*(8*k).natAbs) chi F.lo F.hi signed
          parityOriginalHistoricalDyadicSmoothPsi434 ζ
        ‖original‖ ≤ Z*L^(-target) := by
  obtain ⟨Kpsi,hKpsi,hPsiBudget⟩ :=
    parity_original_historical_fixed_smooth_dyadic_psi_log_budget434
  obtain ⟨J,B,S,hSB,hSave⟩ :=
    parity_eventually_actual_original_Parity417_physical_cofactor_saving_common_precision434_four
      jQ target Cfreq CZ Ck 0 Kpsi
      hTarget hCZ hCk (by norm_num) hKpsi
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hSave := hSave beta gamma hbeta hgamma
  filter_upwards [hSave,eventually_ge_atTop (1:ℝ)] with L hSaveL hL
  refine ⟨hSaveL.1,hSaveL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
    chi rho xi1 xi2 xi3 U ζ hU hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu hub signed
  dsimp only
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L
    band slot delta freq (Finset.Icc a b)
    (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
  let psi : ℝ → ℂ := parityOriginalHistoricalDyadicSmoothPsi434
  let original := parityOriginalHistoricalActualB633FullFourierCofactor434
    L rho xi1 xi2 xi3 U Z k N F.alpha F.residual
    (2*(8*k).natAbs) chi F.lo F.hi signed psi ζ
  let shifted := parityOriginalEq417PhysicalCofactors434
    L rho (xi1+2*Real.pi*(ζ 0)) (xi2+2*Real.pi*(ζ 1))
      (xi3+2*Real.pi*(ζ 2)) 0 Z k N F.alpha F.residual
      (2*(8*k).natAbs) chi F.lo F.hi signed psi
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hL
  have hZpos : 0 < Z := by
    have h : 0 < Real.exp L*L^(-CZ) :=
      mul_pos (Real.exp_pos L) (Real.rpow_pos_of_pos hLpos _)
    exact h.trans_le hZlo
  have hN : ∀ z∈N,0 < z := by
    intro z hz
    exact (Finset.mem_Icc.mp hz).1
  have h0 : |(0:ℝ)| ≤ L^Cfreq := by
    simpa only [abs_zero] using (Real.rpow_nonneg hLpos.le Cfreq)
  have hBound : ‖shifted‖ ≤ Z*L^(-target) :=
    hSaveL.2.2 hFamily Z hZlo hZhi band hband slot delta freq
      k hk hkBound chi rho
      (xi1+2*Real.pi*(ζ 0)) (xi2+2*Real.pi*(ζ 1))
      (xi3+2*Real.pi*(ζ 2)) 0 hrho hxi1 hxi2 hxi3 h0
      prime lFine uFine a b hFineLow hl hu hub signed psi
      parity_original_historical_dyadic_smooth_psi_contDiff434
      parity_original_historical_dyadic_psi_Parity417_support434
      (hPsiBudget L)
  have hExp : original =
      parityOriginalHistoricalB633ThreeFourierScale434 U Z ζ * shifted := by
    dsimp [original,shifted]
    rw [parity_original_historical_actual_B633_full_cofactor_fourier_shift434
      L rho xi1 xi2 xi3 U Z k N hN F.alpha F.residual
      (2*(8*k).natAbs) chi F.lo F.hi signed psi ζ hU hZpos]
    congr 1
  change ‖original‖ ≤ Z*L^(-target)
  rw [hExp,norm_mul,parity_original_historical_B633_three_fourier_scale_norm_one434,one_mul]
  exact hBound
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_B633_full_chi_fourier_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck : ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (rho xi1 xi2 xi3 U : ℝ)
          (ζ : EuclideanSpace ℝ (Fin 3)),
          0 < U → |rho| ≤ L^Cfreq →
          |xi1+2*Real.pi*(ζ 0)| ≤ L^Cfreq →
          |xi2+2*Real.pi*(ζ 1)| ≤ L^Cfreq →
          |xi3+2*Real.pi*(ζ 2)| ≤ L^Cfreq →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine →
          (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (signed : Bool),
        let N := Finset.Icc 1 ⌊64*Z⌋₊
        let F : DirichletCharacter ℂ (2*(8*k).natAbs) → PrimeSlotCore := fun chi =>
          sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L)
            L band slot delta freq (Finset.Icc a b)
            (b629ActualFineAlpha434 prime L S gamma lFine uFine)
            (2*(8*k).natAbs) chi 0 0
        let original := ∑ chi : DirichletCharacter ℂ (2*(8*k).natAbs),
          parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
            parityOriginalHistoricalActualB633FullFourierCofactor434
              L rho xi1 xi2 xi3 U Z k N (F chi).alpha (F chi).residual
              (2*(8*k).natAbs) chi (F chi).lo (F chi).hi signed
              parityOriginalHistoricalDyadicSmoothPsi434 ζ
        ‖original‖ ≤ Z*L^(-target) := by
  obtain ⟨J,B,S,hSB,hEachL⟩ :=
    parity_eventually_original_actual_B633_full_fourier_fixed_chi_saving_common_precision434_four
      jQ target Cfreq CZ Ck hTarget hCZ hCk
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hEachL := hEachL beta gamma hbeta hgamma
  filter_upwards [hEachL,eventually_ge_atTop (1:ℝ)] with L hEachL hL
  refine ⟨hEachL.1,hEachL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hband slot delta freq k hk hkBound
    rho xi1 xi2 xi3 U ζ hU hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu hub signed
  dsimp only
  let N := Finset.Icc 1 ⌊64*Z⌋₊
  let F : DirichletCharacter ℂ (2*(8*k).natAbs) → PrimeSlotCore := fun chi =>
    sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L)
      L band slot delta freq (Finset.Icc a b)
      (b629ActualFineAlpha434 prime L S gamma lFine uFine)
      (2*(8*k).natAbs) chi 0 0
  let W : DirichletCharacter ℂ (2*(8*k).natAbs) → ℂ := fun chi =>
    parityOriginalHistoricalActualB633FullFourierCofactor434
      L rho xi1 xi2 xi3 U Z k N (F chi).alpha (F chi).residual
      (2*(8*k).natAbs) chi (F chi).lo (F chi).hi signed
      parityOriginalHistoricalDyadicSmoothPsi434 ζ
  have hAll (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) :
      ‖W chi‖ ≤ Z*L^(-target) := by
    exact hEachL.2.2 hFamily Z hZlo hZhi band hband slot delta freq
      k hk hkBound chi rho xi1 xi2 xi3 U ζ hU hrho hxi1 hxi2 hxi3
      prime lFine uFine a b hFineLow hl hu hub signed
  have hZpos : 0 < Z := by
    have hLpos : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hL
    have h : 0 < Real.exp L*L^(-CZ) :=
      mul_pos (Real.exp_pos L) (Real.rpow_pos_of_pos hLpos _)
    exact h.trans_le hZlo
  have hM : 0 ≤ Z*L^(-target) :=
    (mul_nonneg hZpos.le (Real.rpow_nonneg (le_trans (by norm_num : (0:ℝ)≤1) hL) _))
  change ‖∑ chi : DirichletCharacter ℂ (2*(8*k).natAbs),
    parityShiftTwoMaskCoefficient434 (8*k).natAbs chi * W chi‖ ≤ Z*L^(-target)
  calc
    _ ≤ ∑ chi : DirichletCharacter ℂ (2*(8*k).natAbs),
        ‖parityShiftTwoMaskCoefficient434 (8*k).natAbs chi * W chi‖ := norm_sum_le _ _
    _ ≤ ∑ chi : DirichletCharacter ℂ (2*(8*k).natAbs),
        ‖parityShiftTwoMaskCoefficient434 (8*k).natAbs chi‖ * (Z*L^(-target)) := by
          apply Finset.sum_le_sum
          intro chi hchi
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hAll chi) (norm_nonneg _)
    _ = (Z*L^(-target)) *
        (∑ chi : DirichletCharacter ℂ (2*(8*k).natAbs),
          ‖parityShiftTwoMaskCoefficient434 (8*k).natAbs chi‖) := by
          rw [←Finset.sum_mul]
          ring
    _ ≤ (Z*L^(-target))*1 :=
      mul_le_mul_of_nonneg_left
        (parity_signed_shift_two_mask_coefficient_mass_le_one434_four (8*k) (mul_ne_zero (by norm_num) hk)) hM
    _ = _ := mul_one _
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_B509_source_core_full_chi_fourier_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck : ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (rho xi1 xi2 xi3 U : ℝ)
          (ζ : EuclideanSpace ℝ (Fin 3)),
          0 < U → |rho| ≤ L^Cfreq →
          |xi1+2*Real.pi*(ζ 0)| ≤ L^Cfreq →
          |xi2+2*Real.pi*(ζ 1)| ≤ L^Cfreq →
          |xi3+2*Real.pi*(ζ 2)| ≤ L^Cfreq →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine →
          (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (signed : Bool),
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let N := Finset.Icc 1 ⌊64*Z⌋₊
        let sourceF : DirichletCharacter ℂ (2*(8*k).natAbs) → PrimeSlotCore := fun chi =>
          sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L)
            L band slot delta freq K alpha (2*(8*k).natAbs) chi 0 0
        let original := ∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
          parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
            parityOriginalHistoricalActualB633FullFourierCofactor434
              L rho xi1 xi2 xi3 U Z k N alpha
              (sourceF chi).residual (2*(8*k).natAbs) chi
              (sourceF chi).lo (sourceF chi).hi signed
              parityOriginalHistoricalDyadicSmoothPsi434 ζ
        ‖original‖ ≤ Z*L^(-target) := by
  obtain ⟨J,B,S,hSB,hSave⟩ :=
    parity_eventually_original_actual_B633_full_chi_fourier_saving_common_precision434_four
      jQ target Cfreq CZ Ck hTarget hCZ hCk
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hSave := hSave beta gamma hbeta hgamma
  filter_upwards [hSave] with L hSaveL
  refine ⟨hSaveL.1,hSaveL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hBand slot delta freq k hk hkBound
    rho xi1 xi2 xi3 U ζ hU hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu hub signed
  dsimp only
  let K := Finset.Icc a b
  let raw := b629ActualFineAlpha434 prime L S gamma lFine uFine
  let alpha := restrictSequence K raw
  let N := Finset.Icc 1 ⌊64*Z⌋₊
  let sourceF : DirichletCharacter ℂ (2*(8*k).natAbs) → PrimeSlotCore := fun chi =>
    sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L)
      L band slot delta freq K alpha (2*(8*k).natAbs) chi 0 0
  let rawF : DirichletCharacter ℂ (2*(8*k).natAbs) → PrimeSlotCore := fun chi =>
    sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L)
      L band slot delta freq K raw (2*(8*k).natAbs) chi 0 0
  have hCore (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) :
      sourceF chi=rawF chi :=
    parity_original_native_source_B509_core_double_fine_restrict_eq_raw434
      20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq K raw
      (2*(8*k).natAbs) chi 0 0
  have hAlpha (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) :
      (rawF chi).alpha=alpha := rfl
  have hSourceRaw :
      (∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
        parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
          parityOriginalHistoricalActualB633FullFourierCofactor434
            L rho xi1 xi2 xi3 U Z k N alpha
            (sourceF chi).residual (2*(8*k).natAbs) chi
            (sourceF chi).lo (sourceF chi).hi signed
            parityOriginalHistoricalDyadicSmoothPsi434 ζ) =
      (∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
        parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
          parityOriginalHistoricalActualB633FullFourierCofactor434
            L rho xi1 xi2 xi3 U Z k N (rawF chi).alpha
            (rawF chi).residual (2*(8*k).natAbs) chi
            (rawF chi).lo (rawF chi).hi signed
            parityOriginalHistoricalDyadicSmoothPsi434 ζ) := by
    apply Finset.sum_congr rfl
    intro chi hchi
    rw [hCore chi, hAlpha chi]
  have hRawSave := hSaveL.2.2 hFamily Z hZlo hZhi band hBand slot delta freq
    k hk hkBound rho xi1 xi2 xi3 U ζ hU hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu hub signed
  change ‖∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
      parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
        parityOriginalHistoricalActualB633FullFourierCofactor434
          L rho xi1 xi2 xi3 U Z k N alpha
          (sourceF chi).residual (2*(8*k).natAbs) chi
          (sourceF chi).lo (sourceF chi).hi signed
          parityOriginalHistoricalDyadicSmoothPsi434 ζ‖ ≤ Z*L^(-target)
  rw [hSourceRaw]
  exact hRawSave
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_B509_source_core_full_chi_fourier_ball_saving_common_precision434_four
    (jQ : ℕ) (target Cfreq CZ Ck : ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (rho xi1 xi2 xi3 U : ℝ) (T : ℝ)
          (f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)),
          0 < U → |rho| ≤ L^Cfreq →
          (∀ ζ : EuclideanSpace ℝ (Fin 3), ‖ζ‖ ≤ T →
            |xi1+2*Real.pi*(ζ 0)| ≤ L^Cfreq ∧
            |xi2+2*Real.pi*(ζ 1)| ≤ L^Cfreq ∧
            |xi3+2*Real.pi*(ζ 2)| ≤ L^Cfreq) →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine →
          (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (signed : Bool),
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let N := Finset.Icc 1 ⌊64*Z⌋₊
        let sourceF : DirichletCharacter ℂ (2*(8*k).natAbs) → PrimeSlotCore := fun chi =>
          sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L)
            L band slot delta freq K alpha (2*(8*k).natAbs) chi 0 0
        let original : EuclideanSpace ℝ (Fin 3) → ℂ := fun ζ =>
          ∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
            parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
              parityOriginalHistoricalActualB633FullFourierCofactor434
                L rho xi1 xi2 xi3 U Z k N alpha
                (sourceF chi).residual (2*(8*k).natAbs) chi
                (sourceF chi).lo (sourceF chi).hi signed
                parityOriginalHistoricalDyadicSmoothPsi434 ζ
        ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖ ≤ T} : Set _),
            (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ * original ζ‖ ≤
          (Z*L^(-target))*parityOriginal3DSourceMomentFiniteBudget434 0 f := by
  obtain ⟨J,B,S,hSB,hSave⟩ :=
    parity_eventually_original_actual_B509_source_core_full_chi_fourier_saving_common_precision434_four
      jQ target Cfreq CZ Ck hTarget hCZ hCk
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hSave := hSave beta gamma hbeta hgamma
  filter_upwards [hSave,eventually_ge_atTop (1:ℝ)] with L hSaveL hL
  refine ⟨hSaveL.1,hSaveL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hBand slot delta freq k hk hkBound
    rho xi1 xi2 xi3 U T f hU hrho hFrequencies
    prime lFine uFine a b hFineLow hl hu hub signed
  dsimp only
  let K := Finset.Icc a b
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let N := Finset.Icc 1 ⌊64*Z⌋₊
  let sourceF : DirichletCharacter ℂ (2*(8*k).natAbs) → PrimeSlotCore := fun chi =>
    sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L)
      L band slot delta freq K alpha (2*(8*k).natAbs) chi 0 0
  let G : EuclideanSpace ℝ (Fin 3) → ℂ := fun ζ =>
    ∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
      parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
        parityOriginalHistoricalActualB633FullFourierCofactor434
          L rho xi1 xi2 xi3 U Z k N alpha
          (sourceF chi).residual (2*(8*k).natAbs) chi
          (sourceF chi).lo (sourceF chi).hi signed
          parityOriginalHistoricalDyadicSmoothPsi434 ζ
  have hCont : Continuous G := by
    dsimp only [G]
    apply continuous_finset_sum
    intro chi hchi
    exact continuous_const.mul
      (parity_original_actual_B633_full_fourier_cofactor_continuous434
        L rho xi1 xi2 xi3 U Z k N alpha (sourceF chi).residual
        (2*(8*k).natAbs) chi (sourceF chi).lo (sourceF chi).hi
        signed parityOriginalHistoricalDyadicSmoothPsi434)
  have hZpos : 0 < Z := by
    have hLpos : 0 < L := by linarith
    have hh : 0 < Real.exp L*L^(-CZ) :=
      mul_pos (Real.exp_pos L) (Real.rpow_pos_of_pos hLpos _)
    exact hh.trans_le hZlo
  have hM : 0 ≤ Z*L^(-target) :=
    mul_nonneg hZpos.le (Real.rpow_nonneg (by linarith : 0≤L) _)
  have hPoint (ζ : EuclideanSpace ℝ (Fin 3)) (hζ : ‖ζ‖≤T) :
      ‖G ζ‖≤Z*L^(-target) := by
    obtain ⟨h1,h2,h3⟩ := hFrequencies ζ hζ
    have hSaved := hSaveL.2.2 hFamily Z hZlo hZhi band hBand slot delta freq
      k hk hkBound rho xi1 xi2 xi3 U ζ hU hrho h1 h2 h3
      prime lFine uFine a b hFineLow hl hu hub signed
    exact hSaved
  change ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖ ≤ T} : Set _),
    (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ * G ζ‖ ≤
    (Z*L^(-target))*parityOriginal3DSourceMomentFiniteBudget434 0 f
  exact parity_original_signed_continuous_ball_source_moment434
    f G T (Z*L^(-target)) hM hCont hPoint
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_B509_full_chi_polynomial_ball_saving_common_precision434_four
    (jQ : ℕ) (target C0 Cf CZ Ck : ℝ)
    (hTarget : 0 < target) (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
        ∀ (rho xi1 xi2 xi3 U T : ℝ)
          (f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)),
          0 < U → T ≤ L^Cf →
          |rho| ≤ L^C0 → |xi1| ≤ L^C0 →
          |xi2| ≤ L^C0 → |xi3| ≤ L^C0 →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L) ≤ (lFine : ℝ) →
          2 ≤ lFine → uFine ≤ 2*lFine →
          (uFine : ℝ) ≤ Real.exp (2*L) →
        ∀ (signed : Bool),
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let N := Finset.Icc 1 ⌊64*Z⌋₊
        let sourceF : DirichletCharacter ℂ (2*(8*k).natAbs) → PrimeSlotCore := fun chi =>
          sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L)
            L band slot delta freq K alpha (2*(8*k).natAbs) chi 0 0
        let original : EuclideanSpace ℝ (Fin 3) → ℂ := fun ζ =>
          ∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
            parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
              parityOriginalHistoricalActualB633FullFourierCofactor434
                L rho xi1 xi2 xi3 U Z k N alpha
                (sourceF chi).residual (2*(8*k).natAbs) chi
                (sourceF chi).lo (sourceF chi).hi signed
                parityOriginalHistoricalDyadicSmoothPsi434 ζ
        ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖ ≤ T} : Set _),
            (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ * original ζ‖ ≤
          (Z*L^(-target))*parityOriginal3DSourceMomentFiniteBudget434 0 f := by
  let Cfreq : ℝ := max C0 (Cf+1)+1
  obtain ⟨J,B,S,hSB,hSave⟩ :=
    parity_eventually_original_actual_B509_source_core_full_chi_fourier_ball_saving_common_precision434_four
      jQ target Cfreq CZ Ck hTarget hCZ hCk
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hSave := hSave beta gamma hbeta hgamma
  filter_upwards [hSave,eventually_ge_atTop (8:ℝ)] with L hSaveL hL
  refine ⟨hSaveL.1,hSaveL.2.1,?_⟩
  intro hFamily Z hZlo hZhi band hBand slot delta freq k hk hkBound
    rho xi1 xi2 xi3 U T f hU hT hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu hub signed
  dsimp only
  have hRho : |rho|≤L^Cfreq := by
    have he : C0 ≤ Cfreq := by dsimp [Cfreq]; linarith [le_max_left C0 (Cf+1)]
    exact hrho.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤L) he)
  have hFrequencies (ζ : EuclideanSpace ℝ (Fin 3)) (hζ : ‖ζ‖≤T) :
      |xi1+2*Real.pi*(ζ 0)|≤L^Cfreq ∧
      |xi2+2*Real.pi*(ζ 1)|≤L^Cfreq ∧
      |xi3+2*Real.pi*(ζ 2)|≤L^Cfreq := by
    exact parity_original_real_3d_all_shifted_poly_ball434
      L C0 Cf xi1 xi2 xi3 T hL hT hxi1 hxi2 hxi3 ζ hζ
  exact hSaveL.2.2 hFamily Z hZlo hZhi band hBand slot delta freq
    k hk hkBound rho xi1 xi2 xi3 U T f hU hRho hFrequencies
    prime lFine uFine a b hFineLow hl hu hub signed
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_Bprime_full_odd_lowfreq_le_integrated_417_plus_two_ghost_common_precision434_four
    (jQ : ℕ) (target C0 Cf CZ Ck : ℝ)
    (hTarget : 0 < target) (hCZ : 0≤CZ) (hCk : 0≤Ck) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 8≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ)≤Z → Z≤Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
        ∀ (rho xi1 xi2 xi3 U E V T : ℝ) (signed : Bool),
          0<U → 0<E → 0<V → 0<T → T≤L^Cf →
          |rho|≤L^C0 → |xi1|≤L^C0 →
          |xi2|≤L^C0 → |xi3|≤L^C0 →
          |((2*k:ℤ):ℝ)|≤Z/128 →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L)≤(lFine:ℝ) →
          2≤lFine → uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)≤2*U) →
        ∀ (buf : ℝ → ℂ) (smoothLo smoothHi : ℝ)
          (hSmooth : ContDiff ℝ ∞ buf)
          (hBufSupport : ∀x:ℝ,buf x≠0 → smoothLo ≤ x ∧ x ≤ smoothHi)
          (H : ℕ),
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let d := sourceOriginalLiteralDepth 20 L
        let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
        let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
        let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
          (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
        let A : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
          L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
          i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
        let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
          L hLw U E (2*V) (8*Z) (8*k) buf smoothLo smoothHi hSmooth hBufSupport
        let sourceTerms : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun m =>
          parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
            d L E V band slot delta (Nat.ceil (6*U*V)) m K k
        let phi : ℕ → (ℕ × (ℕ × ℕ)) → I :=
          parityOriginalHistoricalUngatedSourceToSigma434Four
        ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
            (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
              (∑m0∈K, ∑q∈sourceTerms m0,
                parityOriginalHistoricalDyadicSmoothPsi434
                  ((parityOriginalHistoricalCanonicalZ434Four q.1 m0 q.2.1 q.2.2:ℝ)/Z) *
                alpha m0 * star (alpha q.2.1) *
                A (phi m0 q) *
                parityOriginal3DPhysicalLogFourierPhase434 ζ
                  (parityOriginalHistoricalRealLogTriple434 U Z
                    (phi m0 q).2.2 (phi m0 q).2.1 (phi m0 q).1))‖ ≤
        (Z*L^(-target))*parityOriginal3DSourceMomentFiniteBudget434 0 f +
          2*((L^(2*parityOriginalW1PolylogExponent434)*
            ((Nat.ceil (65*Z):ℕ):ℝ)*
            (1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15)*
          (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)) := by
  obtain ⟨J,B,S,hSB,hFourier⟩ :=
    parity_eventually_original_actual_B509_full_chi_polynomial_ball_saving_common_precision434_four
      jQ target C0 Cf CZ Ck hTarget hCZ hCk
  refine ⟨J,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hFourier := hFourier beta gamma hbeta hgamma
  have hS : 0<S := by
    have hb : 0≤(B:ℝ) := Nat.cast_nonneg B
    linarith
  have hSource :=
    parity_eventually_original_actual_Bprime_all_m_unmasked_ball_le_eq417_plus_two_ghost434_four
      S beta gamma Ck hS hbeta hgamma
  filter_upwards [hFourier,hSource,eventually_ge_atTop (8:ℝ),
    parity_eventually_odd_carrier434_four]
    with L hFourierL hSourceL hL hOddC
  refine ⟨hL,hFourierL.1,hFourierL.2.1,?_⟩
  intro hLw hFamily Z hZlo hZhi band hBand slot delta freq k hk hkBound
    rho xi1 xi2 xi3 U E V T signed hU hE hV hT hTCut
    hrho hxi1 hxi2 hxi3 hkZ
    prime lFine uFine a b hFineLow hl hu hub hDyad
    buf smoothLo smoothHi hSmooth hBufSupport H
  classical
  let K := Finset.Icc a b
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let d := sourceOriginalLiteralDepth 20 L
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
  let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
    (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let A : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf smoothLo smoothHi hSmooth hBufSupport
  let sourceTerms : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun m =>
    parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot delta (Nat.ceil (6*U*V)) m K k
  let phi : ℕ → (ℕ × (ℕ × ℕ)) → I :=
    parityOriginalHistoricalUngatedSourceToSigma434Four
  have hZ : 0<Z := by
    have hLp : 0<L := by linarith
    have hh : 0<Real.exp L*L^(-CZ) :=
      mul_pos (Real.exp_pos L) (Real.rpow_pos_of_pos hLp _)
    exact hh.trans_le hZlo
  have hB := hSourceL.2 hLw prime lFine uFine hl hFineLow K k hk hkBound
    d hOddC band slot delta freq rho xi1 xi2 xi3 U E V Z signed
    hU hE hV hZ hDyad hkZ
    buf smoothLo smoothHi hSmooth hBufSupport H T hT
  have hSave := hFourierL.2.2 hFamily Z hZlo hZhi band hBand slot delta freq
    k hk hkBound rho xi1 xi2 xi3 U T f hU hTCut hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu hub signed
  let Fχ : DirichletCharacter ℂ (2*(8*k).natAbs) → PrimeSlotCore := fun chi =>
    sourceNativePrimeCore 20 d L band slot delta freq K alpha
      (2*(8*k).natAbs) chi 0 0
  let Hχ : DirichletCharacter ℂ (2*(8*k).natAbs) →
      EuclideanSpace ℝ (Fin 3) → ℂ := fun chi ζ =>
    parityOriginalHistoricalActualB633FullFourierCofactor434
      L rho xi1 xi2 xi3 U Z k N alpha (Fχ chi).residual
      (2*(8*k).natAbs) chi (Fχ chi).lo (Fχ chi).hi signed
      parityOriginalHistoricalDyadicSmoothPsi434 ζ
  let c : DirichletCharacter ℂ (2*(8*k).natAbs) → ℂ :=
    fun chi => parityShiftTwoMaskCoefficient434 (8*k).natAbs chi
  have hCont (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) : Continuous (Hχ chi) :=
    parity_original_actual_B633_full_fourier_cofactor_continuous434
      L rho xi1 xi2 xi3 U Z k N alpha (Fχ chi).residual
      (2*(8*k).natAbs) chi (Fχ chi).lo (Fχ chi).hi signed
      parityOriginalHistoricalDyadicSmoothPsi434
  have hSwap := parity_original_full_character_fourier_ball_fubini434
    f T c Hχ hCont
  -- Both inequalities are defined on precisely the same raw K,
  -- sorted source core and complete unrestricted 2|k| character family.
  -- In particular the ghosts are retained at exactly their old source mass.
  dsimp only at hB hSave hSwap ⊢
  calc
    _ ≤ ‖∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
          c chi * (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
            (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ * Hχ chi ζ)‖ +
        2*((L^(2*parityOriginalW1PolylogExponent434)*
            ((Nat.ceil (65*Z):ℕ):ℝ)*
            (1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15)*
          (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)) := by
            convert hB using 1
    _ = ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
          (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
            (∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
              c chi * Hχ chi ζ)‖ +
        2*((L^(2*parityOriginalW1PolylogExponent434)*
            ((Nat.ceil (65*Z):ℕ):ℝ)*
            (1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15)*
          (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)) := by
            rw [hSwap]
    _ ≤ (Z*L^(-target))*parityOriginal3DSourceMomentFiniteBudget434 0 f +
        2*((L^(2*parityOriginalW1PolylogExponent434)*
            ((Nat.ceil (65*Z):ℕ):ℝ)*
            (1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15)*
          (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)) := by
            exact add_le_add_left hSave _
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_Bprime_lowfreq_primary_normalized_two_ghost_quarter_common_precision434_four
    (jQ : ℕ) (D C0 Cf CZ Ck K0 Cbox A R : ℝ)
    (hD : 0<D) (hCZ : 0≤CZ) (hCk : 0≤Ck)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 32≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ)≤Z → Z≤Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
        ∀ (rho xi1 xi2 xi3 U E V T : ℝ) (signed : Bool),
          0<U → 0<E → 0<V → Real.exp L≤4*U*V →
          E=U*L^(-K0) → Z≤24*Cbox*Real.exp L*L^(K0+88) →
          0<T → T≤L^Cf →
          |rho|≤L^C0 → |xi1|≤L^C0 → |xi2|≤L^C0 → |xi3|≤L^C0 →
          |((2*k:ℤ):ℝ)|≤Z/128 →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L)≤(lFine:ℝ) →
          2≤lFine → uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)≤2*U) →
        ∀ (H : ℕ),
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let d := sourceOriginalLiteralDepth 20 L
        let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
        let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
        let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
          (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
        let At : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
          L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
          i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
        let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
          L hLw U E (2*V) (8*Z) (8*k) buf (-Real.log A) (Real.log A) hSmooth hSupport
        let sourceTerms : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun m =>
          parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
            d L E V band slot delta (Nat.ceil (6*U*V)) m K k
        let phi : ℕ → (ℕ × (ℕ × ℕ)) → I :=
          parityOriginalHistoricalUngatedSourceToSigma434Four
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
            (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
              (∑m0∈K, ∑q∈sourceTerms m0,
                parityOriginalHistoricalDyadicSmoothPsi434
                  ((parityOriginalHistoricalCanonicalZ434Four q.1 m0 q.2.1 q.2.2:ℝ)/Z) *
                alpha m0 * star (alpha q.2.1) *
                At (phi m0 q) *
                parityOriginal3DPhysicalLogFourierPhase434 ζ
                  (parityOriginalHistoricalRealLogTriple434 U Z
                    (phi m0 q).2.2 (phi m0 q).2.1 (phi m0 q).1))‖ ≤
        Cmoment*Z*L^(-D) +
          2*((L^(2*parityOriginalW1PolylogExponent434)*
            ((Nat.ceil (65*Z):ℕ):ℝ)*
            (1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15)*
          (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)) := by
  let P : ℕ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower
  let p0 : ℝ := 5*(K0+90)*((P:ℝ)+1)
  have hp0 : 0≤p0 := by
    have hK : 0≤K0+90 := by linarith
    have hp : 0≤(P:ℝ) := Nat.cast_nonneg _
    dsimp [p0]
    positivity
  have hTarget : 0<D+p0 := by linarith
  obtain ⟨J,B,S,hBS,hMain⟩ :=
    parity_eventually_original_actual_Bprime_full_odd_lowfreq_le_integrated_417_plus_two_ghost_common_precision434_four
      jQ (D+p0) C0 Cf CZ Ck hTarget hCZ hCk
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hMain := hMain beta gamma hbeta hgamma
  let BE : ℝ := 2*A*(P.factorial:ℝ)
  let BN : ℝ := 32*A^2*(P.factorial:ℝ)*(2:ℝ)^P+(P.factorial:ℝ)*A
  filter_upwards [hMain,eventually_ge_atTop (32:ℝ),eventually_ge_atTop (6*Cbox),
    eventually_ge_atTop BE,eventually_ge_atTop BN,eventually_ge_atTop (48*Cbox)]
    with L hMainL h32 hC hBE hBN hC8
  refine ⟨h32,hC,hMainL.2.1,hMainL.2.2.1,?_⟩
  intro hLw hFamily Z hZlo hZhi band hBand slot delta freq k hk hkBound
    rho xi1 xi2 xi3 U E V T signed hU hEpos hV hUV hE hZupper
    hT hTCut hrho hxi1 hxi2 hxi3 hkZ
    prime lFine uFine a b hFineLow hl hu hub hDyad H
  classical
  let K := Finset.Icc a b
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let d := sourceOriginalLiteralDepth 20 L
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
  let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
    (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let At : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf (-Real.log A) (Real.log A) hSmooth hSupport
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let sourceTerms : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun m =>
    parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot delta (Nat.ceil (6*U*V)) m K k
  let phi : ℕ → (ℕ × (ℕ × ℕ)) → I :=
    parityOriginalHistoricalUngatedSourceToSigma434Four
  have hZ0 : 0≤Z := by
    have hh : 0<Real.exp L*L^(-CZ) :=
      mul_pos (Real.exp_pos L) (Real.rpow_pos_of_pos (by linarith : 0<L) _)
    exact (hh.trans_le hZlo).le
  have hMoment := parity_original_actual_capfree_Bprime_M0_uniform_polylog_quarter434
    L U E (2*V) (8*Z) K0 (8*Cbox) A hLw hK0 (8*k) (mul_ne_zero (by norm_num) hk)
    hU (by linarith) (by linarith [mul_pos hU hV]) hE (by linarith)
    (by linarith : 0≤8*Cbox) (by linarith) (by linarith) hA buf hSmooth hSupport
    (by simpa only [Nat.zero_add] using hBE)
    (by simpa only [Nat.zero_add] using hBN) R hR hCube
  have hAbsorb := parity_original_actual_capfree_Bprime_primary_inverse_log_from_M0434
    L Z D K0 Cmoment (parityOriginal3DSourceMomentFiniteBudget434 0 f)
    hLw hZ0 hMoment
  have hOld := hMainL.2.2.2 hLw hFamily Z hZlo hZhi band hBand slot delta freq
    k hk hkBound rho xi1 xi2 xi3 U E V T signed hU hEpos hV hT hTCut
    hrho hxi1 hxi2 hxi3 hkZ
    prime lFine uFine a b hFineLow hl hu hub hDyad
    buf (-Real.log A) (Real.log A) hSmooth hSupport H
  dsimp only at hOld hAbsorb ⊢
  exact hOld.trans (add_le_add_left hAbsorb _)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Two-ghost tail for the 4u+1 shift. The ghost mass is still
counted at the plain height Z (z ranges up to 64Z), while the smooth
cutoff is the one at (2V,8Z,8k); its first moment is bounded by the
same polynomial estimate applied at (U,E,2V,8Z,8k,8Cbox). -/
theorem parity_eventually_original_Bprime_two_ghost_scaled_tail_quarter_canonical434_four
    (CZ Ck : ℝ) (hCZ : 0≤CZ) :
    ∀ᶠ L : ℝ in atTop, 32≤L ∧
      ∀ (hLw : 8≤L) (Z : ℝ), Real.exp L*L^(-CZ)≤Z → Z≤Real.exp L*L^CZ →
      ∀ k : ℤ, k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (D U E V K0 Cbox A : ℝ), 0≤D → 0≤K0 →
        0<U → 0<V → Real.exp L≤4*U*V → E=U*L^(-K0) →
        0≤Cbox → 48*Cbox≤L →
        Z≤24*Cbox*Real.exp L*L^(K0+88) → 0<A →
      ∀ (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
        (hSupport : ∀ (s : ℝ), buf s ≠ 0 → (-(Real.log A) ≤ s ∧ s ≤ Real.log A)),
        2*A*((1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower).factorial:ℝ)≤L →
        32*A^2*((1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower).factorial:ℝ)*
          (2:ℝ)^(1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower)+
          ((1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower).factorial:ℝ)*A≤L →
      ∀ R : ℝ, 1≤R →
        (∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) →
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf
          (-Real.log A) (Real.log A) hSmooth hSupport
      let Y := Nat.ceil (65*Z)
      let X : ℝ := (5*(K0+90))*
        (((1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower:ℕ):ℝ)+1)
      let T : ℝ := L^(X+D)
      let C1 : ℝ := parityOriginalHistoricalActual3DFourierMomentFixedK434
        A R buf hSmooth hSupport 1
      (L^(2*parityOriginalW1PolylogExponent434)*(Y:ℝ)*
        (1+Real.log (Y:ℝ))^15)*
        (parityOriginal3DSourceMomentFiniteBudget434 1 f/T) ≤
      66*Z*C1*L^(2*parityOriginalW1PolylogExponent434+30-D) := by
  filter_upwards [parity_eventually_original_Bprime_two_ghost_mass_normalized434
    CZ Ck hCZ,eventually_ge_atTop (32:ℝ)] with L hMass h32
  refine ⟨h32,?_⟩
  intro hLw Z hZlo hZhi k hk hkBound D U E V K0 Cbox A hD hK0 hU hV hUV hE
    hCbox hLargeC hZupper hA buf hSmooth hSupport hLargeE hLargeN
    R hR hCubeR
  have hLp : 0<L := by linarith [hMass.1]
  have hZ := (hMass.2 Z hZlo hZhi k hkBound).1
  have hZp : 0<Z := by linarith
  have hPoly := parity_original_Bprime_capfree_ghost_polynomial_T_any_precision_quarter_canonical434
    D L U E (2*V) (8*Z) K0 (8*Cbox) A (8*k) h32 hK0 hU (by linarith)
    (by linarith [mul_pos hU hV]) hE (mul_ne_zero (by norm_num) hk) (by linarith)
    (by linarith) (by linarith) (by linarith) hA buf hSmooth hSupport hLargeE hLargeN
    R hR hCubeR hD
  dsimp only at hPoly
  have hY8 : (1:ℝ) ≤ ((Nat.ceil (65*(8*Z)):ℕ):ℝ) := by
    have h1 : 65*(8*Z) ≤ ((Nat.ceil (65*(8*Z)):ℕ):ℝ) := Nat.le_ceil _
    linarith
  have hLog8 : 0 ≤ Real.log ((Nat.ceil (65*(8*Z)):ℕ):ℝ) := Real.log_nonneg hY8
  have hP8 : 0 < L^(2*parityOriginalW1PolylogExponent434)*
      ((Nat.ceil (65*(8*Z)):ℕ):ℝ)*(1+Real.log ((Nat.ceil (65*(8*Z)):ℕ):ℝ))^15 :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hLp _) (by linarith))
      (pow_pos (by linarith) 15)
  have hCore := le_of_mul_le_mul_left hPoly hP8
  let C1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  have hC1 : 0≤C1 :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 1 hR
  have hDfactor : 0≤C1*L^(-D) :=
    mul_nonneg hC1 (Real.rpow_nonneg hLp.le _)
  have hMassZ := hMass.2 Z hZlo hZhi k hkBound
  have hBound := hMassZ.2.2.2.2
  have hPnonneg : 0≤L^(2*parityOriginalW1PolylogExponent434)*
      ((Nat.ceil (65*Z):ℕ):ℝ)*(1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hLp.le _) (Nat.cast_nonneg _))
      (pow_nonneg hMassZ.2.2.1 15)
  have hMul := mul_le_mul_of_nonneg_right hBound hDfactor
  have hPower :
      L^(2*parityOriginalW1PolylogExponent434+30)*L^(-D) =
      L^(2*parityOriginalW1PolylogExponent434+30-D) := by
    rw [←Real.rpow_add hLp]
    congr 1
  have hAlgebra :
      (66*Z*L^(2*parityOriginalW1PolylogExponent434+30))*(C1*L^(-D)) =
      66*Z*C1*L^(2*parityOriginalW1PolylogExponent434+30-D) := by
    calc
      _ = (66*Z*C1)*
          (L^(2*parityOriginalW1PolylogExponent434+30)*L^(-D)) := by ring
      _ = _ := by rw [hPower]
  dsimp only
  exact (mul_le_mul_of_nonneg_left hCore hPnonneg).trans (hMul.trans_eq hAlgebra)
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_Bprime_full_odd_fixed_KZ_any_log_saving_quarter_common_precision434_four
    (jQ : ℕ) (D C0 Cf CZ Ck K0 Cbox A R : ℝ)
    (hD : 0<D)
    (hCf : Cf = (5*(K0+90))*
      ((((1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower:ℕ):ℝ)+1)) +
      (D+2*parityOriginalW1PolylogExponent434+30))
    (hCZ : 0≤CZ) (hCk : 0≤Ck)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 32≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (Z : ℝ), Real.exp L*L^(-CZ)≤Z → Z≤Real.exp L*L^CZ →
        ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
        ∀ (rho xi1 xi2 xi3 U E V T : ℝ) (signed : Bool),
          0<U → 0<E → 0<V → Real.exp L≤4*U*V →
          E=U*L^(-K0) → Z≤24*Cbox*Real.exp L*L^(K0+88) →
          T=L^Cf →
          |rho|≤L^C0 → |xi1|≤L^C0 → |xi2|≤L^C0 → |xi3|≤L^C0 →
          |((2*k:ℤ):ℝ)|≤Z/128 →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L)≤(lFine:ℝ) →
          2≤lFine → uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)≤2*U) →
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let d := sourceOriginalLiteralDepth 20 L
        let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
        let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
        let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
          (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
        let At : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
          L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
          i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
        let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
          L hLw U E (2*V) (8*Z) (8*k) buf (-Real.log A) (Real.log A) hSmooth hSupport
        let sourceTerms : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun m =>
          parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
            d L E V band slot delta (Nat.ceil (6*U*V)) m K k
        let phi : ℕ → (ℕ × (ℕ × ℕ)) → I :=
          parityOriginalHistoricalUngatedSourceToSigma434Four
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let Cmoment1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
            (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
              (∑m0∈K, ∑q∈sourceTerms m0,
                parityOriginalHistoricalDyadicSmoothPsi434
                  ((parityOriginalHistoricalCanonicalZ434Four q.1 m0 q.2.1 q.2.2:ℝ)/Z) *
                alpha m0 * star (alpha q.2.1) *
                At (phi m0 q) *
                parityOriginal3DPhysicalLogFourierPhase434 ζ
                  (parityOriginalHistoricalRealLogTriple434 U Z
                    (phi m0 q).2.2 (phi m0 q).2.1 (phi m0 q).1))‖ ≤
        (Cmoment+132*Cmoment1)*Z*L^(-D) := by
  let P : ℕ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower
  let X : ℝ := (5*(K0+90))*(((1+P:ℕ):ℝ)+1)
  let Dghost : ℝ := D+2*parityOriginalW1PolylogExponent434+30
  have hCW : 0≤parityOriginalW1PolylogExponent434 :=
    parity_original_actual_W1_polylog_exponent_nonneg434
  have hDghost : 0≤Dghost := by dsimp [Dghost]; linarith
  have hCfX : Cf = X+Dghost := by simpa only [X,Dghost] using hCf
  obtain ⟨J,B,S,hBS,hMain⟩ :=
    parity_eventually_original_actual_Bprime_lowfreq_primary_normalized_two_ghost_quarter_common_precision434_four
      jQ D C0 Cf CZ Ck K0 Cbox A R
      hD hCZ hCk hK0 hCbox hA hR
      buf hSmooth hSupport hCube
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hMain := hMain beta gamma hbeta hgamma
  have hGhost := parity_eventually_original_Bprime_two_ghost_scaled_tail_quarter_canonical434_four
    CZ Ck hCZ
  let J1 : ℕ := 1+P
  let BE1 : ℝ := 2*A*(J1.factorial:ℝ)
  let BN1 : ℝ := 32*A^2*(J1.factorial:ℝ)*(2:ℝ)^J1+(J1.factorial:ℝ)*A
  filter_upwards [hMain,hGhost,eventually_ge_atTop BE1,
    eventually_ge_atTop BN1,eventually_ge_atTop (48*Cbox)] with L hMainL hGhostL hBE1 hBN1 hC8
  refine ⟨hMainL.1,hMainL.2.1,hMainL.2.2.1,hMainL.2.2.2.1,?_⟩
  intro hLw hFamily Z hZlo hZhi band hBand slot delta freq k hk hkBound
    rho xi1 xi2 xi3 U E V T signed hU hEpos hV hUV hE hZupper
    hTscale hrho hxi1 hxi2 hxi3 hkZ
    prime lFine uFine a b hFineLow hl hu hub hDyad
  classical
  let K := Finset.Icc a b
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let d := sourceOriginalLiteralDepth 20 L
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
  let F0 := sourceNativePrimeCore 20 d L band slot delta freq K alpha
    (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let At : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf (-Real.log A) (Real.log A) hSmooth hSupport
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cmoment1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  let sourceTerms : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun m =>
    parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot delta (Nat.ceil (6*U*V)) m K k
  let phi : ℕ → (ℕ × (ℕ × ℕ)) → I :=
    parityOriginalHistoricalUngatedSourceToSigma434Four
  have hLpos : 0<L := by linarith
  have hTpos : 0<T := by
    rw [hTscale]
    exact Real.rpow_pos_of_pos hLpos _
  have hTCut : T≤L^Cf := by rw [hTscale]
  have hTghost : T=L^(X+Dghost) := by rw [hTscale,hCfX]
  have hGhostBound := hGhostL.2 hLw Z hZlo hZhi k hk hkBound
    Dghost U E V K0 Cbox A hDghost hK0 hU hV hUV hE
    (by linarith : 0≤Cbox) hC8 hZupper hA
    buf hSmooth hSupport
    (by simpa only [J1] using hBE1)
    (by simpa only [J1] using hBN1)
    R hR hCube
  let Err : ℝ :=
    (L^(2*parityOriginalW1PolylogExponent434)*
      ((Nat.ceil (65*Z):ℕ):ℝ)*
      (1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15)*
      (parityOriginal3DSourceMomentFiniteBudget434 1 f/T)
  have hErr : Err≤66*Z*Cmoment1*
      L^(2*parityOriginalW1PolylogExponent434+30-Dghost) := by
    dsimp only [Err]
    rw [hTghost]
    convert hGhostBound using 1
  have hTwoGhost : 2*Err≤132*Z*Cmoment1*L^(-D) :=
    parity_original_actual_two_ghost_precision_algebra434
      L Z D Cmoment1 Err hLw (by simpa only [Dghost] using hErr)
  have hMainBound := hMainL.2.2.2.2 hLw hFamily Z hZlo hZhi band hBand
    slot delta freq k hk hkBound rho xi1 xi2 xi3 U E V T signed
    hU hEpos hV hUV hE hZupper hTpos hTCut
    hrho hxi1 hxi2 hxi3 hkZ
    prime lFine uFine a b hFineLow hl hu hub hDyad 1
  dsimp only at hMainBound hTwoGhost ⊢
  calc
    _ ≤ Cmoment*Z*L^(-D)+2*Err := by
      simpa only [Err,pow_one] using hMainBound
    _ ≤ Cmoment*Z*L^(-D)+132*Z*Cmoment1*L^(-D) :=
      add_le_add_right hTwoGhost _
    _ = (Cmoment+132*Cmoment1)*Z*L^(-D) := by ring
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_Bprime_fine_smooth_psi_neighbor_kZ_norm_quarter_common_precision434_four
    (jQ : ℕ) (D C0 Cf CZ Ck K0 Cbox A R : ℝ)
    (hD : 0<D)
    (hCf : Cf = (5*(K0+90))*
      ((((1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower:ℕ):ℝ)+1)) +
      (D+2*parityOriginalW1PolylogExponent434+30))
    (hCZ : 0≤CZ) (hCk : 0≤Ck)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 32≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (rho xi1 xi2 xi3 U E V T : ℝ) (signed : Bool),
          0<U → 0<E → 0<V → Real.exp L≤4*U*V → E=U*L^(-K0) →
          T=L^Cf →
          |rho|≤L^C0 → |xi1|≤L^C0 → |xi2|≤L^C0 → |xi3|≤L^C0 →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L)≤(lFine:ℝ) →
          2≤lFine → uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)≤2*U) →
        ∀ (KS : Finset ℤ) (N Y : ℕ) (ZS : Finset ℕ),
          (∀k∈KS, k≠0 ∧ k.natAbs≤N ∧ (k.natAbs:ℝ)≤L^Ck) →
          (∀z∈ZS, 0<z ∧ z≤Y) →
          (∀Z∈parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS,
            Real.exp L*L^(-CZ)≤(Z:ℝ) ∧
            (Z:ℝ)≤Real.exp L*L^CZ ∧
            (Z:ℝ)≤24*Cbox*Real.exp L*L^(K0+88)) →
          (∀k∈KS,∀Z∈parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS,
            |((2*k:ℤ):ℝ)|≤(Z:ℝ)/128) →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let Cmoment1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        ‖∑k∈KS,∑Z∈parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS,
          parityOriginalActualBprimeFineLowfreqSignal434Four
            d L U E V hLw (Z:ℝ) k band slot delta freq K alpha
            rho xi1 xi2 xi3 T signed buf A hSmooth hSupport‖ ≤
          (((2*N+1:ℕ):ℝ)*((2*(Nat.log 2 Y+1):ℕ):ℝ))*
            (Cmoment+132*Cmoment1)*(Y:ℝ)*L^(-D) := by
  obtain ⟨J,B,S,hBS,hLocal⟩ :=
    parity_eventually_original_actual_Bprime_full_odd_fixed_KZ_any_log_saving_quarter_common_precision434_four
      jQ D C0 Cf CZ Ck K0 Cbox A R
      hD hCf hCZ hCk hK0 hCbox hA hR
      buf hSmooth hSupport hCube
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hLocal := hLocal beta gamma hbeta hgamma
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cmoment1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  have hC0 : 0≤Cmoment :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 0 hR
  have hC1 : 0≤Cmoment1 :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 1 hR
  have hC : 0≤Cmoment+132*Cmoment1 := by linarith
  filter_upwards [hLocal] with L hL
  refine ⟨hL.1,hL.2.1,hL.2.2.1,hL.2.2.2.1,?_⟩
  intro hLw hFamily band hBand slot delta freq rho xi1 xi2 xi3
    U E V T signed hU hEpos hV hUV hEscale hT hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu huExp hDyad
    KS N Y ZS hKS hZS hZwindow hkZwindow
  classical
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let alpha := restrictSequence K
    (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let F : ℤ → ℕ → ℂ := fun k Z =>
    parityOriginalActualBprimeFineLowfreqSignal434Four
      d L U E V hLw (Z:ℝ) k band slot delta freq K alpha
      rho xi1 xi2 xi3 T signed buf A hSmooth hSupport
  have hKBound : ∀k∈KS,k.natAbs≤N := by
    intro k hk
    exact (hKS k hk).2.1
  have hZBound : ∀z∈ZS,z≤Y := by
    intro z hz
    exact (hZS z hz).2
  have hZPositive : ∀z∈ZS,0<z := by
    intro z hz
    exact (hZS z hz).1
  have hPosL : 0<L := by linarith
  have hCell : ∀k∈KS,∀Z∈parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS,
      ‖F k Z‖≤(Cmoment+132*Cmoment1)*(Z:ℝ)*L^(-D) := by
    intro k hk Z hz
    have hkk := hKS k hk
    have hzz := hZwindow Z hz
    have hkz := hkZwindow k hk Z hz
    have hOne := hL.2.2.2.2 hLw hFamily (Z:ℝ) hzz.1 hzz.2.1
      band hBand slot delta freq k hkk.1 hkk.2.2
      rho xi1 xi2 xi3 U E V T signed
      hU hEpos hV hUV hEscale hzz.2.2 hT
      hrho hxi1 hxi2 hxi3 hkz
      prime lFine uFine a b hFineLow hl hu huExp hDyad
    dsimp only at hOne ⊢
    change ‖F k Z‖ ≤ (Cmoment+132*Cmoment1)*(Z:ℝ)*L^(-D)
    simpa only [F,parityOriginalActualBprimeFineLowfreqSignal434Four] using hOne
  have hSum :=
    parity_original_actual_signed_k_smooth_psi_neighbor_global_norm_bound434
      L D (Cmoment+132*Cmoment1) hPosL hC KS N hKBound ZS Y hZBound
      hZPositive F hCell
  simpa only [F,d,K,alpha,Cmoment,Cmoment1] using hSum
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_Bprime_fine_smooth_psi_neighbor_kZ_any_log_quarter_common_precision434_four
    (jQ : ℕ) (Agoal D C0 Cf CZ Ck K0 Cbox A R : ℝ)
    (hD : 0<D) (hPrecision : Agoal+Ck+K0+90≤D)
    (hCf : Cf = (5*(K0+90))*
      ((((1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower:ℕ):ℝ)+1)) +
      (D+2*parityOriginalW1PolylogExponent434+30))
    (hCZ : 0≤CZ) (hCk : 0≤Ck)
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 32≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (rho xi1 xi2 xi3 U E V T : ℝ) (signed : Bool),
          0<U → 0<E → 0<V → Real.exp L≤4*U*V → E=U*L^(-K0) →
          T=L^Cf →
          |rho|≤L^C0 → |xi1|≤L^C0 → |xi2|≤L^C0 → |xi3|≤L^C0 →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L)≤(lFine:ℝ) →
          2≤lFine → uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)≤2*U) →
        ∀ (KS : Finset ℤ) (N Y : ℕ) (ZS : Finset ℕ),
          (∀k∈KS, k≠0 ∧ k.natAbs≤N ∧ (k.natAbs:ℝ)≤L^Ck) →
          (∀z∈ZS, 0<z ∧ z≤Y) →
          (∀Z∈parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS,
            Real.exp L*L^(-CZ)≤(Z:ℝ) ∧
            (Z:ℝ)≤Real.exp L*L^CZ ∧
            (Z:ℝ)≤24*Cbox*Real.exp L*L^(K0+88)) →
          (∀k∈KS,∀Z∈parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS,
            |((2*k:ℤ):ℝ)|≤(Z:ℝ)/128) →
          N≤Nat.ceil (L^Ck) →
          (Y:ℝ)≤25*Cbox*Real.exp L*L^(K0+88) →
          1≤Y → Real.log (Y:ℝ)≤2*L →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let Cmoment1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        ‖∑k∈KS,∑Z∈parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS,
          parityOriginalActualBprimeFineLowfreqSignal434Four
            d L U E V hLw (Z:ℝ) k band slot delta freq K alpha
            rho xi1 xi2 xi3 T signed buf A hSmooth hSupport‖ ≤
          (250*Cbox*(1+2/Real.log 2)*(Cmoment+132*Cmoment1))*
            Real.exp L*L^(-Agoal) := by
  obtain ⟨J,B,S,hBS,hGlobal⟩ :=
    parity_eventually_original_actual_Bprime_fine_smooth_psi_neighbor_kZ_norm_quarter_common_precision434_four
      jQ D C0 Cf CZ Ck K0 Cbox A R
      hD hCf hCZ hCk hK0 hCbox hA hR
      buf hSmooth hSupport hCube
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hGlobal := hGlobal beta gamma hbeta hgamma
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cmoment1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  have hC0 : 0≤Cmoment :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 0 hR
  have hC1 : 0≤Cmoment1 :=
    parity_original_historical_3d_fourier_fixed_moment_K_nonneg434
      A R buf hSmooth hSupport 1 hR
  have hC : 0≤Cmoment+132*Cmoment1 := by linarith
  filter_upwards [hGlobal] with L hL
  refine ⟨hL.1,hL.2.1,hL.2.2.1,hL.2.2.2.1,?_⟩
  intro hLw hFamily band hBand slot delta freq rho xi1 xi2 xi3
    U E V T signed hU hEpos hV hUV hEscale hT hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu huExp hDyad
    KS N Y ZS hKS hZS hZwindow hkZwindow hN hY hYpos hLogY
  have hBound := hL.2.2.2.2 hLw hFamily band hBand slot delta freq
    rho xi1 xi2 xi3 U E V T signed hU hEpos hV hUV hEscale
    hT hrho hxi1 hxi2 hxi3 prime lFine uFine a b
    hFineLow hl hu huExp hDyad KS N Y ZS hKS hZS hZwindow hkZwindow
  have hNumeric := parity_original_actual_kZ_counted_loss_absorbed434
    L Agoal D (Cmoment+132*Cmoment1) Ck K0 Cbox N Y
    (by linarith : 1≤L) hC hCk hK0 hCbox hN hY hYpos hLogY hPrecision
  let Q : ℝ := (((2*N+1:ℕ):ℝ)*((Nat.log 2 Y+1:ℕ):ℝ))*
     (Cmoment+132*Cmoment1)*(Y:ℝ)*L^(-D)
  have hTwice :
      (((2*N+1:ℕ):ℝ)*((2*(Nat.log 2 Y+1):ℕ):ℝ))*
        (Cmoment+132*Cmoment1)*(Y:ℝ)*L^(-D) = 2*Q := by
    dsimp [Q]; push_cast; ring
  have hTwiceBound :
      2*Q ≤ (250*Cbox*(1+2/Real.log 2)*(Cmoment+132*Cmoment1))*
        Real.exp L*L^(-Agoal) := by
    calc
      2*Q ≤ 2*((125*Cbox*(1+2/Real.log 2)*
          (Cmoment+132*Cmoment1))*Real.exp L*L^(-Agoal)) :=
        mul_le_mul_of_nonneg_left hNumeric (by norm_num)
      _ = _ := by ring
  dsimp only at hBound ⊢
  exact hBound.trans (hTwice ▸ hTwiceBound)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_Bprime_true_physical_kZ_any_log_quarter_common_precision434_four
    (jQ : ℕ) (Agoal D C0 Cf K0 Cbox A R : ℝ)
    (hD : 0<D) (hPrecision : Agoal+(K0+89)+K0+90≤D)
    (hCf : Cf = (5*(K0+90))*
      ((((1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower:ℕ):ℝ)+1)) +
      (D+2*parityOriginalW1PolylogExponent434+30))
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 128≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (rho xi1 xi2 xi3 U E V T : ℝ) (signed : Bool),
          0<U → 0<E → 0<V → Real.exp L≤4*U*V → E=U*L^(-K0) →
          T=L^Cf →
          |rho|≤L^C0 → |xi1|≤L^C0 → |xi2|≤L^C0 → |xi3|≤L^C0 →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L)≤(lFine:ℝ) →
          2≤lFine → uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
        U*V≤Cbox*Real.exp L →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let Ybox := Nat.ceil (6*U*V)
        let KS := parityOriginalHistoricalFullOddSmoothedKUnion434Four
          d L E V hLw band slot delta Ybox K
        let ZS := parityOriginalHistoricalFullOddOriginalZUnion434Four
          d L E V hLw band slot delta Ybox K
        let Y := parityOriginalActualTrueSmoothPhysicalZCap434 L K0 Cbox
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let Cmoment1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        ‖∑k∈KS,∑Z∈parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS,
          parityOriginalActualBprimeFineLowfreqSignal434Four
            d L U E V hLw (Z:ℝ) k band slot delta freq K alpha
            rho xi1 xi2 xi3 T signed buf A hSmooth hSupport‖ ≤
          (250*Cbox*(1+2/Real.log 2)*(Cmoment+132*Cmoment1))*
            Real.exp L*L^(-Agoal) := by
  obtain ⟨J,B,S,hBS,hMain⟩ :=
    parity_eventually_original_actual_Bprime_fine_smooth_psi_neighbor_kZ_any_log_quarter_common_precision434_four
      jQ Agoal D C0 Cf (K0+90) (K0+89) K0 Cbox A R
      hD hPrecision hCf (by linarith) (by linarith)
      hK0 hCbox hA hR buf hSmooth hSupport hCube
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hMain := hMain beta gamma hbeta hgamma
  have hSource := parity_eventually_original_actual_full_odd_smooth_source_kZ_inputs_quarter434_four
    K0 Cbox hK0 hCbox
  filter_upwards [hMain,hSource] with L hMainL hSourceL
  rcases hMainL with ⟨hL8,hL6,hFamily,hReserved,hMainRest⟩
  rcases hSourceL with ⟨hL32,hLarge,hYpos,hYhi,hYlog,hSourceRest⟩
  refine ⟨hL32,hL6,hFamily,hReserved,?_⟩
  intro hLw hFamily0 band hBand slot delta freq rho xi1 xi2 xi3
    U E V T signed hU hEpos hV hUV hEscale hT hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu huExp hDyadStrict hUVhi
  classical
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let Ybox := Nat.ceil (6*U*V)
  let KS := parityOriginalHistoricalFullOddSmoothedKUnion434Four
    d L E V hLw band slot delta Ybox K
  let ZS := parityOriginalHistoricalFullOddOriginalZUnion434Four
    d L E V hLw band slot delta Ybox K
  let Y := parityOriginalActualTrueSmoothPhysicalZCap434 L K0 Cbox
  let N := Nat.ceil (L^(K0+89))
  have hDyad : ∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)≤2*U := by
    intro m hm
    obtain ⟨hl,hr⟩ := hDyadStrict m hm
    exact ⟨hl,hr.le⟩
  have hGeo := hSourceRest d band slot delta hLw U V E
    hU hV hUV hUVhi hEscale K hDyadStrict
  dsimp only at hGeo
  rcases hGeo with ⟨hKS,hZS,hZwindow,hShift⟩
  have hMainBound := hMainRest hLw hFamily0 band hBand slot delta freq
    rho xi1 xi2 xi3 U E V T signed
    hU hEpos hV hUV hEscale hT hrho hxi1 hxi2 hxi3
    prime lFine uFine a b hFineLow hl hu huExp hDyad
    KS N Y ZS hKS hZS hZwindow hShift (le_refl N)
    hYhi hYpos hYlog
  dsimp only at hMainBound ⊢
  exact hMainBound
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- The same original source expression, with common fine precision chosen first. -/
theorem parity_eventually_original_actual_true_full_psi_physical_ball_any_log_quarter_common_precision434_four
    (jQ : ℕ) (Agoal D C0 Cf K0 Cbox A R : ℝ)
    (hD : 0<D) (hPrecision : Agoal+(K0+89)+K0+90≤D)
    (hCf : Cf = (5*(K0+90))*
      ((((1+(volume : Measure (EuclideanSpace ℝ (Fin 3))).integrablePower:ℕ):ℝ)+1)) +
      (D+2*parityOriginalW1PolylogExponent434+30))
    (hK0 : 0≤K0) (hCbox : 1≤Cbox) (hA : 0<A) (hR : 1≤R)
    (buf : ℝ → ℂ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A)
    (hCube : ∀t∈parityOriginalHistoricalEuclideanFixedLogCube434 A,‖t‖≤R) :
    ∃ J B : ℕ, ∃ S : ℝ, 2*((B:ℝ)+1)+3<S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
      ∀ᶠ L : ℝ in atTop, 128≤L ∧ 6*Cbox≤L ∧
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ∀ (hLw : 8≤L)
          (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
          (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
        ∀ (slot : Fin 20)
          (delta : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
          (freq : Fin (sourceOrderedLabels 20
            (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
          (rho U E V T : ℝ) (signed : Bool),
          0<U → 0<E → 0<V → Real.exp L≤4*U*V → E=U*L^(-K0) →
          T=L^Cf →
          |rho|≤L^C0 →
        ∀ (prime : Bool) (lFine uFine a b : ℕ),
          Real.exp (beta*L)≤(lFine:ℝ) →
          2≤lFine → uFine≤2*lFine → (uFine:ℝ)≤Real.exp (2*L) →
          (∀m∈Finset.Icc a b,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
        U*V≤Cbox*Real.exp L →
        let d := sourceOriginalLiteralDepth 20 L
        let K := Finset.Icc a b
        let Ybox := Nat.ceil (6*U*V)
        let KS := parityOriginalHistoricalFullOddSmoothedKUnion434Four
          d L E V hLw band slot delta Ybox K
        let ZS := parityOriginalHistoricalFullOddOriginalZUnion434Four
          d L E V hLw band slot delta Ybox K
        let Y := parityOriginalActualTrueSmoothPhysicalZCap434 L K0 Cbox
        let alpha := restrictSequence K
          (b629ActualFineAlpha434 prime L S gamma lFine uFine)
        let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 0
        let Cmoment1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
          A R buf hSmooth hSupport 1
        ‖parityOriginalActualTruePsiGlobalPhysicalBall434Four
          d L U E V hLw band slot delta freq rho alpha signed Ybox K KS
          (parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS)
          buf (-Real.log A) (Real.log A) T hSmooth hSupport‖ ≤
          (250*Cbox*(1+2/Real.log 2)*(Cmoment+132*Cmoment1))*
            Real.exp L*L^(-Agoal) := by
  obtain ⟨J,B,S,hBS,hMain⟩ :=
    parity_eventually_original_actual_Bprime_true_physical_kZ_any_log_quarter_common_precision434_four
      jQ Agoal D C0 Cf K0 Cbox A R
      hD hPrecision hCf hK0 hCbox hA hR
      buf hSmooth hSupport hCube
  refine ⟨J,B,S,hBS,?_⟩
  intro beta gamma hbeta hgamma
  have hMain := hMain beta gamma hbeta hgamma
  have hSpos : 0<S := by linarith
  have hEq := parity_eventually_original_actual_fine_full_psi_global_ball_eq_Bprime434_four
    S beta gamma (K0+89) hSpos hbeta hgamma
  have hSource := parity_eventually_original_actual_full_odd_smooth_source_kZ_inputs_quarter434_four
    K0 Cbox hK0 hCbox
  filter_upwards [hMain,hEq,hSource] with L hMainL hEqL hSourceL
  rcases hMainL with ⟨hL32,hL6,hFamily,hReserved,hMainRest⟩
  rcases hSourceL with ⟨hLcap,hLarge,hYpos,hYhi,hYlog,hSourceRest⟩
  refine ⟨hLcap,hL6,hFamily,hReserved,?_⟩
  intro hLw hFamily0 band hBand slot delta freq rho U E V T signed
    hU hEpos hV hUV hEscale hT hrho
    prime lFine uFine a b hFineLow hl hu huExp hDyadStrict hUVhi
  classical
  let d := sourceOriginalLiteralDepth 20 L
  let K := Finset.Icc a b
  let Ybox := Nat.ceil (6*U*V)
  let KS := parityOriginalHistoricalFullOddSmoothedKUnion434Four
    d L E V hLw band slot delta Ybox K
  let ZS := parityOriginalHistoricalFullOddOriginalZUnion434Four
    d L E V hLw band slot delta Ybox K
  let ZSmooth := parityOriginalActualSmoothPsiNeighborZEnvelope434 ZS
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma lFine uFine)
  let Cmoment := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 0
  let Cmoment1 := parityOriginalHistoricalActual3DFourierMomentFixedK434
    A R buf hSmooth hSupport 1
  have hGeo := hSourceRest d band slot delta hLw U V E
    hU hV hUV hUVhi hEscale K hDyadStrict
  dsimp only at hGeo
  rcases hGeo with ⟨hKS,hZS,hZwin,hShift⟩
  have hKS0 : ∀k∈KS,k≠0 ∧ (k.natAbs:ℝ)≤L^(K0+89) := by
    intro k hk
    exact ⟨(hKS k hk).1,(hKS k hk).2.2⟩
  have hFull := hEqL.2 hLw prime lFine uFine hl hFineLow K KS hKS0 ZSmooth
    d band slot delta freq U E V T rho A signed buf hSmooth hSupport
  have hZero : |(0:ℝ)|≤L^C0 := by
    simp only [abs_zero]
    exact (Real.rpow_pos_of_pos (by linarith : 0<L) _).le
  have hOld := hMainRest hLw hFamily0 band hBand slot delta freq
    rho 0 0 0 U E V T signed hU hEpos hV hUV hEscale hT
    hrho hZero hZero hZero
    prime lFine uFine a b hFineLow hl hu huExp hDyadStrict hUVhi
  dsimp only at hFull hOld ⊢
  rw [hFull]
  exact hOld
end Green64Analytic.Parity
end
end
