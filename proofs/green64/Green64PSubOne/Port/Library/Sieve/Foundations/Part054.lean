module

public import Green64.Library.Sieve.Foundations.Part054
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part053

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part054` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve
open Green64Analytic.SmallB
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
/-- The precise negative-parity initial-presieve main coefficient: the
actual singular series and the full explicit truncation loss are retained.
The auxiliary distribution level 1/2-kappa is admissible; it need not equal
the manuscript's larger fixed theta=1/2-kappa/2. -/
theorem parity_original_negative_presieve_singular_lower434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (hInterior : ∃ t : ℝ,1<t ∧ t<2 ∧ 0<Psi t)
    (beta kappa eps : ℝ) (hBeta : 0<beta) (hSmall : beta≤1/1000)
    (hKappa : 0<kappa) (hKappaUpper : kappa<1/50) (hEps : 0<eps) :
    ∀ᶠ L : ℝ in atTop,
      (singularSeries*Real.exp (-Real.eulerMascheroniConstant)/beta*
        (1-parityOriginalPresieveRho434 (sourceDepth beta)*
          Real.exp (parityOriginalPresieveRho434 (sourceDepth beta)))-eps)*
          localizedMass Psi (-1) L/L ≤
        parityOriginalRoughMass434Four Psi (-1) beta L := by
  let c := singularSeries*Real.exp (-Real.eulerMascheroniConstant)/beta
  let rho := parityOriginalPresieveRho434 (sourceDepth beta)
  let q := 1-rho*Real.exp rho
  have hRho := parity_original_presieve_rho_small434 (sourceDepth beta)
    (parity_original_presieve_source_depth_ge_fifty434 beta hBeta hSmall)
  have hqNonneg : 0≤q := (by norm_num : (0:ℝ)≤3/4).trans hRho.2.2
  have hqUpper : q≤1 := by
    have hPos := mul_nonneg hRho.1.le (Real.exp_pos rho).le
    dsimp [q]
    linarith
  have hVLower := (tendsto_order.mp
    (parity_original_shifted_euler_power_mertens434 beta hBeta)).1
      (c-eps/2) (by dsimp [c];linarith)
  have hSieve := parity_original_negative_full_rough_source_depth434_four
    Psi hSmooth hSupport hNonneg hInterior beta kappa (eps/2)
    hBeta (by linarith) hKappa hKappaUpper (by positivity)
  filter_upwards [hVLower,hSieve,eventually_gt_atTop (0:ℝ)] with L hV hS hL
  let X := localizedMass Psi (-1) L
  let V := parityOriginalShiftedEuler434 ((Real.exp L)^beta)
  have hX : 0≤X := by
    dsimp only [X]
    rw [parity_original_minus_Xrho_eq_original_XA434]
    exact source_original_XA_nonneg _ _ _ _ _ hNonneg
  have hCoef : c*q-eps/2≤(L*V)*q := by
    have hMult := mul_le_mul_of_nonneg_right hV.le hqNonneg
    have hLeft : c*q-eps/2≤(c-eps/2)*q := by nlinarith
    exact hLeft.trans hMult
  have hMain := mul_le_mul_of_nonneg_right hCoef (div_nonneg hX hL.le)
  change (c*q-eps)*X/L≤_
  calc
    _ = (c*q-eps/2)*(X/L)-(eps/2)*X/L := by ring
    _ ≤ (L*V*q)*(X/L)-(eps/2)*X/L := _root_.sub_le_sub hMain (le_refl _)
    _ = X*V*q-(eps/2)*X/L := by field_simp [ne_of_gt hL]
    _ ≤ _ := hS.1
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
/-- Parity (8.1) for the genuine h=-2,rho=-1 source, with the actual singular
multiplier and an explicit universal exponential defect. The epsilon form
states the full relative o(1); it assumes no sieve, mass or Mertens conclusion. -/
theorem parity_original_negative_initial_presieve_8_1_434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (hInterior : ∃ t : ℝ,1<t ∧ t<2 ∧ 0<Psi t)
    (beta kappa eps : ℝ) (hBeta : 0<beta) (hSmall : beta≤1/1000)
    (hKappa : 0<kappa) (hKappaUpper : kappa<1/50) (hEps : 0<eps) :
    ∀ᶠ L : ℝ in atTop,
      (singularSeries*Real.exp (-Real.eulerMascheroniConstant)/beta*
        (1-parityOriginalPresieveExponentialConstant434*Real.exp (-(1/(40*beta))))-eps)*
          localizedMass Psi (-1) L/L ≤
        parityOriginalRoughMass434Four Psi (-1) beta L := by
  have hLoss := parity_original_presieve_source_depth_exponential_loss434 beta hBeta hSmall
  have hSPos : 0<singularSeries :=
    zero_lt_one.trans_le singularSeries_converges_and_ge_one.2
  have hc : 0≤ singularSeries*Real.exp (-Real.eulerMascheroniConstant)/beta := by
    positivity
  filter_upwards [parity_original_negative_presieve_singular_lower434_four
    Psi hSmooth hSupport hNonneg hInterior beta kappa eps hBeta hSmall
    hKappa hKappaUpper hEps,eventually_gt_atTop (0:ℝ)] with L hBound hL
  have hX : 0≤localizedMass Psi (-1) L := by
    rw [parity_original_minus_Xrho_eq_original_XA434]
    exact source_original_XA_nonneg _ _ _ _ _ hNonneg
  have hCoef := _root_.sub_le_sub
    (mul_le_mul_of_nonneg_left (_root_.sub_le_sub_left hLoss 1) hc) (le_refl eps)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef hX) hL.le).trans hBound
end Green64Analytic.Parity
end
end

section
open Filter Real Topology
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
/-- Genuine source conditional sieve evaluated at the manuscript's moving
H(L)=2 ceil((log L)^2), with the single actual total remainder. -/
theorem parity_original_negative_growing_conditional_sieve434_four
    (Psi : ℝ → ℝ) (hNonneg : ∀ t,0≤Psi t)
    (gamma eta theta : ℝ) (hGamma : 0<gamma) (hGap : eta<theta) :
    ∀ᶠ L : ℝ in atTop,∀ S : Finset ℕ,
      (∀ p∈S,p.Prime ∧ (Real.exp L)^gamma<(p:ℝ) ∧ (p:ℝ)≤(Real.exp L)^eta) →
      let W := Real.exp (Real.sqrt L)
      let X := sourceOriginalXA 20
        (sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L)
        (sourceOriginalPAllActualBands 20 L) (Real.exp L) Psi
      let main := X*(∏ q∈sourceAllOddPrimeSet W,(1-sourceShiftTwoLocalDensity q))*
        (∑ p∈S,sourceShiftTwoLocalDensity p)
      let rho := parityOriginalPresieveRho434 (parityOriginalConditionalDepth434 L)
      main*(1-rho*Real.exp rho)-parityOriginalShiftedRemainderRange434Four 20 Psi L theta ≤
        (∑ p∈S,parityOriginalConditionedMass434Four 20 Psi L p (sourceAllOddPrimeSet W)) ∧
      (∑ p∈S,parityOriginalConditionedMass434Four 20 Psi L p (sourceAllOddPrimeSet W)) ≤
        main*Real.exp rho+parityOriginalShiftedRemainderRange434Four 20 Psi L theta := by
  filter_upwards [parity_original_conditional_growing_level434 gamma eta theta hGamma hGap]
    with L hLevel S hS
  let W := Real.exp (Real.sqrt L)
  have hW : 1<W := (by norm_num : (1:ℝ)<2).trans_le hLevel.2.1
  obtain ⟨J,hJ⟩ := source_exists_natural_halfpower_depth W hW
  let blocks := fun j : Fin J => sourceNaturalOddPrimeBlock 1 W j.val
  have hBlocks : ∀ j q,q∈blocks j → q.Prime ∧ 3≤q ∧
      W^((1/2:ℝ)^(j.val+1))<(q:ℝ) ∧ (q:ℝ)≤W^((1/2:ℝ)^j.val) := by
    intro j q hq
    have hp := source_natural_block_prime 1 W j.val q hq
    exact ⟨hp.1,source_natural_block_odd 1 W j.val q hq,hp.2⟩
  have hP : Finset.univ.biUnion blocks=sourceAllOddPrimeSet W :=
    source_natural_unit_blocks_cover_all_odd_primes J W hW hJ
  have hPrime : ∀ p∈S,p.Prime ∧ 3≤p ∧ W<(p:ℝ) ∧ (p:ℝ)≤(Real.exp L)^eta := by
    intro p hp
    have h := hS p hp
    have hWp : W<(p:ℝ) := hLevel.2.2.1.trans h.2.1
    have hTwo : (2:ℝ)<p := hLevel.2.1.trans_lt hWp
    have hThree : 3≤p := by
      have hNat : 2<p := by exact_mod_cast hTwo
      omega
    exact ⟨h.1,hThree,hWp,h.2.2⟩
  have hBound := parity_original_conditioned_sum434_four 20 Psi L theta W ((Real.exp L)^eta)
    J (parityOriginalConditionalDepth434 L) blocks S hW hLevel.1
    (parity_original_conditional_depth_bounds434 L).1 hNonneg hBlocks hPrime hLevel.2.2.2
  dsimp only at hBound
  rw [hP] at hBound
  exact hBound
end Green64Analytic.SourceBlockSieve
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
/-- Literal Parity8.2 source mass, retaining the prime divisor, the full
least-prime-factor cutoff, and the original parity source weight. -/
def parityOriginalConditionalBinMass434Four
    (Psi : ℝ → ℝ) (rho gamma eta L : ℝ) : ℝ :=
  ∑ p∈parityOriginalPrimeBin434 gamma eta L,
    parityOriginalConditionedRoughMass434Four Psi rho L (Real.exp (Real.sqrt L)) p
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
/-- Actual congruence remainder divided by actual source mass times V1(W).
Neither the positive source mass nor its asymptotic scale is a hypothesis. -/
theorem parity_original_negative_congruence_over_subpower_mass434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (hInterior : ∃ t : ℝ,1<t ∧ t<2 ∧ 0<Psi t)
    (theta : ℝ) (hTheta : 0<theta) (hThetaUpper : theta<1/2) :
    Tendsto (fun L : ℝ => parityOriginalCongruenceTotalError434Four Psi (-1) theta L /
      (localizedMass Psi (-1) L*
        parityOriginalShiftedEuler434 (Real.exp (Real.sqrt L)))) atTop (𝓝 0) := by
  have hE := (parity_original_negative_congruence_littleO_Xrho434_four
    Psi hSmooth hSupport hNonneg hInterior theta hTheta hThetaUpper).tendsto_div_nhds_zero
  have h := hE.mul parity_original_subpower_euler_inverse_scale434
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [negative_localizedMass_eventually_pos
    Psi hSmooth.continuous hSupport hNonneg hInterior,
    eventually_gt_atTop (0:ℝ)] with L hX hL
  have hV := parity_original_shifted_euler_pos434 (Real.exp (Real.sqrt L))
  field_simp [ne_of_gt hX,ne_of_gt hL,ne_of_gt hV]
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
/-- The literal growing-depth conditional sieve on the full original
roughness mask, with exactly the source total congruence error. -/
theorem parity_original_negative_growing_full_rough434_four
    (Psi : ℝ → ℝ) (hNonneg : ∀ t,0≤Psi t)
    (gamma eta theta : ℝ) (hGamma : 0<gamma) (hGap : eta<theta) :
    ∀ᶠ L : ℝ in atTop,∀ S : Finset ℕ,
      (∀ p∈S,p.Prime ∧ (Real.exp L)^gamma<(p:ℝ) ∧ (p:ℝ)≤(Real.exp L)^eta) →
      let W := Real.exp (Real.sqrt L)
      let X := localizedMass Psi (-1) L
      let main := X*parityOriginalShiftedEuler434 W*(∑ p∈S,sourceShiftTwoLocalDensity p)
      let rho := parityOriginalPresieveRho434 (parityOriginalConditionalDepth434 L)
      main*(1-rho*Real.exp rho)-parityOriginalCongruenceTotalError434Four Psi (-1) theta L ≤
        (∑ p∈S,parityOriginalConditionedRoughMass434Four Psi (-1) L W p) ∧
      (∑ p∈S,parityOriginalConditionedRoughMass434Four Psi (-1) L W p) ≤
        main*Real.exp rho+parityOriginalCongruenceTotalError434Four Psi (-1) theta L := by
  filter_upwards [parity_original_negative_growing_conditional_sieve434_four
    Psi hNonneg gamma eta theta hGamma hGap,
    parity_original_negative_conditioned_rough_eq434_four Psi] with L hSieve hEq S hS
  have h := hSieve S hS
  simpa only [parity_original_minus_Xrho_eq_original_XA434,
    hEq (Real.exp (Real.sqrt L)) (Real.exp_pos _).le,
    parityOriginalShiftedEuler434,parityOriginalCongruenceTotalError434Four,
    parity_original_negative_congruence_remainder_eq434_four,
    parityOriginalShiftedRemainderRange434Four] using h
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
/-- Parity8.2 for the original h=-2 negative-parity source: the actual
prime-conditioned W-rough mass is asymptotic to Xminus V1(W) log(eta/gamma).
The proof uses the manuscript's H(L), actual modulus injection, native
Mertens, and the proved original mass lower bound. No distribution,
positive-mass, proxy identity, or desired asymptotic is assumed. -/
theorem parity_original_negative_conditional_sieve_8_2_434_four
    (Psi : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ Psi)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hNonneg : ∀ t,0≤Psi t)
    (hInterior : ∃ t : ℝ,1<t ∧ t<2 ∧ 0<Psi t)
    (gamma eta theta : ℝ) (hGamma : 0<gamma) (hOrder : gamma<eta)
    (hGap : eta<theta) (hThetaUpper : theta<1/2) :
    Tendsto (fun L : ℝ => parityOriginalConditionalBinMass434Four Psi (-1) gamma eta L /
      (localizedMass Psi (-1) L*
        parityOriginalShiftedEuler434 (Real.exp (Real.sqrt L))))
      atTop (𝓝 (Real.log (eta/gamma))) := by
  let B := fun L : ℝ => ∑ p∈parityOriginalPrimeBin434 gamma eta L,sourceShiftTwoLocalDensity p
  let r := fun L : ℝ => parityOriginalPresieveRho434 (parityOriginalConditionalDepth434 L)
  let Z := fun L : ℝ => localizedMass Psi (-1) L*
    parityOriginalShiftedEuler434 (Real.exp (Real.sqrt L))
  let E := fun L : ℝ => parityOriginalCongruenceTotalError434Four Psi (-1) theta L
  let F := fun L : ℝ => parityOriginalConditionalBinMass434Four Psi (-1) gamma eta L
  have hB : Tendsto B atTop (𝓝 (Real.log (eta/gamma))) :=
    parity_original_prime_bin_local_density_tendsto434 gamma eta hGamma hOrder
  have hr : Tendsto r atTop (𝓝 0) := parity_original_conditional_rho_tendsto_zero434
  have hexp : Tendsto (fun L => Real.exp (r L)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero,Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hr
  have hLoss : Tendsto (fun L => 1-r L*Real.exp (r L)) atTop (𝓝 1) := by
    simpa only [zero_mul,sub_zero] using tendsto_const_nhds.sub (hr.mul hexp)
  have hE : Tendsto (fun L => E L/Z L) atTop (𝓝 0) :=
    parity_original_negative_congruence_over_subpower_mass434_four
      Psi hSmooth hSupport hNonneg hInterior theta (hGamma.trans (hOrder.trans hGap)) hThetaUpper
  have hLow : Tendsto (fun L => B L*(1-r L*Real.exp (r L))-E L/Z L)
      atTop (𝓝 (Real.log (eta/gamma))) := by
    simpa only [mul_one,sub_zero] using (hB.mul hLoss).sub hE
  have hHigh : Tendsto (fun L => B L*Real.exp (r L)+E L/Z L)
      atTop (𝓝 (Real.log (eta/gamma))) := by
    simpa only [mul_one,add_zero] using (hB.mul hexp).add hE
  have hBounds : ∀ᶠ L : ℝ in atTop,
      B L*(1-r L*Real.exp (r L))-E L/Z L≤F L/Z L ∧
      F L/Z L≤B L*Real.exp (r L)+E L/Z L := by
    filter_upwards [parity_original_negative_growing_full_rough434_four
      Psi hNonneg gamma eta theta hGamma hGap,
      negative_localizedMass_eventually_pos
        Psi hSmooth.continuous hSupport hNonneg hInterior] with L hSieve hX
    have hz : 0<Z L := mul_pos hX (parity_original_shifted_euler_pos434 _)
    have h := hSieve (parityOriginalPrimeBin434 gamma eta L)
      (fun p hp => (parity_original_prime_bin_mem434 gamma eta L p).mp hp)
    change Z L*B L*(1-r L*Real.exp (r L))-E L≤F L ∧
      F L≤Z L*B L*Real.exp (r L)+E L at h
    constructor
    · have hl := div_le_div_of_nonneg_right h.1 hz.le
      have heq : (Z L*B L*(1-r L*Real.exp (r L))-E L)/Z L =
          B L*(1-r L*Real.exp (r L))-E L/Z L := by
        field_simp [ne_of_gt hz]
      exact heq ▸ hl
    · have hu := div_le_div_of_nonneg_right h.2 hz.le
      have heq : (Z L*B L*Real.exp (r L)+E L)/Z L =
          B L*Real.exp (r L)+E L/Z L := by
        field_simp [ne_of_gt hz]
      exact heq ▸ hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh
    (hBounds.mono (fun L h => h.1)) (hBounds.mono (fun L h => h.2))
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
/-- Actual localized prime mass of the original parity source. There is no
roughness or squarefreeness premise in its definition. -/
def primeMassFour (Psi : ℝ → ℝ) (rho L : ℝ) : ℝ :=
  ∑ u∈Finset.range (⌊2*Real.exp L⌋₊+1),
    if (4*u+1).Prime then
      parityWeight (sourceOriginalLiteralDepth 20 L) L rho u*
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
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
/-- Actual least-prime composite masses partition exactly across all
consecutive source bins, including empty bins and integral endpoints. -/
theorem parity_original_least_prime_mass_bins_exact434_four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ) (Y : ℕ)
    (hL : 0≤L) (t : ℕ → ℝ) (ht : Monotone t) (N : ℕ) :
    (∑ i∈Finset.range N,
      parityOriginalUnbalancedLeastPrimeMass434Four d L rho Psi (t i) (t (i+1)) Y)=
      parityOriginalUnbalancedLeastPrimeMass434Four d L rho Psi (t 0) (t N) Y := by
  unfold parityOriginalUnbalancedLeastPrimeMass434Four
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hp : (4*u+1).Prime
  · simp [hp]
  · have h := parity_original_monotone_bins_weight_partition434 L hL t ht N
      (4*u+1).minFac
      ((parityWeight d L rho u*Psi ((u:ℝ)/Real.exp L):ℝ):ℂ)
    have hr := congrArg Complex.re h
    simpa only [Complex.re_sum,apply_ite,Complex.ofReal_re,Complex.zero_re,
      hp,not_false_eq_true,true_and] using hr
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
/-- Every active original prime 4u+1 already survives the initial cutoff.
The assertion is derived from the actual compact support and 4u+1>u. -/
theorem parity_original_active_prime_survives_initial_cutoff434_four
    (d : ℕ) (L rho beta : ℝ) (Psi : ℝ → ℝ)
    (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (hL : 0≤L) (hBeta : beta≤1) (u : ℕ) (hPrime : (4*u+1).Prime)
    (hWeight : parityWeight d L rho u*Psi ((u:ℝ)/Real.exp L)≠0) :
    (Real.exp L)^beta<((4*u+1).minFac:ℝ) := by
  have hPsi : Psi ((u:ℝ)/Real.exp L)≠0 :=
    fun h => hWeight (by rw [h,mul_zero])
  have hu := (hSupport hPsi).1
  have huLower : Real.exp L≤(u:ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos L)).mp hu
  have hCut : (Real.exp L)^beta≤Real.exp L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hL) hBeta
  rw [hPrime.minFac_eq]
  push_cast
  linarith [Real.exp_pos L]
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
/-- Exact finite original Buchstab classification: the full rough source
equals its true prime mass plus all least-prime bins plus the actual
balanced residual. The original weight, cutoff floor and multiplicities
are retained. No source-equality assumption is introduced. -/
theorem parity_original_rough_prime_composite_decomposition434_four
    (Psi : ℝ → ℝ) (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (rho beta kappa L : ℝ) (hL : 0≤L) (hBeta : beta≤1)
    (t : ℕ → ℝ) (ht : Monotone t) (N : ℕ)
    (htZero : t 0=beta) (htEnd : t N=1/2-kappa) :
    parityOriginalRoughMass434Four Psi rho beta L =
      primeMassFour Psi rho L+
      (∑ i∈Finset.range N,
        parityOriginalUnbalancedLeastPrimeMass434Four (sourceOriginalLiteralDepth 20 L)
          L rho Psi (t i) (t (i+1)) ⌊2*Real.exp L⌋₊)+
      balancedCompositeMassFour (sourceOriginalLiteralDepth 20 L)
        L rho Psi kappa ⌊2*Real.exp L⌋₊ := by
  rw [parity_original_least_prime_mass_bins_exact434_four _ _ _ _ _ hL t ht N,htZero,htEnd]
  have hBetaUpper : beta≤1/2-kappa := by
    simpa only [htZero,htEnd] using ht (Nat.zero_le N)
  have hExp : (Real.exp L)^beta=Real.exp (beta*L) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos L),Real.log_exp,mul_comm]
  have hCutOrder : Real.exp (beta*L)≤Real.exp ((1/2-kappa)*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hBetaUpper hL)
  unfold parityOriginalRoughMass434Four primeMassFour
    parityOriginalUnbalancedLeastPrimeMass434Four balancedCompositeMassFour
  simp_rw [Finset.sum_filter]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  let w := parityWeight (sourceOriginalLiteralDepth 20 L) L rho u*
    Psi ((u:ℝ)/Real.exp L)
  change (if (Real.exp L)^beta<((4*u+1).minFac:ℝ) then w else 0)=
    (if (4*u+1).Prime then w else 0)+
    (if ¬(4*u+1).Prime ∧ parityOriginalExponentBin434 L beta (1/2-kappa) (4*u+1).minFac
      then w else 0)+
    (if ¬(4*u+1).Prime ∧ Real.exp ((1/2-kappa)*L)<((4*u+1).minFac:ℝ)
      then w else 0)
  by_cases hw : w=0
  · simp only [hw,ite_self,add_zero]
  · by_cases hp : (4*u+1).Prime
    · have hCut := parity_original_active_prime_survives_initial_cutoff434_four
        (sourceOriginalLiteralDepth 20 L) L rho beta Psi hSupport hL hBeta u hp hw
      simp only [hp,not_true_eq_false,false_and,ite_false,ite_true,hCut,add_zero]
    · rw [hExp]
      by_cases hLow : Real.exp (beta*L)<((4*u+1).minFac:ℝ)
      · by_cases hUpper : ((4*u+1).minFac:ℝ)≤Real.exp ((1/2-kappa)*L)
        · simp only [hp,not_false_eq_true,true_and,parityOriginalExponentBin434,hLow,hUpper,
            not_lt_of_ge hUpper,ite_false,ite_true,add_zero,zero_add]
        · have hUpper' := lt_of_not_ge hUpper
          simp only [hp,not_false_eq_true,true_and,parityOriginalExponentBin434,hLow,hUpper,
            hUpper',ite_false,ite_true,add_zero,zero_add]
      · have hHigh : ¬Real.exp ((1/2-kappa)*L)<((4*u+1).minFac:ℝ) :=
          fun h => hLow (hCutOrder.trans_lt h)
        simp only [hp,not_false_eq_true,true_and,parityOriginalExponentBin434,hLow,hHigh,
          false_and,ite_false,add_zero]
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
/-- Precise cofactor exponents on the actual original source in a fixed
prime bin. Arbitrarily small fixed delta is retained; the original Psi is
not shrunk and mn=4u+1 is used directly, without truncated Nat subtraction. -/
theorem parity_original_actual_cofactor_precise_window434_four
    (Psi : ℝ → ℝ) (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (gamma eta delta : ℝ) (hDelta : 0< delta) :
    ∀ᶠ L : ℝ in atTop,∀ (rho : ℝ) (u p m : ℕ),
      parityWeight (sourceOriginalLiteralDepth 20 L) L rho u*
        Psi ((u:ℝ)/Real.exp L)≠0 →
      m*p=4*u+1 → (Real.exp L)^gamma<(p:ℝ) → (p:ℝ)≤(Real.exp L)^eta →
      Real.exp ((1-eta)*L)≤(m:ℝ) ∧ (m:ℝ)≤ Real.exp ((1-gamma+delta)*L) := by
  filter_upwards [eventually_ge_atTop (max 1 (8/delta))] with L hLarge
  have hL1 : 1≤ L := (le_max_left _ _).trans hLarge
  have hL : 0< L := by linarith
  have hLD : 8/delta≤ L := (le_max_right _ _).trans hLarge
  have hDL : 8≤ delta*L := by
    have hh := (div_le_iff₀ hDelta).mp hLD
    linarith
  have heL : 1≤ Real.exp L := Real.one_le_exp hL.le
  have hFour : 9≤ Real.exp (delta*L) := by
    linarith [Real.add_one_le_exp (delta*L)]
  intro rho u p m hWeight hProd hpLow hpHigh
  have hPsi : Psi ((u:ℝ)/Real.exp L)≠0 := fun hz => hWeight (by rw [hz,mul_zero])
  have hSupp := hSupport hPsi
  have huLow : Real.exp L≤(u:ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos L)).mp hSupp.1
  have huHigh : (u:ℝ)≤2*Real.exp L := (div_le_iff₀ (Real.exp_pos L)).mp hSupp.2
  have hProdReal : (p:ℝ)*(m:ℝ)=4*(u:ℝ)+1 := by
    exact_mod_cast (show p*m=4*u+1 by simpa only [Nat.mul_comm] using hProd)
  have hExp (a : ℝ) : (Real.exp L)^a=Real.exp (a*L) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos L),Real.log_exp,mul_comm]
  rw [hExp eta] at hpHigh
  rw [hExp gamma] at hpLow
  have hmNonneg : (0:ℝ)≤ m := Nat.cast_nonneg _
  have hProdLow : Real.exp L≤(p:ℝ)*(m:ℝ) := by linarith [Real.exp_pos L]
  have hProdHigh : (p:ℝ)*(m:ℝ)≤9*Real.exp L := by linarith
  have hLow := hProdLow.trans (mul_le_mul_of_nonneg_right hpHigh hmNonneg)
  have hExpLow : Real.exp (eta*L)*Real.exp ((1-eta)*L)=Real.exp L := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hmLow : Real.exp ((1-eta)*L)≤(m:ℝ) :=
    le_of_mul_le_mul_left (by simpa only [hExpLow] using hLow) (Real.exp_pos (eta*L))
  have hMid : Real.exp (gamma*L)*(m:ℝ)≤9*Real.exp L :=
    (mul_le_mul_of_nonneg_right hpLow.le hmNonneg).trans hProdHigh
  have hExpHigh : Real.exp L*Real.exp (delta*L)=
      Real.exp (gamma*L)*Real.exp ((1-gamma+delta)*L) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have hUpper : 9*Real.exp L≤
      Real.exp (gamma*L)*Real.exp ((1-gamma+delta)*L) := by
    rw [←hExpHigh]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hFour (Real.exp_pos L).le
  exact ⟨hmLow,le_of_mul_le_mul_left (hMid.trans hUpper) (Real.exp_pos (gamma*L))⟩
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
/-- Genuine D29 density bound on the ORIGINAL full-cell rough-proxy
coefficient of an active Parity source pair. The actual cofactor window and
integer carrier membership are proved from the source, not assumed.
There is no abstract density-cap or desired bin-budget hypothesis. -/
theorem parity_original_actual_fullcell_cofactor_density434_four
    (Psi : ℝ → ℝ) (hSupport : Function.support Psi ⊆ Set.Icc 1 2)
    (S gamma eta delta eps : ℝ) (hS : 0< S) (hGamma : 0< gamma)
    (hOrder : gamma< eta) (hEta : eta<1/2)
    (hDelta : 0< delta) (hDeltaGamma : delta< gamma) (hEps : 0< eps) :
    ∀ᶠ L : ℝ in atTop,∀ (rho : ℝ) (u p m : ℕ),
      parityWeight (sourceOriginalLiteralDepth 20 L) L rho u*
        Psi ((u:ℝ)/Real.exp L)≠0 →
      m*p=4*u+1 → (Real.exp L)^gamma<(p:ℝ) → (p:ℝ)≤(Real.exp L)^eta →
      (parityOriginalFullCellCoefficient434 true false L S gamma 1 (4*⌊2*Real.exp L⌋₊+1) m).re ≤
        (Green64Analytic.SmallB.sourceDensity gamma (Real.log (m:ℝ)/L)+eps)/
          (L*sourceNaturalEuler ⌊Real.exp (Real.sqrt L)⌋₊) := by
  have hGA : gamma<1-eta := by linarith
  have hAB : 1-eta≤1-gamma+delta := by linarith
  have hB : 1-gamma+delta<1 := by linarith
  filter_upwards [parity_original_actual_cofactor_precise_window434_four
      Psi hSupport gamma eta delta hDelta,
    sourceD29_original_full_proxy_pointwise_compact S gamma (1-eta) (1-gamma+delta)
      eps hS hGamma hGA hAB hB hEps,
    eventually_gt_atTop (0:ℝ)] with L hWindow hPoint hL rho u p m hWeight hProd hpLow hpHigh
  have hmWindow := hWindow rho u p m hWeight hProd hpLow hpHigh
  have hPsi : Psi ((u:ℝ)/Real.exp L)≠0 := fun hz => hWeight (by rw [hz,mul_zero])
  have huHigh : (u:ℝ)≤2*Real.exp L :=
    (div_le_iff₀ (Real.exp_pos L)).mp (hSupport hPsi).2
  have huY : u≤⌊2*Real.exp L⌋₊ := (Nat.le_floor_iff (by positivity)).mpr huHigh
  have hmPos : 0< m := by
    have hReal : (0:ℝ)< m := (Real.exp_pos _).trans_le hmWindow.1
    exact_mod_cast hReal
  have hpPos : 0< p := by
    have hReal : (0:ℝ)< p := (Real.rpow_pos_of_pos (Real.exp_pos L) gamma).trans hpLow
    exact_mod_cast hReal
  have hmBound : m≤ 4*u+1 := by
    have h := Nat.mul_le_mul_left m hpPos
    simpa [hProd] using h
  have hmCarrier : m∈Finset.Icc 1 (4*⌊2*Real.exp L⌋₊+1) :=
    Finset.mem_Icc.mpr ⟨hmPos,by omega⟩
  have hExact : parityOriginalFullCellCoefficient434 true false L S gamma
      1 (4*⌊2*Real.exp L⌋₊+1) m =
      ((sourceD20FullProxy (L^(-S)) (Real.exp (Real.sqrt L)) ((Real.exp L)^gamma) m:ℝ):ℂ) := by
    simp [parityOriginalFullCellCoefficient434,parityOriginalActualFullCellProxyBeta434,hmCarrier]
  rw [hExact,Complex.ofReal_re]
  exact hPoint m hmWindow.1 hmWindow.2
end Green64Analytic.Parity
end
end
