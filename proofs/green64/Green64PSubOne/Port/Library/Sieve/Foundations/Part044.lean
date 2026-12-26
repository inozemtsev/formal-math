module

public import Green64.Library.Sieve.Foundations.Part044
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part043

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part044` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 4500000
/-- The actual u-first factor sum for Parity's independently defined
parity projection. Both factor coefficients and the true shifted
equation mn=u+2 are unchanged. -/
def parityOriginalParityBilinearSource434Four
    (d : ℕ) (L rho : ℝ) (Psi : ℝ → ℝ)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (Y+1),
    (((parityWeight d L rho u *
      Psi ((u:ℝ)/Real.exp L):ℝ):ℂ)) *
    (∑ z ∈ parityOriginalShiftTwoPositivePairFibre434Four K J u,
      alpha z.1*beta z.2)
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
set_option maxHeartbeats 4500000
/-- Exact source identity, before any norm or squaring: the two
signed sources reconstruct every real parity projection. Neither
reserved band nor reserved slot is an extra source sum. -/
theorem parity_original_parity_bilinear_eq_signed_mellin_projection434_four
    (d : ℕ) (L rho : ℝ) (hL : 0<L) (Psi : ℝ → ℝ)
    (K J : Finset ℕ) (alpha beta : ℕ → ℂ) (Y : ℕ) :
    parityOriginalParityBilinearSource434Four d L rho Psi K J alpha beta Y =
    (parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi K J alpha beta false 0 Y +
     (rho:ℂ)*parityOriginalShiftTwoSignedBilinearMellinSource434Four
      d L Psi K J alpha beta true 0 Y)/2 := by
  unfold parityOriginalParityBilinearSource434Four
    parityOriginalShiftTwoSignedBilinearMellinSource434Four
  rw [Finset.mul_sum, ←Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u hu
  rw [parity_original_parity_A_eq_full_signed_projection434 d L rho hL u]
  simp [sourceOriginalPureMellinPhase434]
  push_cast
  ring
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
set_option maxHeartbeats 4500000
/-- Two simultaneous signed replacement bounds imply the actual
projection bound with NO factor two loss, for |rho|<=1. In particular
both Parity parity signs are covered with the same analytic parameters. -/
theorem parity_original_parity_replacement_norm_le434_four
    (d : ℕ) (L rho : ℝ) (hL : 0<L) (hRho : |rho|≤1)
    (Psi : ℝ → ℝ) (K J : Finset ℕ)
    (alpha beta alpha' beta' : ℕ → ℂ) (Y : ℕ) (M : ℝ)
    (hFalse : ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
        d L Psi K J alpha beta false 0 Y -
      parityOriginalShiftTwoSignedBilinearMellinSource434Four
        d L Psi K J alpha' beta' false 0 Y‖≤M)
    (hTrue : ‖parityOriginalShiftTwoSignedBilinearMellinSource434Four
        d L Psi K J alpha beta true 0 Y -
      parityOriginalShiftTwoSignedBilinearMellinSource434Four
        d L Psi K J alpha' beta' true 0 Y‖≤M) :
    ‖parityOriginalParityBilinearSource434Four d L rho Psi K J alpha beta Y -
      parityOriginalParityBilinearSource434Four d L rho Psi K J alpha' beta' Y‖≤M := by
  rw [parity_original_parity_bilinear_eq_signed_mellin_projection434_four d L rho hL,
    parity_original_parity_bilinear_eq_signed_mellin_projection434_four d L rho hL]
  let f := parityOriginalShiftTwoSignedBilinearMellinSource434Four
    d L Psi K J alpha beta false 0 Y
  let f' := parityOriginalShiftTwoSignedBilinearMellinSource434Four
    d L Psi K J alpha' beta' false 0 Y
  let t := parityOriginalShiftTwoSignedBilinearMellinSource434Four
    d L Psi K J alpha beta true 0 Y
  let t' := parityOriginalShiftTwoSignedBilinearMellinSource434Four
    d L Psi K J alpha' beta' true 0 Y
  change ‖(f+(rho:ℂ)*t)/2-(f'+(rho:ℂ)*t')/2‖≤M
  have hId : (f+(rho:ℂ)*t)/2-(f'+(rho:ℂ)*t')/2 =
      ((f-f')+(rho:ℂ)*(t-t'))/2 := by ring
  rw [hId,norm_div]
  rw [show ‖(2:ℂ)‖=(2:ℝ) by norm_num [Complex.norm_def]]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  calc
    ‖(f-f')+(rho:ℂ)*(t-t')‖ ≤ ‖f-f'‖+‖(rho:ℂ)*(t-t')‖ :=
      norm_add_le _ _
    _ = ‖f-f'‖+|rho| * ‖t-t'‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ M+M := add_le_add hFalse
      ((mul_le_of_le_one_left (norm_nonneg _) hRho).trans hTrue)
    _ = M*2 := by ring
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
set_option maxHeartbeats 500000
/-- Quarter product gate for the 4u+1 shift: with m*n=4u+1 and
u in [exp L, 2 exp L], a dyadic pair has exp L < 4UV and UV <= 9 exp L. -/
def parityOriginalTypeIIQuarterProductGate434Four (L : ℝ) (scale : ℕ×ℕ) : Prop :=
  Real.exp L < 4*(scale.1:ℝ)*(scale.2:ℝ) ∧
    (scale.1:ℝ)*(scale.2:ℝ) ≤ 9*Real.exp L
/-- Literal true positive shifted m*n=u+2 support for the exact
original Parity Type II triple source, no alpha/beta or artificial
factor bound. -/
def parityOriginalTypeIIPhysicalPairs434Four (K J : Finset ℕ) (Y : ℕ) :
    Finset (ℕ × ℕ) :=
  (K.product J).filter (fun z =>
    ∃ u ∈ Finset.Ioc 0 Y,
      0<z.1 ∧ 0<z.2 ∧ z.1*z.2=4*u+1)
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
set_option maxHeartbeats 500000
/-- Every factor in a genuinely supported original shifted Type II
pair is at most Y+2, by the exact m*n=u+2 arithmetic. -/
theorem parity_original_TypeII_physical_pair_factor_bounds434_four
    (K J : Finset ℕ) (Y : ℕ) :
    ∀ z ∈ parityOriginalTypeIIPhysicalPairs434Four K J Y,
      z.1≤4*Y+1 ∧ z.2≤4*Y+1 := by
  intro z hz
  simp only [parityOriginalTypeIIPhysicalPairs434Four, Finset.mem_filter] at hz
  obtain ⟨u,hu,hmp,hn,hprod⟩ := hz.2
  have huY : u≤Y := (Finset.mem_Ioc.mp hu).2
  have hm1 : 1≤z.1 := hmp
  have hn1 : 1≤z.2 := hn
  have hmprod : z.1≤z.1*z.2 := by
    nlinarith [Nat.mul_le_mul_left z.1 hn1]
  have hnprod : z.2≤z.1*z.2 := by
    nlinarith [Nat.mul_le_mul_right z.2 hm1]
  omega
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
set_option maxHeartbeats 500000
/-- The exact shifted physical support has only logarithmically
many different dyadic PAIRS (quadratic log upper bound), regardless
of its number of physical m,n,u triples. -/
theorem parity_original_TypeII_physical_pair_dyadic_card_le_log_sq434_four
    (K J : Finset ℕ) (Y : ℕ) :
    (parityOriginalActualTypeIIDyadicPairScales434
      (parityOriginalTypeIIPhysicalPairs434Four K J Y)).card ≤
      (Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1) := by
  exact parity_original_actual_TypeII_dyadic_pair_image_card_le_log_sq434
    _ (4*Y+1) (parity_original_TypeII_physical_pair_factor_bounds434_four K J Y)
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 1400000
/-- The genuine source smooth Psi support forces every actual
shifted physical m * n=u + 2 pair in a binary U,V dyad to have
EXP(L)/4 < UV ≤ 4 EXP(L), not necessarily EXP(L) ≤ UV.
This is the exact geometry to demand when globally applying local
Type II to literal dyadic intersections; changing L would change
the original Q/P families and is NOT a permissible workaround. -/
theorem parity_original_TypeII_psi_physical_dyad_UV_true_bounds434_four
    (L U V : ℝ) (Psi : ℝ → ℝ)
    (hL : 0 ≤ L)
    (hPsiSet : Function.support Psi ⊆ Set.Icc 1 2)
    (m n u : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hEq : m * n=4*u+1)
    (hPsi : Psi ((u:ℝ)/Real.exp L) ≠ 0)
    (hUm : U ≤ (m:ℝ)) (hmU : (m:ℝ) < 2 * U)
    (hVn : V ≤ (n:ℝ)) (hnV : (n:ℝ) < 2 * V) :
    Real.exp L < 4 * U*V ∧ U*V ≤ 9 * Real.exp L := by
  have he : 0 < Real.exp L := Real.exp_pos _
  have he1 : 1 ≤ Real.exp L := by
    calc
      (1:ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hL
  have hsupp : (u:ℝ)/Real.exp L ∈ Set.Icc 1 2 :=
    hPsiSet (by simpa only [Function.mem_support] using hPsi)
  have huLow : Real.exp L ≤ (u:ℝ) := by
    have hh := (Set.mem_Icc.mp hsupp).1
    have hi := (le_div_iff₀ he).mp hh
    nlinarith
  have huUpper : (u:ℝ) ≤ 2 * Real.exp L := by
    have hh := (Set.mem_Icc.mp hsupp).2
    exact (div_le_iff₀ he).mp hh
  have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have heq : (m:ℝ)*(n:ℝ)=4*(u:ℝ)+1 := by
    exact_mod_cast hEq
  have hUmPos : 0 < U := by linarith
  have hVnPos : 0 < V := by linarith
  have hProductUpper : (m:ℝ)*(n:ℝ) < (2 * U)*(2 * V) := by
    calc
      (m:ℝ)*(n:ℝ) < (2 * U)*(n:ℝ) :=
        mul_lt_mul_of_pos_right hmU hnpos
      _ ≤ (2 * U)*(2 * V) :=
        mul_le_mul_of_nonneg_left hnV.le (by positivity)
  have hProductLower : U*V ≤ (m:ℝ)*(n:ℝ) := by
    calc
      U*V ≤ (m:ℝ)*V := mul_le_mul_of_nonneg_right hUm hVnPos.le
      _ ≤ (m:ℝ)*(n:ℝ) := mul_le_mul_of_nonneg_left hVn hmpos.le
  constructor
  · nlinarith [hProductUpper,huLow,heq]
  · nlinarith [hProductLower,huUpper,he1,heq]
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
set_option maxHeartbeats 2200000
/-- Original finite physical pair source filtered to one actual
binary scale pair is *exactly* the positive shifted m*n=u+2 source
on the corresponding factor scale-filtered K/J carrier. No need
to postulate that scale is a dyadic power or to alter alpha/beta. -/
theorem parity_original_TypeII_fibre_eq_scale_filtered_pair_carrier434_four
    (K J : Finset ℕ) (Y : ℕ) (scale : ℕ×ℕ) :
    (parityOriginalTypeIIPhysicalPairs434Four K J Y).filter
      (fun z => (parityOriginalHistoricalActualZDyadicScale434 z.1,
        parityOriginalHistoricalActualZDyadicScale434 z.2) = scale) =
    parityOriginalTypeIIPhysicalPairs434Four
      (K.filter (fun m => parityOriginalHistoricalActualZDyadicScale434 m = scale.1))
      (J.filter (fun n => parityOriginalHistoricalActualZDyadicScale434 n = scale.2))
      Y := by
  classical
  ext z
  constructor
  · intro hz
    have hF := Finset.mem_filter.mp hz
    have hP : z ∈ K.product J ∧
        (∃ u ∈ Finset.Ioc 0 Y,
          0<z.1 ∧ 0<z.2 ∧ z.1*z.2=4*u+1) := by
      simpa only [parityOriginalTypeIIPhysicalPairs434Four,Finset.mem_filter] using hF.1
    have hKJ := Finset.mem_product.mp hP.1
    have hFirst := congrArg Prod.fst hF.2
    have hSecond := congrArg Prod.snd hF.2
    have hm : z.1 ∈ K.filter
        (fun m => parityOriginalHistoricalActualZDyadicScale434 m = scale.1) :=
      Finset.mem_filter.mpr ⟨hKJ.1,hFirst⟩
    have hn : z.2 ∈ J.filter
        (fun n => parityOriginalHistoricalActualZDyadicScale434 n = scale.2) :=
      Finset.mem_filter.mpr ⟨hKJ.2,hSecond⟩
    change z ∈ parityOriginalTypeIIPhysicalPairs434Four _ _ _
    simp only [parityOriginalTypeIIPhysicalPairs434Four,Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨hm,hn⟩,hP.2⟩
  · intro hz
    have hP : z ∈ (K.filter
          (fun m => parityOriginalHistoricalActualZDyadicScale434 m = scale.1)).product
        (J.filter
          (fun n => parityOriginalHistoricalActualZDyadicScale434 n = scale.2)) ∧
        (∃ u ∈ Finset.Ioc 0 Y,
          0<z.1 ∧ 0<z.2 ∧ z.1*z.2=4*u+1) := by
      simpa only [parityOriginalTypeIIPhysicalPairs434Four,Finset.mem_filter] using hz
    have hKJ := Finset.mem_product.mp hP.1
    have hm := Finset.mem_filter.mp hKJ.1
    have hn := Finset.mem_filter.mp hKJ.2
    have hScale : (parityOriginalHistoricalActualZDyadicScale434 z.1,
        parityOriginalHistoricalActualZDyadicScale434 z.2) = scale := by
      apply Prod.ext
      · exact hm.2
      · exact hn.2
    have hPhysical : z ∈ parityOriginalTypeIIPhysicalPairs434Four K J Y := by
      simp only [parityOriginalTypeIIPhysicalPairs434Four,Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hm.1,hn.1⟩,hP.2⟩
    exact Finset.mem_filter.mpr ⟨hPhysical,hScale⟩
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
set_option maxHeartbeats 2100000
/-- If original source K and J are genuine positive integer intervals,
then each attained binary scale fibre is its EXACT nested Icc cut.
The original b629 full-cell coefficient remains unchanged. -/
theorem parity_original_TypeII_positive_Icc_scale_fibre_eq_nested434_four
    (a b c e Y : ℕ) (ha : 0<a) (hc : 0<c)
    (scale : ℕ×ℕ)
    (hAttained : scale ∈ parityOriginalActualTypeIIDyadicPairScales434
      (parityOriginalTypeIIPhysicalPairs434Four
        (Finset.Icc a b) (Finset.Icc c e) Y)) :
    ((Finset.Icc a b).filter
      (fun m => parityOriginalHistoricalActualZDyadicScale434 m = scale.1)) =
      Finset.Icc (max a scale.1) (min b (2*scale.1-1)) ∧
    ((Finset.Icc c e).filter
      (fun n => parityOriginalHistoricalActualZDyadicScale434 n = scale.2)) =
      Finset.Icc (max c scale.2) (min e (2*scale.2-1)) := by
  classical
  obtain ⟨z,hz,hscale⟩ := Finset.mem_image.mp hAttained
  let km : ℕ := Nat.log 2 z.1
  let kn : ℕ := Nat.log 2 z.2
  have hScaleM : scale.1 = 2^km := by
    have hh := congrArg Prod.fst hscale
    simpa only [parityOriginalHistoricalActualZDyadicScale434,km] using hh.symm
  have hScaleN : scale.2 = 2^kn := by
    have hh := congrArg Prod.snd hscale
    simpa only [parityOriginalHistoricalActualZDyadicScale434,kn] using hh.symm
  have hK : ∀m∈Finset.Icc a b, 0 < m := by
    intro m hm
    exact lt_of_lt_of_le ha (Finset.mem_Icc.mp hm).1
  have hJ : ∀n∈Finset.Icc c e, 0 < n := by
    intro n hn
    exact lt_of_lt_of_le hc (Finset.mem_Icc.mp hn).1
  constructor
  · rw [hScaleM]
    rw [parity_original_positive_scale_fibre_eq_binary_cut434 _ km hK]
    rw [parity_original_actual_binary_dyad_cut_Icc_eq434]
    simp [pow_succ,mul_comm]
  · rw [hScaleN]
    rw [parity_original_positive_scale_fibre_eq_binary_cut434 _ kn hJ]
    rw [parity_original_actual_binary_dyad_cut_Icc_eq434]
    simp [pow_succ,mul_comm]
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
set_option maxHeartbeats 1500000
/-- Number of ACTUALLY ATTAINED quarter-product dyadic pair intervals
in a true positive Parity source is at most the exact pre-existing
log-square physical bound. This is independent of the number of
m,n,u triples or arbitrary fine/beta outer allocations. -/
theorem parity_original_actual_quarter_Icc_dyadic_card_le_log_sq434_four
    (a b c e Y : ℕ) (L : ℝ) :
    (((parityOriginalActualTypeIIDyadicPairScales434
       (parityOriginalTypeIIPhysicalPairs434Four
         (Finset.Icc a b) (Finset.Icc c e) Y)).filter
        (parityOriginalTypeIIQuarterProductGate434Four L)).card) ≤
      (Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1) := by
  calc
    _ ≤ (parityOriginalActualTypeIIDyadicPairScales434
       (parityOriginalTypeIIPhysicalPairs434Four
         (Finset.Icc a b) (Finset.Icc c e) Y)).card :=
      Finset.card_filter_le _ _
    _ ≤ (Nat.log 2 (4*Y+1)+1)*(Nat.log 2 (4*Y+1)+1) :=
      parity_original_TypeII_physical_pair_dyadic_card_le_log_sq434_four
        (Finset.Icc a b) (Finset.Icc c e) Y
end Green64Analytic.Parity
end
end
