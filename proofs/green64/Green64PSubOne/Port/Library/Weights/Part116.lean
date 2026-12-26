module

public import Green64.Library.Weights.Part116
public import Green64PSubOne.Port.Library.Analysis.Estimates.Part016

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Weights.Part116` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 26000
/-- Full-circle energy of both genuine actual rank endpoints on the
original positive carrier, with completely unrestricted Mellin and core
frequencies. The same eta is universally quantified by support/norm only;
there is no second existential cutoff to identify with the arc cutoff. -/
def ParityB633ActualGlobalRankCellEnergy434Four
    (cfg : SourceComparisonFixed434) (A L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma Kglobal Eglobal : ℝ) : Prop :=
  ∀ (eta : ℝ → ℂ),
    (∀ u : ℝ,eta u≠0 → 1/A≤u ∧ u≤A) → (∀ u : ℝ,‖eta u‖≤1) →
  ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
    (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
  ∀ (J m : ℕ) (hmJ : m ≤ J), m ≤ mmax →
  ∀ (nu : SourceOriginalProbePattern434 (sourceNativeOriginalBigType434 20 L) m),
    nu ∈ sourceOriginalTwoBlockProbePatterns434
      (sourceNativeOriginalBigBlockA434 20 L) (sourceNativeOriginalBigBlockB434 20 L) m →
  ∀ (hA hB xi : ℝ), 0<hA → 0<hB → 0<xi → hA≤1 → hB≤1 →
  ∀ (ja jb : ℤ),
    ja ∈ sourceOriginalProbeActiveCellsA434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hA xi →
    jb ∈ sourceOriginalProbeActiveCellsB434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hB xi →
  ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
  ∀ (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
    (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
  ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma s : ℝ),
  ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L)≤(lFine:ℝ) →
    2 ≤ lFine → uFine ≤ 2*lFine → (uFine:ℝ) ≤ Real.exp (2*L) →
  ∀ (Qcomp : ℕ) (aux : SourceOriginalProbeAuxIndex434 m nu → ℕ),
    aux ∈ Fintype.piFinset (sourceOriginalProbeAuxPrimeSets434 m nu
      (sourceNativeOriginalTb434 20 L)) →
    sourceOriginalLiteralLogCell434 hA ja (sourceOriginalProbeDA434 m nu aux) →
    sourceOriginalLiteralLogCell434 hB jb (sourceOriginalProbeDB434 m nu aux) →
  ∀ (ca cb : Σ q : Fin Qcomp, DirichletCharacter ℂ (q.val+1)) (tw sourceSide : Bool),
  let Hp:=Real.exp ((ja : ℝ)*hA)*Real.exp ((jb : ℝ)*hB)
  let Y:=Z*Hp
  let F:=sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let core:=if sourceSide then
    b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
    else b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let v:=if sourceSide then -(rho+xi3)-2*Real.pi*s else -rho
  let psi : ℝ → ℂ:=if sourceSide then (fun u=>eta u/(u : ℂ)) else eta
  let rank : ParityPrimitiveRankIndex434 Qcomp:=((ja,ca),(jb,cb))
  let N:=parityPositiveNaturalPositions434
    (b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L))
  let endpoint:=fun n : ℕ=>psi ((n : ℝ)/Y)*
    parityActualRankEndpoint434 L hFamily J m hmJ nu hA hB rank cfg.q0 core v tw sourceSide n
  (∫ theta : AddCircle (1 : ℝ),‖sourceNatFourierPoly N endpoint theta‖^2
    ∂AddCircle.haarAddCircle)≤Kglobal*Y*L^Eglobal
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 26000
/-- Genuine full global actual endpoint budget, uniform over every real
Mellin frequency and every admissible common cutoff eta. The constants
are explicit functions of fixed source weights and A, before the fine
precision S, L and the whole operator tuple. Actual zero-frequency data
is used only to certify the original arithmetic/group/mark fields; the
primary full global theorem is applied to the true arbitrary frequencies.
No energy estimate for a zero endpoint is transferred. -/
theorem parity_eventually_B633_actual_global_rank_energy434_four
    (jQ mmax cm : ℕ) (CZ Carc Cchi Ck beta gamma A : ℝ)
    (hCZ : 0≤CZ) (hCk : 0≤Ck) (hcm : Ck+1≤(cm : ℝ))
    (hCarc : (cm : ℝ)≤Carc) (hCchi : (cm : ℝ)≤Cchi) (hCchiPos : 0<Cchi)
    (hbeta : 0<beta) (hgamma : 0<gamma) (hA : 64≤A) :
    let cfg:=parityComparisonFixed434 jQ mmax cm 0 0 0 CZ Carc Cchi
      hCarc hCchi hCchiPos 0 (by norm_num) (fun _=>0) (by intro j;norm_num)
    let Kg:=source_data_weight_constant434 cfg
    let Kglobal:=(A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
    let Eglobal:=2*((cfg.ea : ℝ)+(cfg.ec : ℝ)+2*cfg.C0*Real.log Kg)+16
    0<Kglobal ∧ 0≤Eglobal ∧
    ∀ S : ℝ,0<S → ∀ᶠ L : ℝ in atTop,
      (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
      jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ParityB633ActualGlobalRankCellEnergy434Four cfg A L jQ mmax CZ Ck S beta gamma Kglobal Eglobal := by
  dsimp only
  let cfg:=parityComparisonFixed434 jQ mmax cm 0 0 0 CZ Carc Cchi
    hCarc hCchi hCchiPos 0 (by norm_num) (fun _=>0) (by intro j;norm_num)
  let Kg:=source_data_weight_constant434 cfg
  let Kglobal:=(A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
  let Eglobal:=2*((cfg.ea : ℝ)+(cfg.ec : ℝ)+2*cfg.C0*Real.log Kg)+16
  have hKg : 1≤Kg:=source_data_weight_constant_ge434 cfg
  have hKgp : 0<Kg:=by linarith
  have hAs : 1≤A:=by linarith
  have hAp : 0<A:=by linarith
  have hlogA : 0≤Real.log (A+1):=Real.log_nonneg (by linarith)
  have hlogK : 0≤Real.log Kg:=Real.log_nonneg hKg
  have hC0 : 0≤ cfg.C0:=cfg.hC0
  refine ⟨by positivity,by positivity,?_⟩
  intro S hS
  have hData:=parity_eventually_actual_comparison_data434_four jQ mmax cm 0 0 0 CZ Carc Cchi Ck
    0 S beta gamma hCZ hCk hcm hCarc hCchi hCchiPos (by norm_num) hS hbeta hgamma
    (fun _=>0) (by intro j;norm_num)
  have hScales:=Filter.eventually_all.mpr
    (fun m : Fin (mmax+1)=>parity_eventually_enlarged_comparison_cell_scales434
      A CZ Carc m.val hA hCZ ((Nat.cast_nonneg cm).trans hCarc))
  filter_upwards [hData,hScales,eventually_ge_atTop (3 : ℝ)] with L hd hscale hL
  refine ⟨hd.1,hd.2.1,?_⟩
  unfold ParityB633ActualGlobalRankCellEnergy434Four
  intro eta hSupp hNorm hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
    ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s
    prime lFine uFine a b hFineLow hl hu hub Qcomp aux hAux hAuxA hAuxB ca cb tw sourceSide
  have hLp : 0<L:=by linarith
  have hZeroBudget : sourceLogDerivativeBudget cfg.Cpsi cfg.Kpsi L (fun _ : ℝ=>(0 : ℂ)):=by
    intro j u
    simpa using (mul_nonneg (cfg.hKpsi j)
      (Real.rpow_nonneg hLp.le (cfg.Cpsi*((j : ℝ)+1))))
  have hz0 : |(0 : ℝ)|≤L^cfg.s0:=by
    simpa only [abs_zero] using (pow_nonneg hLp.le cfg.s0)
  have hz1 : |(0 : ℝ)|≤L^cfg.s1base:=by
    simpa only [abs_zero] using (pow_nonneg hLp.le cfg.s1base)
  have hzv : |(0 : ℝ)|≤L^cfg.vexp:=by
    simpa only [abs_zero] using (pow_nonneg hLp.le cfg.vexp)
  obtain ⟨data,hfields⟩:=hd.2.2 hFamily Z hZlo hZhi J m hmJ hmm nu hnu
    hAcell hB xi hhA hhB hxi hA1 hB1 ja jb ha hb band hband slot delta freq k hk hKcap
    chi 0 0 0 hz0 hz1 hzv (fun _=>0) contDiff_const
    (by intro u hu;exact False.elim (hu rfl)) hZeroBudget
    prime lFine uFine a b hFineLow Qcomp aux hAux hAuxA hAuxB (fun _ _=>0) tw true
  obtain ⟨hz,hcap,hG,hTw,hSdata,hTs,hTb,hVs,hVm,hVb,hts,htb,hcoef,hk0,hAlpha,
    hlo,hhi,hcut,hF1,hF2,hp1,hp2,hU1,hU2,hQ,hc,hC,hq,hchi,hs0,hs1,hv,hpsi⟩:=hfields
  let Hp:=Real.exp ((ja : ℝ)*hAcell)*Real.exp ((jb : ℝ)*hB)
  let Y:=Z*Hp
  let F:=sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let core:=if sourceSide then
    b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
    else b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let v:=if sourceSide then -(rho+xi3)-2*Real.pi*s else -rho
  let psi : ℝ → ℂ:=if sourceSide then (fun u=>eta u/(u : ℂ)) else eta
  let rank : ParityPrimitiveRankIndex434 Qcomp:=((ja,ca),(jb,cb))
  let row:=if sourceSide then parityFirstRankMark434 J 1 m hmJ nu hB jb cb
    else paritySecondRankMark434 J 1 m hmJ nu hAcell ja ca
  have hRank : ∀ marks,‖row marks‖≤1:=by
    intro marks
    have hh:=parity_actual_rank_mark_norm434 J 1 m hmJ nu hAcell hB ja jb ca cb marks
    cases sourceSide
    · exact hh.2
    · exact hh.1
  let ranked : SourceComparisonData434
      (sourceNativeOriginalTsType434 20 L hFamily) (sourceNativeOriginalBigType434 20 L)
      cfg (Real.exp L) L Y Hp:=
    {data with
      tb:=sourceOriginalProbeFreeMarkCount434 J 1 m hmJ nu
      coef:=row
      htb:=fun g=>(source_original_probe_free_mark_cap434 J 1 m hmJ nu g).trans
        (by change 1+m≤1+mmax;omega)
      hcoef:=hRank}
  have hY : 0<Y:=by linarith [ranked.hY]
  have hInv:=parity_common_cutoff_inverse_bound434 A hAs eta hSupp hNorm
  have hPsiSupport : ∀ u : ℝ,psi u≠0 → 1/A≤u ∧ u≤A:=by
    cases sourceSide
    · exact hSupp
    · exact hInv.2
  have hPsiNorm : ∀ u : ℝ,‖psi u‖≤A:=by
    cases sourceSide
    · exact fun u=>(hNorm u).trans hAs
    · exact hInv.1
  let N:=parityPositiveNaturalPositions434
    (b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L))
  let M:=Finset.Icc 1 ⌈A*Y⌉₊
  let U:=fun n : ℕ=>parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0
    core v tw sourceSide n
  have hgeo:=(hscale ⟨m,by omega⟩).2 Z hZlo hZhi nu hnu hAcell hB xi
    hhA hhB hA1 hB1 ja jb ha hb
  have hCap : (⌈A*Y⌉₊ : ℝ)≤Real.exp (2*L):=by
    calc
      _≤(Real.exp L)^2:=hgeo.2.1
      _=Real.exp (2*L):=by rw [pow_two,←Real.exp_add];congr 1;ring
  have hCarrier : sourceNatFourierPoly N (fun n : ℕ=>psi ((n : ℝ)/Y)*U n)=
      sourceNatFourierPoly M (fun n : ℕ=>psi ((n : ℝ)/Y)*U n):=
    parity_actual_cell_fourier_carrier434 J Ck L hLp A Y hAs hY psi hPsiSupport hCap U
  have hFull : sourceOriginalFullEndpointCoefficients434 ranked.qBase ranked.S ranked.Ts ranked.Tb cfg.q0
      ranked.Vs ranked.Vsmall ranked.Vbig ranked.ts ranked.tb ranked.coef ranked.k ranked.primeSlot
      ranked.alphaCut ranked.c ranked.chi0
      (if sourceSide then -(xi2-rho) else xi1+rho) (-sigma) (fun n=>psi ((n : ℝ)/Y)*sourcePhase n v)=
    sourceOriginalFullEndpointCoefficients434 (2*(8*k).natAbs)
      (sourceNativeOriginalS434 20 L hFamily) (sourceNativeOriginalTs434 20 L hFamily)
      (sourceNativeOriginalTb434 20 L) cfg.q0 (sourceNativeOriginalVs434 20 L hFamily)
      (sourceNativeOriginalVsmall434 20 L hFamily) (sourceNativeOriginalVbig434 20 L)
      (fun _=>1) (sourceOriginalProbeFreeMarkCount434 J 1 m hmJ nu) row 0
      (sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L band)
      F.alpha (fun n=>star (F.residual n)) (chi.ringHomComp (starRingEnd ℂ))
      (if sourceSide then -(xi2-rho) else xi1+rho) (-sigma) (fun n=>psi ((n : ℝ)/Y)*sourcePhase n v):=by
    dsimp only [ranked]
    congr 1
  have hpoly : sourceCircleFourierPoly (M.image (fun n : ℕ=>(n : ℤ)))
      (sourceSignedCoefficients434 (if tw then sourceNativeOriginalG434 20 L else ∅) true
        (sourceOriginalFullEndpointCoefficients434 ranked.qBase ranked.S ranked.Ts ranked.Tb cfg.q0
          ranked.Vs ranked.Vsmall ranked.Vbig ranked.ts ranked.tb ranked.coef ranked.k ranked.primeSlot
          ranked.alphaCut ranked.c ranked.chi0 (if sourceSide then -(xi2-rho) else xi1+rho) (-sigma)
          (fun n=>psi ((n : ℝ)/Y)*sourcePhase n v)))=
      sourceNatFourierPoly M (fun n : ℕ=>psi ((n : ℝ)/Y)*U n):=by
    rw [hFull]
    unfold sourceNatFourierPoly sourceCircleFourierPoly
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hz
    have he:=parity_actual_B633_rank_cutoff_original434_four L (by linarith) hFamily J m hmJ nu
      hAcell hB rank cfg.q0 band slot delta freq k chi prime S gamma lFine uFine a b
      xi1 xi2 xi3 rho sigma s Y eta tw sourceSide n
      (by have hh:=(Finset.mem_Icc.mp hn).1;omega)
    rw [←he]
    rfl
  have hg:=parity_source_data_free_frequency_global434 cfg (Real.exp L) L Y Hp hL ranked
    A A hAs hAp.le psi hPsiSupport hPsiNorm ⌈A*Y⌉₊
    (if tw then sourceNativeOriginalG434 20 L else ∅)
    (if sourceSide then -(xi2-rho) else xi1+rho) (-sigma) v
  rw [hpoly] at hg
  rw [←hCarrier] at hg
  exact hg
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
/-- Genuine full-circle harmonic first/second energies and actual coupled
rank-mode amplitude, for arbitrary real Mellin and core frequencies.
The original positive carrier and complete endpoint marks remain literal.
Both active cells are inputs, but no auxiliary witness is supplied: its
existence is derived from the two original positive cell probabilities.
The common eta is universal and can be exactly the constructed arc eta. -/
def ParityB633ActualHarmonicGlobalCellEnergy434Four
    (cfg : SourceComparisonFixed434) (A L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma Kglobal Eglobal : ℝ) : Prop :=
  ∀ (eta : ℝ → ℂ),
    (∀ u : ℝ,eta u≠0 → 1/A≤u ∧ u≤A) → (∀ u : ℝ,‖eta u‖≤1) →
  ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
    (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
  ∀ (J m : ℕ) (hmJ : m ≤ J), m ≤ mmax →
  ∀ (nu : SourceOriginalProbePattern434 (sourceNativeOriginalBigType434 20 L) m),
    nu ∈ sourceOriginalTwoBlockProbePatterns434
      (sourceNativeOriginalBigBlockA434 20 L) (sourceNativeOriginalBigBlockB434 20 L) m →
  ∀ (hA hB xi : ℝ), 0<hA → 0<hB → 0<xi → hA≤1 → hB≤1 →
  ∀ (ja jb : ℤ),
    ja ∈ sourceOriginalProbeActiveCellsA434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hA xi →
    jb ∈ sourceOriginalProbeActiveCellsB434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hB xi →
  ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
  ∀ (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
    (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
  ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma s zeta : ℝ),
  ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L)≤(lFine:ℝ) →
    2 ≤ lFine → uFine ≤ 2*lFine → (uFine:ℝ) ≤ Real.exp (2*L) →
  ∀ (Qcomp : ℕ) (ca cb : Σ q : Fin Qcomp, DirichletCharacter ℂ (q.val+1)) (tw : Bool),
  let Hp:=Real.exp ((ja : ℝ)*hA)*Real.exp ((jb : ℝ)*hB)
  let Y:=Z*Hp
  let F:=sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let E:=b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let G:=b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let rank : ParityPrimitiveRankIndex434 Qcomp:=((ja,ca),(jb,cb))
  let N:=parityPositiveNaturalPositions434
    (b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L))
  let first:=sourceNatFourierPoly N
    (parityMellinFourierFirst434 s (fun n : ℕ=>eta ((n : ℝ)/Y)*
      parityActualRankEndpoint434 L hFamily J m hmJ nu hA hB rank cfg.q0 E (-(rho+xi3)) tw true n))
  let second:=sourceNatFourierPoly N (fun n : ℕ=>eta ((n : ℝ)/Y)*
    parityActualRankEndpoint434 L hFamily J m hmJ nu hA hB rank cfg.q0 G (-rho) tw false n)
  (∫ theta : AddCircle (1 : ℝ),‖first theta‖^2 ∂AddCircle.haarAddCircle)≤
    (Kglobal/Y)*L^Eglobal ∧
  (∫ theta : AddCircle (1 : ℝ),‖second theta‖^2 ∂AddCircle.haarAddCircle)≤
    Kglobal*Y*L^Eglobal ∧
  (∫ theta : AddCircle (1 : ℝ),‖star (first theta)*second theta‖
    ∂AddCircle.haarAddCircle)≤Kglobal*L^Eglobal ∧
  ‖∫ theta : AddCircle (1 : ℝ),star (first theta)*second theta*
    parityActualCellCoupledKernel434 L J m hmJ nu hA hB rank zeta Z k s theta
    ∂AddCircle.haarAddCircle‖≤Kglobal*L^Eglobal
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
/-- Construct all actual endpoint certificates and derive harmonic Y
cancellation on the complete Haar circle. Kglobal and Eglobal are fixed
before S,L,eta and every operator tuple. The original conditional-cell
kernel, with both inverse cell masses and its coupled shift/phase, remains
inside the integral; its contraction is proved. There is no frequency
cutoff, endpoint norm, kernel-smallness, supplied-auxiliary or Main-saving
hypothesis. This polynomial bound is an input for later minor/tail saving. -/
theorem parity_eventually_B633_actual_harmonic_global434_four
    (jQ mmax cm : ℕ) (CZ Carc Cchi Ck beta gamma A : ℝ)
    (hCZ : 0≤CZ) (hCk : 0≤Ck) (hcm : Ck+1≤(cm : ℝ))
    (hCarc : (cm : ℝ)≤Carc) (hCchi : (cm : ℝ)≤Cchi) (hCchiPos : 0<Cchi)
    (hbeta : 0<beta) (hgamma : 0<gamma) (hA : 64≤A) :
    let cfg:=parityComparisonFixed434 jQ mmax cm 0 0 0 CZ Carc Cchi
      hCarc hCchi hCchiPos 0 (by norm_num) (fun _=>0) (by intro j;norm_num)
    let Kg:=source_data_weight_constant434 cfg
    let Kglobal:=(A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
    let Eglobal:=2*((cfg.ea : ℝ)+(cfg.ec : ℝ)+2*cfg.C0*Real.log Kg)+16
    0<Kglobal ∧ 0≤Eglobal ∧
    ∀ S : ℝ,0<S → ∀ᶠ L : ℝ in atTop,
      (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
      jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ParityB633ActualHarmonicGlobalCellEnergy434Four cfg A L jQ mmax CZ Ck S beta gamma Kglobal Eglobal := by
  dsimp only
  let cfg:=parityComparisonFixed434 jQ mmax cm 0 0 0 CZ Carc Cchi
    hCarc hCchi hCchiPos 0 (by norm_num) (fun _=>0) (by intro j;norm_num)
  let Kg:=source_data_weight_constant434 cfg
  let Kglobal:=(A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
  let Eglobal:=2*((cfg.ea : ℝ)+(cfg.ec : ℝ)+2*cfg.C0*Real.log Kg)+16
  have hGlobal:=parity_eventually_B633_actual_global_rank_energy434_four
    jQ mmax cm CZ Carc Cchi Ck beta gamma A hCZ hCk hcm hCarc hCchi hCchiPos hbeta hgamma hA
  refine ⟨hGlobal.1,hGlobal.2.1,?_⟩
  intro S hS
  filter_upwards [hGlobal.2.2 S hS,eventually_ge_atTop (3 : ℝ)] with L hGlobalL hL
  refine ⟨hGlobalL.1,hGlobalL.2.1,?_⟩
  unfold ParityB633ActualHarmonicGlobalCellEnergy434Four
  intro eta hSupp hNorm hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
    ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s zeta
    prime lFine uFine a b hFineLow hl hu hub Qcomp ca cb tw
  obtain ⟨aux,hAux,hAuxA,hAuxB⟩:=parity_active_cells_joint_aux434 m nu
    (sourceNativeOriginalTb434 20 L) (sourceNativeOriginalVbig434 20 L)
    hAcell hB xi hhA hhB hxi ja jb ha hb
  let Hp:=Real.exp ((ja : ℝ)*hAcell)*Real.exp ((jb : ℝ)*hB)
  let Y:=Z*Hp
  let F:=sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let E:=b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let G:=b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let rank : ParityPrimitiveRankIndex434 Qcomp:=((ja,ca),(jb,cb))
  let N:=parityPositiveNaturalPositions434
    (b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L))
  let U:=fun n : ℕ=>parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0
    E (-(rho+xi3)) tw true n
  let V:=fun n : ℕ=>parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0
    G (-rho) tw false n
  let Ub:=fun n : ℕ=>(eta ((n : ℝ)/Y)/(((n : ℝ)/Y : ℝ) : ℂ))*
    parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0
      E (-(rho+xi3)-2*Real.pi*s) tw true n
  let first:=sourceNatFourierPoly N
    (parityMellinFourierFirst434 s (fun n : ℕ=>eta ((n : ℝ)/Y)*U n))
  let second:=sourceNatFourierPoly N (fun n : ℕ=>eta ((n : ℝ)/Y)*V n)
  let firstBase:=sourceNatFourierPoly N Ub
  have hLp : 0<L:=by linarith
  have hZ : 0<Z:=(mul_pos (Real.exp_pos L) (Real.rpow_pos_of_pos hLp (-CZ))).trans_le hZlo
  have hY : 0<Y:=by dsimp [Y,Hp];positivity
  have hEach (side : Bool):=
    hGlobalL.2.2 eta hSupp hNorm hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi
      hhA hhB hxi hA1 hB1 ja jb ha hb band hband slot delta freq k hk hKcap
      chi rho xi1 xi2 xi3 sigma s prime lFine uFine a b hFineLow hl hu hub
      Qcomp aux hAux hAuxA hAuxB ca cb tw side
  have hFirstBase : (∫ theta : AddCircle (1 : ℝ),‖firstBase theta‖^2
      ∂AddCircle.haarAddCircle)≤Kglobal*Y*L^Eglobal:=hEach true
  have hSecond : (∫ theta : AddCircle (1 : ℝ),‖second theta‖^2
      ∂AddCircle.haarAddCircle)≤Kglobal*Y*L^Eglobal:=hEach false
  have hFirstScale : first=(Y : ℂ)⁻¹ • firstBase:=by
    unfold first
    have heq : parityMellinFourierFirst434 s (fun n : ℕ=>eta ((n : ℝ)/Y)*U n)=
        (fun n : ℕ=>(Y : ℂ)⁻¹*Ub n):=by
      funext n
      exact parity_actual_cell_mellin_first_endpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0
        E (-(rho+xi3)) s Y hY tw true eta n
    rw [heq]
    exact parity_nat_fourier_const_mul434 N ((Y : ℂ)⁻¹) Ub
  have hFirstValue (theta : AddCircle (1 : ℝ)) : first theta=(Y : ℂ)⁻¹*firstBase theta:=by
    rw [hFirstScale]
    rfl
  have hScalar : ‖(Y : ℂ)⁻¹‖^2=(Y⁻¹)^2:=by simp [norm_inv,abs_of_pos hY]
  have hFirst : (∫ theta : AddCircle (1 : ℝ),‖first theta‖^2
      ∂AddCircle.haarAddCircle)≤(Kglobal/Y)*L^Eglobal:=by
    calc
      _=(Y⁻¹)^2*(∫ theta : AddCircle (1 : ℝ),‖firstBase theta‖^2
          ∂AddCircle.haarAddCircle):=by
        simp_rw [hFirstValue,norm_mul,mul_pow,hScalar]
        rw [integral_const_mul]
      _≤(Y⁻¹)^2*(Kglobal*Y*L^Eglobal):=
        mul_le_mul_of_nonneg_left hFirstBase (sq_nonneg _)
      _=(Kglobal/Y)*L^Eglobal:=by field_simp [hY.ne']
  have hProduct : (∫ theta : AddCircle (1 : ℝ),‖star (first theta)*second theta‖
      ∂AddCircle.haarAddCircle)≤Kglobal*L^Eglobal:=by
    apply parity_harmonic_haar_cauchy434 Y (Kglobal*L^Eglobal) hY first second
    · convert hFirst using 1 <;> ring
    · convert hSecond using 1 <;> ring
  exact ⟨hFirst,hSecond,hProduct,
    (parity_actual_coupled_circle_domination434 L J m hmJ nu hnu hAcell hB rank zeta Z k s
      first second).trans hProduct⟩
end Green64Analytic.Parity
end
end

section
open Filter Real
open scoped Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000
/-- Explicit K(A,mmax) and E(mmax) actual global corollary. It permits
choosing the minor precision from the fixed free-mark exponent before
cm/Carc, while the later cutoff width A affects only a multiplicative
constant. The same universal eta and complete genuine actual property
are retained, without a supplied auxiliary witness. -/
theorem parity_eventually_B633_actual_harmonic_global_fixed434_four
    (jQ mmax cm : ℕ) (CZ Carc Cchi Ck beta gamma A : ℝ)
    (hCZ : 0≤CZ) (hCk : 0≤Ck) (hcm : Ck+1≤(cm : ℝ))
    (hCarc : (cm : ℝ)≤Carc) (hCchi : (cm : ℝ)≤Cchi) (hCchiPos : 0<Cchi)
    (hbeta : 0<beta) (hgamma : 0<gamma) (hA : 64≤A) :
    let cfg:=parityComparisonFixed434 jQ mmax cm 0 0 0 CZ Carc Cchi
      hCarc hCchi hCchiPos 0 (by norm_num) (fun _=>0) (by intro j;norm_num)
    let Kg:=parityGlobalMarkConstant434 mmax
    let Kglobal:=(A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
    let Eglobal:=parityGlobalMarkExponent434 mmax
    0<Kglobal ∧ 0≤Eglobal ∧
    ∀ S : ℝ,0<S → ∀ᶠ L : ℝ in atTop,
      (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
      jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ParityB633ActualHarmonicGlobalCellEnergy434Four cfg A L jQ mmax CZ Ck S beta gamma Kglobal Eglobal := by
  have h:=parity_eventually_B633_actual_harmonic_global434_four
    jQ mmax cm CZ Carc Cchi Ck beta gamma A hCZ hCk hcm hCarc hCchi hCchiPos hbeta hgamma hA
  dsimp only at h ⊢
  rw [parity_global_mark_exponent_fixed434 jQ mmax cm 0 0 0 CZ Carc Cchi
    hCarc hCchi hCchiPos 0 (by norm_num) (fun _=>0) (by intro j;norm_num)] at h
  rw [parity_global_mark_constant_fixed434 jQ mmax cm 0 0 0 CZ Carc Cchi
    hCarc hCchi hCchiPos 0 (by norm_num) (fun _=>0) (by intro j;norm_num)] at h
  exact h
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
/-- The genuine fixed-rank coupled circle integral of the actual B633
endpoints. The minor coefficient contains BOTH original inverse cell
masses; it is retained linearly beside the complete major-union bound.
No auxiliary witness, endpoint energy or kernel-smallness input occurs. -/
def ParityB633ActualCoupledRankCircleBound434Four
    (cfg : SourceComparisonFixed434) (eta : ℝ → ℂ) (L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma majorSaving Karc Cfreq Ftail minorSaving Kglobal : ℝ) : Prop :=
  ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
    (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
  ∀ (J m : ℕ) (hmJ : m ≤ J), m ≤ mmax →
  ∀ (nu : SourceOriginalProbePattern434 (sourceNativeOriginalBigType434 20 L) m),
    nu ∈ sourceOriginalTwoBlockProbePatterns434
      (sourceNativeOriginalBigBlockA434 20 L) (sourceNativeOriginalBigBlockB434 20 L) m →
  ∀ (hA hB xi : ℝ), 0<hA → 0<hB → 0<xi → hA≤1 → hB≤1 →
  ∀ (ja jb : ℤ),
    ja ∈ sourceOriginalProbeActiveCellsA434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hA xi →
    jb ∈ sourceOriginalProbeActiveCellsB434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hB xi →
  ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
  ∀ (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
    (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
  ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma s : ℝ),
    |rho|≤L^Cfreq → |xi1|≤L^Cfreq → |xi2|≤L^Cfreq → |xi3|≤L^Cfreq →
    |sigma|≤L^Cfreq → |s|≤L^Ftail →
  ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L)≤(lFine:ℝ) →
    2 ≤ lFine → uFine ≤ 2*lFine → (uFine:ℝ) ≤ Real.exp (2*L) →
  ∀ (Qcomp : ℕ) (ca cb : Σ q : Fin Qcomp, DirichletCharacter ℂ (q.val+1)),
    ca∈sourceOriginalActualPrimitiveCharacters434 Qcomp →
    cb∈sourceOriginalActualPrimitiveCharacters434 Qcomp →
  ∀ tw : Bool,
  let Hp:=Real.exp ((ja : ℝ)*hA)*Real.exp ((jb : ℝ)*hB)
  let Y:=Z*Hp
  let F:=sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let E:=b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let G:=b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let rank : ParityPrimitiveRankIndex434 Qcomp:=((ja,ca),(jb,cb))
  let N:=parityPositiveNaturalPositions434
    (b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L))
  let first:=sourceNatFourierPoly N
    (parityMellinFourierFirst434 s (fun n : ℕ=>eta ((n : ℝ)/Y)*
      parityActualRankEndpoint434 L hFamily J m hmJ nu hA hB rank cfg.q0 E (-(rho+xi3)) tw true n))
  let second:=sourceNatFourierPoly N (fun n : ℕ=>eta ((n : ℝ)/Y)*
    parityActualRankEndpoint434 L hFamily J m hmJ nu hA hB rank cfg.q0 G (-rho) tw false n)
  let coeff:=sourceOriginalTwoCellCoefficient434
    (sourceOriginalProbeCellA434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hA)
    (sourceOriginalProbeCellB434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hB) ja jb
  ‖∫ theta : AddCircle (1:ℝ),
    parityActualCellCoupledKernel434 L J m hmJ nu hA hB rank (-xi3) Z k s theta*
      star (first theta)*second theta ∂AddCircle.haarAddCircle‖≤
    2*Karc*L^(2*(cfg.cm : ℝ)-majorSaving)+
      coeff*Kglobal*L^(parityGlobalMarkExponent434 mmax-minorSaving)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Quantitative bounds for the already independently defined localized
actual coupled-circle FAMILY. The global estimate is uniform over all
real frequencies. The low-frequency estimate retains a separate major
count and minor coefficient cost: BOTH inverse true cell masses appear
in the latter. No pointwise equality with the unlocalized Mellin family
is asserted, and no original Main is redefined by this proposition. -/
def ParityB633ActualCoupledCircleFamilyBounds434Four
    (cfg : SourceComparisonFixed434) (eta : ℝ → ℂ) (L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma CQ Cxi majorSaving Karc Cfreq Ftail minorSaving Kglobal : ℝ) : Prop :=
  ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
    (Z : ℝ), Real.exp L*L^(-CZ)  ≤  Z → Z  ≤  Real.exp L*L^CZ →
  ∀ (J m : ℕ) (hmJ : m ≤ J), m ≤ mmax →
  ∀ (h xi : ℝ), 0<h → h ≤ 1 → 0<xi →
  ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val=jQ →
  ∀ (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
    (k : ℤ), k≠0 → (k.natAbs : ℝ) ≤ L^Ck →
  ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma : ℝ),
  ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L) ≤ (lFine : ℝ) →
    2 ≤ lFine → uFine ≤ 2*lFine → (uFine : ℝ) ≤ Real.exp (2*L) →
  ∀ Q : ℕ,(Q : ℝ) ≤ L^CQ → xi⁻¹ ≤ L^Cxi → ∀ tw : Bool,
  let F:=sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let E:=b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let G:=b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let EF:=(m : ℝ)*(3+(Real.log 2)⁻¹)*Real.log 2
  let amplitude:=parityActualCellCoupledCircleFamily434 L hFamily J m hmJ Q h xi rho xi3 Ck Z k E G tw eta
  (∀ s : ℝ,‖amplitude s‖ ≤ Kglobal*L^(parityGlobalMarkExponent434 mmax+EF+4*CQ+2*Cxi)) ∧
  (|rho| ≤ L^Cfreq → |xi1| ≤ L^Cfreq → |xi2| ≤ L^Cfreq → |xi3| ≤ L^Cfreq →
    |sigma| ≤ L^Cfreq → ∀ s : ℝ,|s| ≤ L^Ftail →
    ‖amplitude s‖ ≤ 2*Karc*L^(2*(cfg.cm : ℝ)-majorSaving+EF+4*CQ+2*Cxi)+
      Kglobal*L^(parityGlobalMarkExponent434 mmax-minorSaving+EF+4*CQ+4*Cxi))
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal Green64FullPhysicalE
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 32000
/-- Genuine saving for the UNCHANGED existing actual r20 rank-Main
family on the original positive B654 carrier, with the ORIGINAL physical
cutoff psi. The full actual B633 core, modulus 2*natAbs(k), signed shift,
parity, operator tuple and cutoff derivative budget are displayed. The
same external Z appears once. This proposition defines only the claimed
bound, not a replacement Main functional. -/
def ParityB633ActualRankMainSaving434Four
    (L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma targetSaving Cfreq CQ Cxi Cpsi : ℝ) (Kpsi : ℕ → ℝ) : Prop :=
  ∀ (hFamily : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
    (Z : ℝ), Real.exp L*L^(-CZ) ≤ Z → Z ≤ Real.exp L*L^CZ →
  ∀ (J m : ℕ) (hmJ : m ≤ J), m ≤ mmax →
  ∀ (h xi : ℝ), 0 < h → h ≤ 1 → 0 < xi →
  ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)), band.val = jQ →
  ∀ (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
    (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^Ck →
  ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (rho xi1 xi2 xi3 sigma : ℝ),
  ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L) ≤ (lFine : ℝ) →
    2 ≤ lFine → uFine ≤ 2*lFine → (uFine : ℝ) ≤ Real.exp (2*L) →
  ∀ (Q : ℕ), (Q : ℝ) ≤ L^CQ → xi⁻¹ ≤ L^Cxi → ∀ (tw : Bool),
    |rho| ≤ L^Cfreq → |xi1| ≤ L^Cfreq → |xi2| ≤ L^Cfreq → |xi3| ≤ L^Cfreq →
    |sigma| ≤ L^Cfreq →
  ∀ (psi : ℝ → ℂ), ContDiff ℝ ∞ psi →
    (∀ u : ℝ,psi u ≠ 0 → (1/64 : ℝ) ≤ u ∧ u ≤ 64) →
    sourceLogDerivativeBudget Cpsi Kpsi L (fun u => psi (Real.exp u)) →
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let Ecore := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let Gcore := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  ‖parityActualWeightedRankMainFamily434 L hFamily J m hmJ Q h xi rho xi3 Ck Z k Ecore Gcore tw psi‖ ≤
      L^(-targetSaving) ∧
  ‖(Z : ℂ)*parityActualWeightedRankMainFamily434 L hFamily J m hmJ Q h xi rho xi3 Ck Z k Ecore Gcore tw psi‖ ≤
      Z*L^(-targetSaving)
end Green64Analytic.Parity
end
end
