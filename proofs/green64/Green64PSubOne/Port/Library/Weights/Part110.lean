module

public import Green64.Library.Weights.Part110
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part006

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Weights.Part110` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
open Green64Analytic.CorrelationMellin Green64Analytic.ShiftTwoTerminal
open Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
/-- The exact r20 canonical comparison data, including the true native
QSkip residual, extra character mask and correctly conjugated source-row
coefficient (or the target selector). The cofactor interval is applied
only after full-cell centering. The explicit row restoration cost remains
sourceB578CanonicalRowScale434; it is not discarded by this record. -/
def ParityActualComparisonCellRecords434Four
    (cfg : SourceComparisonFixed434) (L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma : ℝ) : Prop :=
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
  ∀ (chi : DirichletCharacter ℂ (2*(8*k).natAbs)) (sigma0 sigma1 v1 : ℝ),
    |sigma0|≤L^cfg.s0 → |sigma1|≤L^cfg.s1base → |v1|≤L^cfg.vexp →
  ∀ (psi : ℝ → ℂ), ContDiff ℝ ∞ psi →
    (∀ u, psi u≠0 → 1/cfg.A≤u ∧ u≤ cfg.A) →
    sourceLogDerivativeBudget cfg.Cpsi cfg.Kpsi L (fun u=>psi (Real.exp u)) →
  ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L)≤(lFine:ℝ) →
  ∀ (Qcomp : ℕ) (aux : SourceOriginalProbeAuxIndex434 m nu → ℕ),
    aux ∈ Fintype.piFinset (sourceOriginalProbeAuxPrimeSets434 m nu
      (sourceNativeOriginalTb434 20 L)) →
    sourceOriginalLiteralLogCell434 hA ja (sourceOriginalProbeDA434 m nu aux) →
    sourceOriginalLiteralLogCell434 hB jb (sourceOriginalProbeDB434 m nu aux) →
  ∀ (target : ∀g, Fin (sourceOriginalProbeFreeMarkCount434 J 1 m hmJ nu g) → ℕ) (tw sourceSide : Bool),
  let Hp := Real.exp ((ja:ℝ)*hA)*Real.exp ((jb:ℝ)*hB)
  let P := sourceNativeOriginalTb434 20 L
  let Vm := sourceNativeOriginalVbig434 20 L
  let row := sourceB578ActualPairCoef434 J 1 m hmJ nu Qcomp hA hB xi P Vm aux sourceSide target
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  ∃ data : SourceComparisonData434
      (sourceNativeOriginalTsType434 20 L hFamily) (sourceNativeOriginalBigType434 20 L)
      cfg (Real.exp L) L (Z*Hp) Hp,
    data.Z=Z ∧ data.Ncap=⌈64*(Z*Hp)⌉₊ ∧
    data.G=sourceNativeOriginalG434 20 L ∧
    data.Ptw=(if tw then sourceNativeOriginalG434 20 L else ∅) ∧
    data.S=sourceNativeOriginalS434 20 L hFamily ∧
    data.Ts=sourceNativeOriginalTs434 20 L hFamily ∧ data.Tb=P ∧
    data.Vs=sourceNativeOriginalVs434 20 L hFamily ∧
    data.Vsmall=sourceNativeOriginalVsmall434 20 L hFamily ∧ data.Vbig=Vm ∧
    data.ts=(fun _=>1) ∧ data.tb=sourceOriginalProbeFreeMarkCount434 J 1 m hmJ nu ∧
    HEq data.coef row ∧ data.k=0 ∧
    data.alpha=b629ActualFineAlpha434 prime L S gamma lFine uFine ∧
    data.lo=a ∧ data.hi=b ∧ data.alphaCut=F.alpha ∧
    data.F1=Finset.range (Fintype.card nu.1) ∧ data.F2=Finset.range (Fintype.card nu.2) ∧
    data.p1=sourceOriginalProbeIndexedPrime434 (fun z : nu.1=>aux (Sum.inl z)) ∧
    data.p2=sourceOriginalProbeIndexedPrime434 (fun z : nu.2=>aux (Sum.inr z)) ∧
    data.U1=Real.exp ((ja:ℝ)*hA) ∧ data.U2=Real.exp ((jb:ℝ)*hB) ∧
    data.primeSlot=sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L band ∧
    data.c=(fun n=>star (F.residual n)) ∧ data.C=1 ∧ data.qBase=2*(8*k).natAbs ∧
    HEq data.chi0 (chi.ringHomComp (starRingEnd ℂ)) ∧
    data.sigma0=sigma0 ∧ data.sigma1=sigma1 ∧ data.v1=v1 ∧ data.psi1=psi
end Green64Analytic.SourceBlockSieve
end
end

section
open Filter Real
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.SourceBlockSieve
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
open Green64Analytic.CorrelationMellin Green64Analytic.ShiftTwoTerminal
open Green64Analytic.Parity
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
/-- Construct the complete genuine Parity comparison data uniformly over
all active cells, all original marked rows, all QSkip Fourier data and
both parity choices. The input hypotheses are source size/regularity
conditions only. There is no existing data record, sup, norm, discrepancy,
prime-mass, cancellation or endpoint-equality assumption. -/
theorem parity_eventually_actual_comparison_data434_four
    (jQ mmax cm s0 s1 vexp : ℕ) (CZ Carc Cchi Ck Cpsi S beta gamma : ℝ)
    (hCZ : 0≤CZ) (hCk : 0≤Ck) (hcm : Ck+1≤(cm:ℝ))
    (hCarc : (cm:ℝ)≤Carc) (hCchi : (cm:ℝ)≤Cchi) (hCchiPos : 0<Cchi)
    (hCpsi : 0≤Cpsi) (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma)
    (Kpsi : ℕ → ℝ) (hKpsi : ∀j,0≤Kpsi j) :
    let cfg := parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
      hCarc hCchi hCchiPos Cpsi hCpsi Kpsi hKpsi
    ∀ᶠ L : ℝ in atTop,
      (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
      jQ ≤ sourceOriginalLiteralDepth 20 L ∧
      ParityActualComparisonCellRecords434Four cfg L jQ mmax CZ Ck S beta gamma := by
  let cfg := parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
    hCarc hCchi hCchiPos Cpsi hCpsi Kpsi hKpsi
  have hCarc0 : 0≤Carc := (Nat.cast_nonneg cm).trans hCarc
  have hScales := Filter.eventually_all.mpr
    (fun m : Fin (mmax+1) => parity_eventually_full_comparison_cell_scales434 CZ Carc m.val hCZ hCarc0)
  filter_upwards [hScales,
    parity_eventually_comparison_arc_gates434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
      hCarc hCchi hCchiPos Cpsi hCpsi Kpsi hKpsi,
    eventually_source_native_original_group_masses434 20 (by norm_num),
    parity_eventually_fixed_Q_fields434 jQ,
    b629_actual_fine_coefficient_and_rough_support434 S beta gamma hS hbeta hgamma,
    eventually_ge_atTop (max (Real.exp 2) 16)] with L hscale hArcL hmass hQ hcoeff hL
  have hL16 : 16≤L := (le_max_right _ _).trans hL
  have hL4 : 4≤L := by linarith
  have hLe2 : Real.exp 2≤L := (le_max_left _ _).trans hL
  have hL1 : 1≤L := by linarith
  have hLp : 0<L := by linarith
  refine ⟨hmass.2.1,hQ.2.1,?_⟩
  unfold ParityActualComparisonCellRecords434Four
  intro hFamily Z hZlo hZhi J m hmJ hmm nu hnu hA hB xi hhA hhB hxi hA1 hB1
    ja jb ha hb band hband slot delta freq k hk hK chi sigma0 sigma1 v1 hsigma0 hsigma1 hv1
    psi hSmooth hSupport hBudget prime lFine uFine a b hFineLow
    Qcomp aux hAux hAuxA hAuxB target tw sourceSide
  dsimp only
  let Hp := Real.exp ((ja:ℝ)*hA)*Real.exp ((jb:ℝ)*hB)
  let Y := Z*Hp
  let Ncap : ℕ := ⌈64*Y⌉₊
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  have hsc := (hscale ⟨m,by omega⟩).2 Z hZlo hZhi nu hnu hA hB xi hhA hhB hA1 hB1 ja jb ha hb
  dsimp only at hsc
  rcases hsc with ⟨hZpos,hHpos,hY4,hYstrong,hYmax,hcap,hNcap,hHband,hArcCap⟩
  have hGroups := source_B578_actual_group_counts_Cfour434 20 L hLe2 hFamily
  have hMass := hmass.2.2 hFamily
  have hG := source_native_original_G_identity434 20 L hFamily hmass.1
  have hSG : sourceNativeOriginalS434 20 L hFamily ⊆ sourceNativeOriginalG434 20 L := by
    rw [hG]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hDisj := source_native_original_small_group_disjoint434 20 L hFamily (by norm_num) hmass.1
  have hPcap := source_B578_actual_P_below_comparison_cap434 20 L Y hL4 Ncap hYstrong hcap
  have hQcap := parity_Qslot_below_comparison_cap434
    (sourceOriginalLiteralDepth 20 L) L hL1 band Y Ncap hYstrong hcap
  have hQfields := hQ.2.2 (sourceOriginalLiteralDepth 20 L) band hband
  dsimp only at hQfields
  rcases hQfields with ⟨hI,hSlot,hIBand,hLong,hSlotMin⟩
  obtain ⟨hAne,_,hBne,_⟩ := (source_original_two_block_probe_pattern_mem434
    (sourceNativeOriginalBigBlockA434 20 L) (sourceNativeOriginalBigBlockB434 20 L)
    m nu.1 nu.2).mp hnu
  let aA : nu.1 → ℕ := fun z=>aux (Sum.inl z)
  let aB : nu.2 → ℕ := fun z=>aux (Sum.inr z)
  have hFA : (Finset.range (Fintype.card nu.1)).Nonempty := by
    have hc : 0<Fintype.card nu.1 := by simpa only [Fintype.card_coe] using Finset.card_pos.mpr hAne
    exact ⟨0,Finset.mem_range.mpr hc⟩
  have hFB : (Finset.range (Fintype.card nu.2)).Nonempty := by
    have hc : 0<Fintype.card nu.2 := by simpa only [Fintype.card_coe] using Finset.card_pos.mpr hBne
    exact ⟨0,Finset.mem_range.mpr hc⟩
  have hPrA : ∀i : Fin (Fintype.card nu.1),
      sourceOriginalProbeIndexedPrime434 aA i ∈ sourceNativeOriginalTb434 20 L
        ((Fintype.equivFin nu.1).symm i).val.1 ∧
      (sourceOriginalProbeIndexedPrime434 aA i).Prime ∧
      Real.exp (L^(3/10:ℝ)) ≤ (sourceOriginalProbeIndexedPrime434 aA i:ℝ) := by
    intro i
    have hp : aA ((Fintype.equivFin nu.1).symm i) ∈ sourceNativeOriginalTb434 20 L
        ((Fintype.equivFin nu.1).symm i).val.1 :=
      (Fintype.mem_piFinset.mp hAux) (Sum.inl ((Fintype.equivFin nu.1).symm i))
    have hr := source_native_original_Tb_prime_range434 20 L _ _ hp
    simpa only [sourceOriginalProbeIndexedPrime434,dite_eq_left i.isLt] using ⟨hp,hr.1,hr.2.1⟩
  have hPrB : ∀i : Fin (Fintype.card nu.2),
      sourceOriginalProbeIndexedPrime434 aB i ∈ sourceNativeOriginalTb434 20 L
        ((Fintype.equivFin nu.2).symm i).val.1 ∧
      (sourceOriginalProbeIndexedPrime434 aB i).Prime ∧
      Real.exp (L^(3/10:ℝ)) ≤ (sourceOriginalProbeIndexedPrime434 aB i:ℝ) := by
    intro i
    have hp : aB ((Fintype.equivFin nu.2).symm i) ∈ sourceNativeOriginalTb434 20 L
        ((Fintype.equivFin nu.2).symm i).val.1 :=
      (Fintype.mem_piFinset.mp hAux) (Sum.inr ((Fintype.equivFin nu.2).symm i))
    have hr := source_native_original_Tb_prime_range434 20 L _ _ hp
    simpa only [sourceOriginalProbeIndexedPrime434,dite_eq_left i.isLt] using ⟨hp,hr.1,hr.2.1⟩
  have hCellA : Real.log (((∏i ∈ Finset.range (Fintype.card nu.1),
      sourceOriginalProbeIndexedPrime434 aA i):ℕ):ℝ) ≤
      Real.log (Real.exp ((ja:ℝ)*hA))+1 := by
    rw [source_original_probe_indexed_prime_product434,Real.log_exp]
    change Real.log (sourceOriginalProbeDA434 m nu aux:ℝ) ≤ (ja:ℝ)*hA+1
    have hu := hAuxA.2
    linarith
  have hCellB : Real.log (((∏i ∈ Finset.range (Fintype.card nu.2),
      sourceOriginalProbeIndexedPrime434 aB i):ℕ):ℝ) ≤
      Real.log (Real.exp ((jb:ℝ)*hB))+1 := by
    rw [source_original_probe_indexed_prime_product434,Real.log_exp]
    change Real.log (sourceOriginalProbeDB434 m nu aux:ℝ) ≤ (jb:ℝ)*hB+1
    have hu := hAuxB.2
    linarith
  have hAlpha : ∀ n, ‖b629ActualFineAlpha434 prime L S gamma lFine uFine n‖≤1 :=
    fun n=>(hcoeff prime lFine uFine hFineLow n).1
  have hRough : ∀ n, sourceAlphaDyadicCut
      (b629ActualFineAlpha434 prime L S gamma lFine uFine) a b n≠0 →
      SourceRoughAbove n (Real.exp (Real.sqrt L)) := by
    intro n hn
    apply (hcoeff prime lFine uFine hFineLow n).2
    intro hz
    apply hn
    simp [sourceAlphaDyadicCut,hz]
  have hQSkip : ∀ n, ‖star (F.residual n)‖≤1 := by
    intro n
    rw [norm_star]
    exact source_native_residual_norm_le_one 20 (sourceOriginalLiteralDepth 20 L) L
      (by norm_num) hLp band slot delta freq (Finset.Icc a b)
      (b629ActualFineAlpha434 prime L S gamma lFine uFine) (2*(8*k).natAbs) chi 0 0 n
  have hqfields := parity_mask_modulus_budget434_four L Ck cm (by linarith) hcm k hk hK
  let data : SourceComparisonData434
      (sourceNativeOriginalTsType434 20 L hFamily) (sourceNativeOriginalBigType434 20 L)
      cfg (Real.exp L) L Y Hp := {
    Z := Z
    hY := hY4
    hYmax := hYmax
    hH := hHpos
    hYstrong := hYstrong
    hZ := hZlo
    hYIdent := rfl
    hSmallGroups := hGroups.1
    hBigGroups := hGroups.2
    lo := a
    hi := b
    Ncap := Ncap
    alpha := b629ActualFineAlpha434 prime L S gamma lFine uFine
    hNcap := hNcap
    hCap := hcap
    hAlpha := by intro n hn; simpa [cfg,parityComparisonFixed434,sourceNativeOriginalR6Fixed434] using hAlpha n
    G := sourceNativeOriginalG434 20 L
    Ptw := if tw then sourceNativeOriginalG434 20 L else ∅
    S := sourceNativeOriginalS434 20 L hFamily
    primeSlot := sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L band
    Ts := sourceNativeOriginalTs434 20 L hFamily
    Tb := sourceNativeOriginalTb434 20 L
    Vs := sourceNativeOriginalVs434 20 L hFamily
    Vsmall := sourceNativeOriginalVsmall434 20 L hFamily
    Vbig := sourceNativeOriginalVbig434 20 L
    ts := fun _=>1
    tb := sourceOriginalProbeFreeMarkCount434 J 1 m hmJ nu
    coef := sourceB578ActualPairCoef434 J 1 m hmJ nu Qcomp hA hB xi
      (sourceNativeOriginalTb434 20 L) (sourceNativeOriginalVbig434 20 L) aux sourceSide target
    k := 0
    qBase := 2*(8*k).natAbs
    c := fun n=>star (F.residual n)
    chi0 := chi.ringHomComp (starRingEnd ℂ)
    hBase := hqfields.1
    hBaseCap := hqfields.2
    hk := by change 0+1≤1+mmax; omega
    hVs := hMass.1.1
    hts := fun _=>by change 1≤1+mmax; omega
    htb := fun g=>(source_original_probe_free_mark_cap434 J 1 m hmJ nu g).trans (by change 1+m≤1+mmax; omega)
    hVsmall := fun i=>(hMass.2.1 i).1
    hVbig := fun g=>(hMass.2.2 g).1
    hcoef := fun a=>source_B578_actual_pair_coef_norm434 J 1 m hmJ nu Qcomp hA hB xi
      (sourceNativeOriginalTb434 20 L) (sourceNativeOriginalVbig434 20 L) aux sourceSide target a hhA hhB hxi
    C := 1
    hC := by norm_num
    hCBudget := by change (1:ℝ)≤L^0; simp
    hcBound := hQSkip
    sigma0 := sigma0
    sigma1 := sigma1
    hSigma0 := hsigma0
    hSigma1 := hsigma1
    hModScale := hArcL.2.1
    hSG := hSG
    hSPrime := fun p hp=>(source_native_original_S_prime_range434 20 L hFamily p hp).1
    hSN := fun p hp=>hPcap p (hSG hp)
    hPN := hQcap
    hRough := hRough
    hGroup := fun p hp=>(source_native_original_G_bound434 20 L hL1 p hp).2
    hLong := hLong
    I := Set.Icc (Real.exp (cfg.τ*L)) (Real.exp (cfg.η*L))
    hI := hI
    hSmall := fun p hp=>(source_native_original_S_prime_range434 20 L hFamily p hp).2
    hSlot := hSlot
    hIBand := hIBand
    F1 := Finset.range (Fintype.card nu.1)
    F2 := Finset.range (Fintype.card nu.2)
    p1 := sourceOriginalProbeIndexedPrime434 aA
    p2 := sourceOriginalProbeIndexedPrime434 aB
    U1 := Real.exp ((ja:ℝ)*hA)
    U2 := Real.exp ((jb:ℝ)*hB)
    hF1 := hFA
    hF2 := hFB
    hp1 := fun i hi=>(hPrA ⟨i,Finset.mem_range.mp hi⟩).2.1.one_le
    hp2 := fun i hi=>(hPrB ⟨i,Finset.mem_range.mp hi⟩).2.1.one_le
    hmin1 := fun i hi=>(hPrA ⟨i,Finset.mem_range.mp hi⟩).2.2
    hmin2 := fun i hi=>(hPrB ⟨i,Finset.mem_range.mp hi⟩).2.2
    hU1 := Real.exp_pos _
    hU2 := Real.exp_pos _
    hcell1 := hCellA
    hcell2 := hCellB
    hHIdent := rfl
    psi1 := psi
    hSmooth := hSmooth
    hSupport := hSupport
    v1 := v1
    hv1 := hv1
    hBudget := hBudget
    hG := hG
    hParity := by cases tw <;> simp
    hTsPrime := fun i p hp=>(source_native_original_Ts_prime_range434 20 L hFamily i p hp).1
    hTbPrime := fun g p hp=>(source_native_original_Tb_prime_range434 20 L g p hp).1
    hOrigW := hArcL.2.2.1
    hOrigSmall := hArcL.2.2.2.1
    hOrigLong := hArcL.2.2.2.2
    hSlotMin := hSlotMin
    hHband := hHband
    hArcCap := hArcCap
    hDisjS := fun i p hp hpi=>Finset.disjoint_left.mp (hDisj.1 i) hp hpi
    hDisjB := fun g p hp hpg=>Finset.disjoint_left.mp (hDisj.2.1 g) hp hpg }
  refine ⟨data,?_⟩
  dsimp only [data]
  repeat' constructor
end Green64Analytic.SourceBlockSieve
end
end
