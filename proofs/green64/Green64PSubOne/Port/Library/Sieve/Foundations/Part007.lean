module

public import Green64.Library.Sieve.Foundations.Part007
public import Green64PSubOne.Port.Library.Weights.Part116

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part007` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare
open Green64Analytic.CorrelationD Green64Analytic.CorrelationMellin
open Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
/-- The original actual source contract, with one precision choice before the fine parameters. -/
theorem parity_eventually_enlarged_actual_rank_marked_arc_common_precision434_four
    (A : ℝ) (hLargeA : 64 ≤ A)
    (jQ mmax cm s0 s1 vexp : ℕ) (CZ Carc Cchi Ck Cpsi targetSaving : ℝ)
    (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck) (hcm : Ck+1 ≤ (cm:ℝ))
    (hCarc : (cm:ℝ) ≤ Carc) (hCchi : (cm:ℝ) ≤ Cchi) (hCchiPos : 0 < Cchi)
    (hCpsi : 0 ≤ Cpsi)
    (Kpsi : ℕ → ℝ) (hKpsi : ∀ j, 0 ≤ Kpsi j) :
    let cfg0 := parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
      hCarc hCchi hCchiPos Cpsi hCpsi Kpsi hKpsi
    let cfg := parityEnlargedComparisonFixed434 cfg0 A (by linarith)
    ∃ Karc : ℝ, 0 < Karc ∧ ∃ B : ℕ, ∃ S : ℝ,
      2*((B:ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
          ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ParityEnlargedActualRankComparisonCellArc434Four cfg L jQ mmax CZ Ck S beta gamma
          targetSaving Karc := by
  let cfg0 := parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
    hCarc hCchi hCchiPos Cpsi hCpsi Kpsi hKpsi
  let cfg := parityEnlargedComparisonFixed434 cfg0 A (by linarith)
  obtain ⟨Karc,hKarc,B,S,hSEq,hSB,X0,hX0,hArc⟩ :=
    parity_b629_full_marked_arc_common_precision434 cfg targetSaving
  refine ⟨Karc,hKarc,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hArc := hArc beta gamma hbeta hgamma
  have hS : 0 < S := by have := Nat.cast_nonneg (α:=ℝ) B; linarith
  have hData := parity_eventually_actual_comparison_data434_four
    jQ mmax cm s0 s1 vexp CZ Carc Cchi Ck Cpsi S beta gamma
    hCZ hCk hcm hCarc hCchi hCchiPos hCpsi hS hbeta hgamma Kpsi hKpsi
  have hCarc0 : 0 ≤ Carc := (Nat.cast_nonneg cm).trans hCarc
  have hScales := Filter.eventually_all.mpr
    (fun m : Fin (mmax+1) => parity_eventually_enlarged_comparison_cell_scales434
      A CZ Carc m.val hLargeA hCZ hCarc0)
  filter_upwards [hData,hScales,hArc,eventually_ge_atTop (max 3 (Real.log X0))]
    with L hd hscale hArcL hLarge
  have hL : 3 ≤ L := (le_max_left _ _).trans hLarge
  have hLp : 0 < L := by linarith
  have hx : X0 ≤ Real.exp L := by
    have hlog : Real.log X0 ≤ L := (le_max_right _ _).trans hLarge
    simpa only [Real.exp_log (by linarith : 0 < X0)] using Real.exp_le_exp.mpr hlog
  have hZeroBudget : sourceLogDerivativeBudget cfg0.Cpsi cfg0.Kpsi L
      (fun _ : ℝ => (0 : ℂ)) := by
    intro j u
    simpa using (mul_nonneg (cfg0.hKpsi j)
      (Real.rpow_nonneg hLp.le (cfg0.Cpsi*((j:ℝ)+1))))
  refine ⟨hd.1,hd.2.1,?_⟩
  unfold ParityEnlargedActualRankComparisonCellArc434Four
  intro hFamily Z hZlo hZhi J m hmJ hmm nu hnu hA hB xi hhA hhB hxi hA1 hB1
    ja jb ha hb band hband slot delta freq k hk hK chi sigma0 sigma1 v1 hsigma0 hsigma1 hv1
    psi hSmooth hSupport hBudget prime lFine uFine a b hFineLow hl hu hub
    Qcomp aux hAux hAuxA hAuxB ca cb tw sourceSide
  dsimp only
  obtain ⟨data,hfields⟩ := hd.2.2 hFamily Z hZlo hZhi J m hmJ hmm nu hnu
    hA hB xi hhA hhB hxi hA1 hB1 ja jb ha hb band hband slot delta freq k hk hK
    chi sigma0 sigma1 v1 hsigma0 hsigma1 hv1 (fun _ => 0) contDiff_const
    (by intro u hu; exact False.elim (hu rfl)) hZeroBudget
    prime lFine uFine a b hFineLow Qcomp aux hAux hAuxA hAuxB (fun _ _=>0) tw true
  let Hp := Real.exp ((ja:ℝ)*hA)*Real.exp ((jb:ℝ)*hB)
  let Y := Z*Hp
  have hgeo := (hscale ⟨m,by omega⟩).2 Z hZlo hZhi nu hnu hA hB xi
    hhA hhB hA1 hB1 ja jb ha hb
  dsimp only at hgeo
  obtain ⟨hz,hcap,hG,hTw,hSdata,hTs,hTb,hVs,hVm,hVb,hts,htb,hcoef,hk0,hAlpha,
    hlo,hhi,hcut,hF1,hF2,hp1,hp2,hU1,hU2,hQ,hc,hC,hq,hchi,hs0,hs1,hv,hpsi⟩ := hfields
  have hOldCap : data.Ncap ≤ ⌈A*Y⌉₊ := by
    rw [hcap]
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_right hLargeA (by have hh := data.hY; linarith)
  let enlarged : SourceComparisonData434
      (sourceNativeOriginalTsType434 20 L hFamily) (sourceNativeOriginalBigType434 20 L)
      cfg (Real.exp L) L Y Hp :=
    parityEnlargedComparisonData434 data A (by linarith) ⌈A*Y⌉₊
      hgeo.2.1 hgeo.1 hOldCap hgeo.2.2 psi hSmooth hSupport hBudget
  let rank := if sourceSide then parityFirstRankMark434 J 1 m hmJ nu hB jb cb
    else paritySecondRankMark434 J 1 m hmJ nu hA ja ca
  have hRank : ∀ marks, ‖rank marks‖ ≤ 1 := by
    intro marks
    have hh := parity_actual_rank_mark_norm434 J 1 m hmJ nu hA hB ja jb ca cb marks
    cases sourceSide
    · exact hh.2
    · exact hh.1
  let ranked : SourceComparisonData434
      (sourceNativeOriginalTsType434 20 L hFamily) (sourceNativeOriginalBigType434 20 L)
      cfg (Real.exp L) L Y Hp :=
    { enlarged with
      tb := sourceOriginalProbeFreeMarkCount434 J 1 m hmJ nu
      coef := rank
      htb := fun g => (source_original_probe_free_mark_cap434 J 1 m hmJ nu g).trans
        (by change 1+m ≤ 1+mmax; omega)
      hcoef := hRank }
  refine ⟨ranked,?_,?_,?_⟩
  · exact ⟨hz,rfl,hG,hTw,hSdata,hTs,hTb,hVs,hVm,hVb,hts,rfl,HEq.rfl,hk0,hAlpha,
      hlo,hhi,hcut,hF1,hF2,hp1,hp2,hU1,hU2,hQ,hc,hC,hq,hchi,hs0,hs1,hv,rfl⟩
  · dsimp only [ranked,enlarged,parityEnlargedComparisonData434,
      SourceComparisonData434.endpoint,SourceComparisonData434.cutoff]
    simp only [hv]
    congr 1
  · intro eps den h hden hDenCap
    exact hArcL (Real.exp L) hx (Real.log_exp L).symm hL prime lFine uFine
      hl hu hFineLow hub _ _ ranked hAlpha eps den h hden hDenCap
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
/-- The original actual source contract, with one precision choice before the fine parameters. -/
theorem parity_eventually_constructed_actual_rank_marked_arc_common_precision434_four
    (jQ mmax cm s0 s1 vexp : ℕ) (CZ Carc Cchi Ck targetSaving : ℝ)
    (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck) (hcm : Ck+1 ≤ (cm:ℝ))
    (hCarc : (cm:ℝ) ≤ Carc) (hCchi : (cm:ℝ) ≤ Cchi) (hCchiPos : 0 < Cchi) :
    ∃ (A : ℝ) (hA : 64 ≤ A) (eta : ℝ → ℂ),
      ContDiff ℝ ∞ eta ∧
      (∀ u : ℝ, eta u≠0 → 1/A≤u ∧ u≤A) ∧
      (∀ u ∈ Set.Icc (1/128 : ℝ) (64*Real.exp 2+1), eta u=1) ∧
      (∀ u : ℝ, ‖eta u‖≤1) ∧
      ∃ (K : ℕ → ℝ) (hK : ∀ j, 0≤K j),
        (∀ L : ℝ,
          sourceLogDerivativeBudget 0 K L (fun u : ℝ => eta (Real.exp u)) ∧
          sourceLogDerivativeBudget 0 K L
            (fun u : ℝ => eta (Real.exp u)/(Real.exp u : ℂ))) ∧
        let cfg0 := parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
          hCarc hCchi hCchiPos 0 (by norm_num) K hK
        let cfg := parityEnlargedComparisonFixed434 cfg0 A (by linarith)
        ∃ Karc : ℝ, 0 < Karc ∧ ∃ B : ℕ, ∃ S : ℝ,
          2*((B:ℝ)+1)+3 < S ∧
          ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
          ∀ᶠ L : ℝ in atTop,
            (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
            jQ ≤ sourceOriginalLiteralDepth 20 L ∧
            ParityConstructedActualRankComparisonCellArc434Four cfg eta L jQ mmax CZ Ck S beta gamma
              targetSaving Karc := by
  obtain ⟨A,hA,eta,hs,hSupp,hOne,hNorm,hsInv,hSuppInv,K,hK,hBudgets⟩ :=
    parity_fixed_rank_cutoff_pair_budget434
  refine ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,?_⟩
  obtain ⟨Karc,hKarc,B,S,hSB,hArc⟩ := parity_eventually_enlarged_actual_rank_marked_arc_common_precision434_four
    A hA jQ mmax cm s0 s1 vexp CZ Carc Cchi Ck 0 targetSaving
    hCZ hCk hcm hCarc hCchi hCchiPos (by norm_num) K hK
  refine ⟨Karc,hKarc,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hArc := hArc beta gamma hbeta hgamma
  filter_upwards [hArc] with L hArcL
  refine ⟨hArcL.1,hArcL.2.1,?_⟩
  unfold ParityConstructedActualRankComparisonCellArc434Four
  intro hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
    ja jb ha hb band hband slot delta freq k hk hKcap chi sigma0 sigma1 v1 hsigma0 hsigma1 hv1
    prime lFine uFine a b hFineLow hl hu hub
    Qcomp aux hAux hAuxA hAuxB ca cb tw sourceSide
  let psi : ℝ → ℂ := if sourceSide then (fun u => eta u/(u : ℂ)) else eta
  have hPsiSmooth : ContDiff ℝ ∞ psi := by
    cases sourceSide
    · exact hs
    · exact hsInv
  have hPsiSupport : ∀ u : ℝ, psi u≠0 → 1/A≤u ∧ u≤A := by
    cases sourceSide
    · exact hSupp
    · exact hSuppInv
  have hPsiBudget : sourceLogDerivativeBudget 0 K L (fun u : ℝ => psi (Real.exp u)) := by
    cases sourceSide
    · exact (hBudgets L).1
    · exact (hBudgets L).2
  exact hArcL.2.2 hFamily Z hZlo hZhi J m hmJ hmm nu hnu
    hAcell hB xi hhA hhB hxi hA1 hB1 ja jb ha hb band hband slot delta freq k hk hKcap
    chi sigma0 sigma1 v1 hsigma0 hsigma1 hv1 psi hPsiSmooth hPsiSupport hPsiBudget
    prime lFine uFine a b hFineLow hl hu hub Qcomp aux hAux hAuxA hAuxB ca cb tw sourceSide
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
/-- The original actual source contract, with one precision choice before the fine parameters. -/
theorem parity_eventually_B633_actual_rank_marked_arc_common_precision434_four
    (jQ mmax cm : ℕ) (CZ Carc Cchi Ck targetSaving Cfreq Ftail : ℝ)
    (hCZ : 0≤CZ) (hCk : 0≤Ck) (hcm : Ck+1≤(cm : ℝ))
    (hCarc : (cm : ℝ)≤Carc) (hCchi : (cm : ℝ)≤Cchi) (hCchiPos : 0<Cchi) :
    let s0:=⌈Cfreq+1⌉₊
    let s1:=⌈Cfreq⌉₊
    let vexp:=⌈max Cfreq Ftail+1⌉₊
    ∃ (A : ℝ) (hA : 64≤A) (eta : ℝ → ℂ),
      ContDiff ℝ ∞ eta ∧
      (∀ u : ℝ,eta u≠0 → 1/A≤u ∧ u≤A) ∧
      (∀ u∈Set.Icc (1/128 : ℝ) (64*Real.exp 2+1),eta u=1) ∧
      (∀ u : ℝ,‖eta u‖≤1) ∧
      ∃ (K : ℕ → ℝ) (hK : ∀ j,0≤K j),
        (∀ L : ℝ,
          sourceLogDerivativeBudget 0 K L (fun u : ℝ=>eta (Real.exp u)) ∧
          sourceLogDerivativeBudget 0 K L
            (fun u : ℝ=>eta (Real.exp u)/(Real.exp u : ℂ))) ∧
        let cfg0:=parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
          hCarc hCchi hCchiPos 0 (by norm_num) K hK
        let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
        ∃ Karc : ℝ,0<Karc ∧ ∃ B : ℕ,∃ S : ℝ,
          2*((B : ℝ)+1)+3<S ∧
          ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
          ∀ᶠ L : ℝ in atTop,
            (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
            jQ ≤ sourceOriginalLiteralDepth 20 L ∧
            ParityB633ActualRankCellArc434Four cfg eta L jQ mmax CZ Ck S beta gamma
              targetSaving Karc Cfreq Ftail := by
  dsimp only
  let s0:=⌈Cfreq+1⌉₊
  let s1:=⌈Cfreq⌉₊
  let vexp:=⌈max Cfreq Ftail+1⌉₊
  obtain ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,Karc,hKarc,B,S,hSB,hArc⟩ :=
    parity_eventually_constructed_actual_rank_marked_arc_common_precision434_four
      jQ mmax cm s0 s1 vexp CZ Carc Cchi Ck targetSaving
      hCZ hCk hcm hCarc hCchi hCchiPos
  refine ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,Karc,hKarc,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hArc := hArc beta gamma hbeta hgamma
  let cfg0:=parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
    hCarc hCchi hCchiPos 0 (by norm_num) K hK
  let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
  filter_upwards [hArc,eventually_ge_atTop (2+2*Real.pi)] with L hArcL hLlarge
  refine ⟨hArcL.1,hArcL.2.1,?_⟩
  unfold ParityB633ActualRankCellArc434Four
  intro hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
    ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s
    hrho hxi1 hxi2 hxi3 hsigma hsTail prime lFine uFine a b hFineLow hl hu hub
    Qcomp aux hAux hAuxA hAuxB ca cb tw sourceSide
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
  have hf:=parity_B633_mellin_frequency_bounds434 L Cfreq Ftail s0 s1 vexp hLlarge
    (Nat.le_ceil _) (Nat.le_ceil _) (Nat.le_ceil _)
    rho xi1 xi2 xi3 sigma s hrho hxi1 hxi2 hxi3 hsigma hsTail
  have hSigma0 : |if sourceSide then -(xi2-rho) else xi1+rho|≤L^cfg.s0 := by
    cases sourceSide
    · exact hf.2.1
    · exact hf.1
  have hSigma1 : |-sigma|≤L^cfg.s1base := hf.2.2.1
  have hV : |v|≤L^cfg.vexp := by
    cases sourceSide
    · exact hf.2.2.2.2
    · exact hf.2.2.2.1
  obtain ⟨data,hd,he,hArcData⟩ := hArcL.2.2 hFamily Z hZlo hZhi J m hmJ hmm nu hnu
    hAcell hB xi hhA hhB hxi hA1 hB1 ja jb ha hb band hband slot delta freq k hk hKcap
    chi (if sourceSide then -(xi2-rho) else xi1+rho) (-sigma) v hSigma0 hSigma1 hV
    prime lFine uFine a b hFineLow hl hu hub Qcomp aux hAux hAuxA hAuxB ca cb tw sourceSide
  have hcap : data.Ncap=⌈cfg.A*Y⌉₊ := hd.2.1
  have hparity : data.Ptw=(if tw then sourceNativeOriginalG434 20 L else ∅) := hd.2.2.2.1
  have hSupport : data.support=
      (Finset.Icc 1 ⌈cfg.A*Y⌉₊).image (fun n : ℕ=>(n : ℤ)) := by
    unfold SourceComparisonData434.support
    rw [hcap]
  have hL : 1<L := by linarith [Real.pi_pos]
  have hcoeff (n : ℕ) (hn : 0<n) :
      sourceSignedCoefficients434 data.Ptw true data.endpoint (n : ℤ)=
        psi ((n : ℝ)/Y)*
          parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0 core v tw sourceSide n := by
    rw [hparity,he]
    exact (parity_actual_B633_rank_cutoff_original434_four L hL hFamily J m hmJ nu hAcell hB rank cfg.q0
      band slot delta freq k chi prime S gamma lFine uFine a b xi1 xi2 xi3 rho sigma s Y eta
      tw sourceSide n hn).symm
  have hpoly : sourceCircleFourierPoly data.support
      (sourceSignedCoefficients434 data.Ptw true data.endpoint)=
      sourceCircleFourierPoly ((Finset.Icc 1 ⌈cfg.A*Y⌉₊).image (fun n : ℕ=>(n : ℤ)))
        (fun z : ℤ=>psi ((z.toNat : ℝ)/Y)*
          parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0 core v tw sourceSide z.toNat) := by
    rw [hSupport]
    unfold sourceCircleFourierPoly
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hz
    rw [hcoeff n (by have hh:=(Finset.mem_Icc.mp hn).1;omega)]
    rfl
  dsimp only
  intro den h hden hdenCap
  have hh:=hArcData true den h hden hdenCap
  rw [hpoly] at hh
  exact hh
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
/-- The original actual source contract, with one precision choice before the fine parameters. -/
theorem parity_eventually_B633_actual_harmonic_rank_arc_common_precision434_four
    (jQ mmax cm : ℕ) (CZ Carc Cchi Ck targetSaving Cfreq Ftail : ℝ)
    (hCZ : 0≤CZ) (hCk : 0≤Ck) (hcm : Ck+1≤(cm : ℝ))
    (hCarc : (cm : ℝ)≤Carc) (hCchi : (cm : ℝ)≤Cchi) (hCchiPos : 0<Cchi) :
    let s0:=⌈Cfreq+1⌉₊
    let s1:=⌈Cfreq⌉₊
    let vexp:=⌈max Cfreq Ftail+1⌉₊
    ∃ (A : ℝ) (hA : 64≤A) (eta : ℝ → ℂ),
      ContDiff ℝ ∞ eta ∧
      (∀ u : ℝ,eta u≠0 → 1/A≤u ∧ u≤A) ∧
      (∀ u∈Set.Icc (1/128 : ℝ) (64*Real.exp 2+1),eta u=1) ∧
      (∀ u : ℝ,‖eta u‖≤1) ∧
      ∃ (K : ℕ → ℝ) (hK : ∀ j,0≤K j),
        (∀ L : ℝ,
          sourceLogDerivativeBudget 0 K L (fun u : ℝ=>eta (Real.exp u)) ∧
          sourceLogDerivativeBudget 0 K L
            (fun u : ℝ=>eta (Real.exp u)/(Real.exp u : ℂ))) ∧
        let cfg0:=parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
          hCarc hCchi hCchiPos 0 (by norm_num) K hK
        let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
        ∃ Karc : ℝ,0<Karc ∧ ∃ B : ℕ,∃ S : ℝ,
          2*((B : ℝ)+1)+3<S ∧
          ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
          ∀ᶠ L : ℝ in atTop,
            (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
            jQ ≤ sourceOriginalLiteralDepth 20 L ∧
            ParityB633ActualHarmonicRankCellArc434Four cfg eta L jQ mmax CZ Ck S beta gamma
              targetSaving Karc Cfreq Ftail := by
  dsimp only
  let s0:=⌈Cfreq+1⌉₊
  let s1:=⌈Cfreq⌉₊
  let vexp:=⌈max Cfreq Ftail+1⌉₊
  obtain ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,Karc,hKarc,B,S,hSB,hArc⟩ :=
    parity_eventually_B633_actual_rank_marked_arc_common_precision434_four jQ mmax cm CZ Carc Cchi Ck
      targetSaving Cfreq Ftail hCZ hCk hcm hCarc hCchi hCchiPos
  refine ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,Karc,hKarc,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hArc := hArc beta gamma hbeta hgamma
  let cfg0:=parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
    hCarc hCchi hCchiPos 0 (by norm_num) K hK
  let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
  have hCarc0 : 0≤Carc:=(Nat.cast_nonneg cm).trans hCarc
  have hScales:=Filter.eventually_all.mpr
    (fun m : Fin (mmax+1)=>parity_eventually_enlarged_comparison_cell_scales434
      A CZ Carc m.val hA hCZ hCarc0)
  filter_upwards [hArc,hScales] with L hArcL hscale
  refine ⟨hArcL.1,hArcL.2.1,?_⟩
  unfold ParityB633ActualHarmonicRankCellArc434Four
  intro hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
    ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s
    hrho hxi1 hxi2 hxi3 hsigma hsTail prime lFine uFine a b hFineLow hl hu hub
    Qcomp aux hAux hAuxA hAuxB ca cb tw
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
  let M:=Finset.Icc 1 ⌈A*Y⌉₊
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
  let firstBase:=sourceNatFourierPoly M Ub
  let secondBase:=sourceNatFourierPoly M (fun n : ℕ=>eta ((n : ℝ)/Y)*V n)
  have hgeo:=(hscale ⟨m,by omega⟩).2 Z hZlo hZhi nu hnu hAcell hB xi
    hhA hhB hA1 hB1 ja jb ha hb
  have hL2 : 2≤L:=(hscale ⟨m,by omega⟩).1
  have hLp : 0<L:=by linarith
  have hZ : 0<Z:=(mul_pos (Real.exp_pos L) (Real.rpow_pos_of_pos hLp (-CZ))).trans_le hZlo
  have hY : 0<Y:=by dsimp [Y,Hp]; positivity
  have hAs : 1≤A:=by linarith
  have hCap : (⌈A*Y⌉₊ : ℝ)≤Real.exp (2*L):=by
    calc
      _≤(Real.exp L)^2:=hgeo.2.1
      _=Real.exp (2*L):=by rw [pow_two,←Real.exp_add];congr 1;ring
  have hFirstScale : first=(Y : ℂ)⁻¹ • firstBase:=by
    unfold first
    rw [parity_actual_cell_mellin_first_carrier434 J Ck L hLp A Y hAs hY eta hSupp hCap U s]
    have heq : parityMellinFourierFirst434 s (fun n : ℕ=>eta ((n : ℝ)/Y)*U n)=
        (fun n : ℕ=>(Y : ℂ)⁻¹*Ub n):=by
      funext n
      exact parity_actual_cell_mellin_first_endpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0
        E (-(rho+xi3)) s Y hY tw true eta n
    rw [heq]
    exact parity_nat_fourier_const_mul434 M ((Y : ℂ)⁻¹) Ub
  have hSecondCarrier : second=secondBase:=
    parity_actual_cell_fourier_carrier434 J Ck L hLp A Y hAs hY eta hSupp hCap V
  dsimp only
  intro den h hden hdenCap
  let angle:=fun theta : ℝ=>(((h : ℝ)/(den : ℝ)+theta : ℝ) : AddCircle (1 : ℝ))
  let R:=L^cfg.Carc/Hp
  have hFirstBase : (∫ theta in {theta : ℝ | |theta|≤R},‖firstBase (angle theta)‖^2)≤
      Karc*Y*L^(-targetSaving):=
    hArcL.2.2 hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
      ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s
      hrho hxi1 hxi2 hxi3 hsigma hsTail prime lFine uFine a b hFineLow hl hu hub
      Qcomp aux hAux hAuxA hAuxB ca cb tw true den h hden hdenCap
  have hSecondBase : (∫ theta in {theta : ℝ | |theta|≤R},‖secondBase (angle theta)‖^2)≤
      Karc*Y*L^(-targetSaving):=
    hArcL.2.2 hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
      ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s
      hrho hxi1 hxi2 hxi3 hsigma hsTail prime lFine uFine a b hFineLow hl hu hub
      Qcomp aux hAux hAuxA hAuxB ca cb tw false den h hden hdenCap
  have hFirstValue (theta : ℝ) : first (angle theta)=(Y : ℂ)⁻¹*firstBase (angle theta):=by
    rw [hFirstScale]
    rfl
  have hFirst : (∫ theta in {theta : ℝ | |theta|≤R},‖first (angle theta)‖^2)≤
      (Karc/Y)*L^(-targetSaving):=by
    calc
      _=(Y⁻¹)^2*(∫ theta in {theta : ℝ | |theta|≤R},‖firstBase (angle theta)‖^2):=by
        simp_rw [hFirstValue]
        exact parity_harmonic_arc_energy_scale434 Y R hY (fun theta=>firstBase (angle theta))
      _≤(Y⁻¹)^2*(Karc*Y*L^(-targetSaving)):=
        mul_le_mul_of_nonneg_left hFirstBase (sq_nonneg _)
      _=(Karc/Y)*L^(-targetSaving):=by field_simp [hY.ne']
  have hSecond : (∫ theta in {theta : ℝ | |theta|≤R},‖second (angle theta)‖^2)≤
      Karc*Y*L^(-targetSaving):=by simpa only [hSecondCarrier] using hSecondBase
  refine ⟨hFirst,hSecond,?_⟩
  have hangle : Continuous angle:=by fun_prop
  have hfirst : Continuous (fun theta=>first (angle theta)):=first.continuous.comp hangle
  have hsecond : Continuous (fun theta=>second (angle theta)):=second.continuous.comp hangle
  apply parity_harmonic_arc_cauchy434 Y (Karc*L^(-targetSaving)) R hY
    (fun theta=>first (angle theta)) (fun theta=>second (angle theta)) hfirst hsecond
  · convert hFirst using 1 <;> ring
  · convert hSecond using 1 <;> ring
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
/-- The original actual source contract, with one precision choice before the fine parameters. -/
theorem parity_eventually_B633_actual_harmonic_circle_major_common_precision434_four
    (jQ mmax cm : ℕ) (CZ Carc Cchi Ck targetSaving Cfreq Ftail : ℝ)
    (hCZ : 0≤CZ) (hCk : 0≤Ck) (hcm : Ck+1≤(cm : ℝ))
    (hCarc : (cm : ℝ)≤Carc) (hCchi : (cm : ℝ)≤Cchi) (hCchiPos : 0<Cchi) :
    let s0:=⌈Cfreq+1⌉₊
    let s1:=⌈Cfreq⌉₊
    let vexp:=⌈max Cfreq Ftail+1⌉₊
    ∃ (A : ℝ) (hA : 64≤A) (eta : ℝ → ℂ),
      ContDiff ℝ ∞ eta ∧
      (∀ u : ℝ,eta u≠0 → 1/A≤u ∧ u≤A) ∧
      (∀ u∈Set.Icc (1/128 : ℝ) (64*Real.exp 2+1),eta u=1) ∧
      (∀ u : ℝ,‖eta u‖≤1) ∧
      ∃ (K : ℕ → ℝ) (hK : ∀ j,0≤K j),
        (∀ L : ℝ,
          sourceLogDerivativeBudget 0 K L (fun u : ℝ=>eta (Real.exp u)) ∧
          sourceLogDerivativeBudget 0 K L
            (fun u : ℝ=>eta (Real.exp u)/(Real.exp u : ℂ))) ∧
        let cfg0:=parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
          hCarc hCchi hCchiPos 0 (by norm_num) K hK
        let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
        ∃ Karc : ℝ,0<Karc ∧ ∃ B : ℕ,∃ S : ℝ,
          2*((B : ℝ)+1)+3<S ∧
          ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
          ∀ᶠ L : ℝ in atTop,
            (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
            jQ ≤ sourceOriginalLiteralDepth 20 L ∧
            ParityB633ActualHarmonicRankCellCircleMajor434Four cfg eta L jQ mmax CZ Ck S beta gamma
              targetSaving Karc Cfreq Ftail := by
  dsimp only
  let s0:=⌈Cfreq+1⌉₊
  let s1:=⌈Cfreq⌉₊
  let vexp:=⌈max Cfreq Ftail+1⌉₊
  obtain ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,Karc,hKarc,B,S,hSB,hArc⟩ :=
    parity_eventually_B633_actual_harmonic_rank_arc_common_precision434_four jQ mmax cm CZ Carc Cchi Ck
      targetSaving Cfreq Ftail hCZ hCk hcm hCarc hCchi hCchiPos
  refine ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,Karc,hKarc,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hArc := hArc beta gamma hbeta hgamma
  let cfg0:=parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
    hCarc hCchi hCchiPos 0 (by norm_num) K hK
  let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
  have hCarc0 : 0≤Carc:=(Nat.cast_nonneg cm).trans hCarc
  have hScales:=Filter.eventually_all.mpr
    (fun m : Fin (mmax+1)=>parity_eventually_full_comparison_cell_scales434
      CZ (Carc+1) m.val hCZ (by linarith))
  filter_upwards [hArc,hScales] with L hArcL hscale
  refine ⟨hArcL.1,hArcL.2.1,?_⟩
  unfold ParityB633ActualHarmonicRankCellCircleMajor434Four
  intro hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
    ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s
    hrho hxi1 hxi2 hxi3 hsigma hsTail prime lFine uFine a b hFineLow hl hu hub
    Qcomp aux hAux hAuxA hAuxB ca cb tw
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
  let first:=sourceNatFourierPoly N
    (parityMellinFourierFirst434 s (fun n : ℕ=>eta ((n : ℝ)/Y)*
      parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0 E (-(rho+xi3)) tw true n))
  let second:=sourceNatFourierPoly N (fun n : ℕ=>eta ((n : ℝ)/Y)*
    parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0 G (-rho) tw false n)
  have hgeo:=(hscale ⟨m,by omega⟩).2 Z hZlo hZhi nu hnu hAcell hB xi
    hhA hhB hA1 hB1 ja jb ha hb
  have hL2 : 2≤L:=(hscale ⟨m,by omega⟩).1
  have hLp : 0<L:=by linarith
  have hL1 : 1≤L:=by linarith
  have hHp : 0<Hp:=by dsimp [Hp];positivity
  have hY : 0<Y:=mul_pos hgeo.1 hHp
  have hBand : 2≤Hp/L^(Carc+1):=hgeo.2.2.2.2.2.2.2.1
  have hRad:=parity_arc_radius_half_of_power_band434 L Hp Carc hL2 hHp hBand
  dsimp only
  intro Qmajor hQ
  let major:=sourceCircleRationalArcs434 Qmajor (L^cfg.Carc/Hp)
  have hQreal : (Qmajor : ℝ)≤L^(cfg.cm : ℝ):=by
    simpa only [Real.rpow_natCast] using hQ
  have hEach (den h : ℕ) (hd : 0<den) (hdQ : den≤Qmajor) :=
    hArcL.2.2 hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
      ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s
      hrho hxi1 hxi2 hxi3 hsigma hsTail prime lFine uFine a b hFineLow hl hu hub
      Qcomp aux hAux hAuxA hAuxB ca cb tw den h hd
      ((show (den : ℝ)≤Qmajor by exact_mod_cast hdQ).trans hQ)
  change (∫ theta in major,‖first theta‖^2 ∂AddCircle.haarAddCircle)≤
      (2*Karc/Y)*L^(2*(cfg.cm : ℝ)-targetSaving) ∧
    (∫ theta in major,‖second theta‖^2 ∂AddCircle.haarAddCircle)≤
      2*Karc*Y*L^(2*(cfg.cm : ℝ)-targetSaving) ∧
    (∫ theta in major,‖star (first theta)*second theta‖ ∂AddCircle.haarAddCircle)≤
      2*Karc*L^(2*(cfg.cm : ℝ)-targetSaving)
  refine ⟨?_,?_,?_⟩
  · have hFirst := source_circle_major_arc_saving434 Qmajor first Hp cfg.Carc
      (cfg.cm : ℝ) targetSaving Karc L Y⁻¹ hL1 (Nat.cast_nonneg _) hKarc.le
      (inv_nonneg.mpr hY.le) hQreal hRad.1 hRad.2 (fun den h hd hdQ hhd => by
        have hi := (hEach den h hd hdQ).1
        change (∫ theta in {theta : ℝ | |theta|≤L^cfg.Carc/Hp},
          ‖first (((h : ℝ)/(den : ℝ)+theta : ℝ) : AddCircle (1 : ℝ))‖^2)≤
          (Karc/Y)*L^(-targetSaving) at hi
        simpa only [div_eq_mul_inv] using hi)
    simpa only [major,div_eq_mul_inv,mul_assoc] using hFirst
  · exact source_circle_major_arc_saving434 Qmajor second Hp cfg.Carc
      (cfg.cm : ℝ) targetSaving Karc L Y hL1 (Nat.cast_nonneg _) hKarc.le hY.le
      hQreal hRad.1 hRad.2 (fun den h hd hdQ hhd => (hEach den h hd hdQ).2.1)
  · exact parity_circle_rational_product_saving434 Qmajor first second Hp cfg.Carc
      (cfg.cm : ℝ) targetSaving Karc L hL1 (Nat.cast_nonneg _) hKarc.le
      hQreal hRad.1 hRad.2 (fun den h hd hdQ hhd => (hEach den h hd hdQ).2.2)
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
/-- The original actual source contract, with one precision choice before the fine parameters. -/
theorem parity_eventually_B633_actual_coupled_circle_bound_common_precision434_four
    (jQ mmax cm : ℕ)
    (CZ Carc Cchi Ck majorSaving Cfreq Ftail minorSaving D : ℝ)
    (hCZ : 0≤CZ) (hCk : 0≤Ck) (hD : 0≤D)
    (hMinorSaving : 2*minorSaving+2+2*(parityCellKernelMomentExponent434 mmax : ℝ)≤D)
    (hcm : Ck+D+3≤(cm : ℝ))
    (hCarc : (cm : ℝ)≤Carc) (hCchi : (cm : ℝ)≤Cchi) (hCchiPos : 0<Cchi)
    (hMinorArc : D+2≤Carc) :
    let s0:=⌈Cfreq+1⌉₊
    let s1:=⌈Cfreq⌉₊
    let vexp:=⌈max Cfreq Ftail+1⌉₊
    let gcfg:=parityComparisonFixed434 jQ mmax cm 0 0 0 CZ Carc Cchi
      hCarc hCchi hCchiPos 0 (by norm_num) (fun _=>0) (by intro j;norm_num)
    ∃ (A : ℝ) (hA : 64≤A) (eta : ℝ → ℂ),
      ContDiff ℝ ∞ eta ∧
      (∀ u : ℝ,eta u≠0 → 1/A≤u ∧ u≤A) ∧
      (∀ u∈Set.Icc (1/128 : ℝ) (64*Real.exp 2+1),eta u=1) ∧
      (∀ u : ℝ,‖eta u‖≤1) ∧
      ∃ (K : ℕ → ℝ) (hK : ∀ j,0≤K j),
        (∀ L : ℝ,
          sourceLogDerivativeBudget 0 K L (fun u : ℝ=>eta (Real.exp u)) ∧
          sourceLogDerivativeBudget 0 K L
            (fun u : ℝ=>eta (Real.exp u)/(Real.exp u : ℂ))) ∧
        let cfg0:=parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
          hCarc hCchi hCchiPos 0 (by norm_num) K hK
        let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
        let Kg:=parityGlobalMarkConstant434 mmax
        let Kglobal:=(A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
        0<Kglobal ∧ 0≤parityGlobalMarkExponent434 mmax ∧
        ∃ Karc : ℝ,0<Karc ∧ ∃ B : ℕ,∃ S : ℝ,
          2*((B : ℝ)+1)+3<S ∧
          ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
          ∀ᶠ L : ℝ in atTop,
            (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
            jQ ≤ sourceOriginalLiteralDepth 20 L ∧
            ParityB633ActualHarmonicGlobalCellEnergy434Four gcfg A L jQ mmax CZ Ck S beta gamma
              Kglobal (parityGlobalMarkExponent434 mmax) ∧
            ParityB633ActualCoupledRankCircleBound434Four cfg eta L jQ mmax CZ Ck S beta gamma
              majorSaving Karc Cfreq Ftail minorSaving Kglobal := by
  dsimp only
  have hcm0 : Ck+1≤(cm : ℝ):=by linarith
  obtain ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,Karc,hKarc,B,S,hSB,hArc⟩ :=
    parity_eventually_B633_actual_harmonic_circle_major_common_precision434_four jQ mmax cm CZ Carc Cchi Ck
      majorSaving Cfreq Ftail hCZ hCk hcm0 hCarc hCchi hCchiPos
  have hGlobalFixed:=parity_eventually_B633_actual_harmonic_global_fixed434_four
    jQ mmax cm CZ Carc Cchi Ck 1 1 A hCZ hCk hcm0 hCarc hCchi hCchiPos (by norm_num) (by norm_num) hA
  have hMinor:=parity_eventually_actual_cell_coupled_minor_saving434
    mmax minorSaving D Carc hD hMinorSaving hMinorArc
  refine ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,hGlobalFixed.1,hGlobalFixed.2.1,
    Karc,hKarc,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hArc := hArc beta gamma hbeta hgamma
  have hGlobal:=parity_eventually_B633_actual_harmonic_global_fixed434_four
    jQ mmax cm CZ Carc Cchi Ck beta gamma A hCZ hCk hcm0 hCarc hCchi hCchiPos hbeta hgamma hA
  have hSpos : 0<S:=by nlinarith [show (0 : ℝ) ≤ (B : ℝ) from Nat.cast_nonneg B]
  let cfg0:=parityComparisonFixed434 jQ mmax cm ⌈Cfreq+1⌉₊ ⌈Cfreq⌉₊
    ⌈max Cfreq Ftail+1⌉₊ CZ Carc Cchi hCarc hCchi hCchiPos 0 (by norm_num) K hK
  let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
  let Kg:=parityGlobalMarkConstant434 mmax
  let Kglobal:=(A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
  filter_upwards [hArc,hGlobal.2.2 S hSpos,hMinor,eventually_ge_atTop (2 : ℝ)]
    with L hArcL hGlobalL hMinorL hL
  refine ⟨hArcL.1,hArcL.2.1,hGlobalL.2.2,?_⟩
  unfold ParityB633ActualCoupledRankCircleBound434Four
  intro hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
    ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s
    hrho hxi1 hxi2 hxi3 hsigma hsTail prime lFine uFine a b hFineLow hl hu hub
    Qcomp ca cb hca hcb tw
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
  let first:=sourceNatFourierPoly N
    (parityMellinFourierFirst434 s (fun n : ℕ=>eta ((n : ℝ)/Y)*
      parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0 E (-(rho+xi3)) tw true n))
  let second:=sourceNatFourierPoly N (fun n : ℕ=>eta ((n : ℝ)/Y)*
    parityActualRankEndpoint434 L hFamily J m hmJ nu hAcell hB rank cfg.q0 G (-rho) tw false n)
  let coeff:=sourceOriginalTwoCellCoefficient434
    (sourceOriginalProbeCellA434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hAcell)
    (sourceOriginalProbeCellB434 m (sourceNativeOriginalTb434 20 L)
      (sourceNativeOriginalVbig434 20 L) nu hB) ja jb
  let Qmajor:=(2*k).natAbs*Nat.ceil (L^(D+1))
  let major:=sourceCircleRationalArcs434 Qmajor (L^cfg.Carc/Hp)
  let M : C(AddCircle (1:ℝ),ℂ):=
    ⟨fun theta=>parityActualCellCoupledKernel434 L J m hmJ nu hAcell hB rank (-xi3) Z k s theta,
      parity_actual_cell_coupled_kernel_continuous434 L J m hmJ nu hAcell hB rank (-xi3) Z k s⟩
  have hRank : rank∈parityCanonicalRankIndices434 m nu Qcomp hAcell hB xi
      (sourceNativeOriginalTb434 20 L) (sourceNativeOriginalVbig434 20 L):=
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha,hca⟩,
      Finset.mem_product.mpr ⟨hb,hcb⟩⟩
  have hDen : (Qmajor : ℝ)≤L^cfg.cm:=
    parity_actual_minor_denominator_budget434 L Ck D cm hL hD hcm k hKcap
  have hMajorBound:=
    (hArcL.2.2 hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi hhA hhB hxi hA1 hB1
      ja jb ha hb band hband slot delta freq k hk hKcap chi rho xi1 xi2 xi3 sigma s
      hrho hxi1 hxi2 hxi3 hsigma hsTail prime lFine uFine a b hFineLow hl hu hub
      Qcomp aux hAux hAuxA hAuxB ca cb tw Qmajor hDen).2.2
  have hGlobalBound:=
    (hGlobalL.2.2 eta hSupp hNorm hFamily Z hZlo hZhi J m hmJ hmm nu hnu hAcell hB xi
      hhA hhB hxi hA1 hB1 ja jb ha hb band hband slot delta freq k hk hKcap
      chi rho xi1 xi2 xi3 sigma s (-xi3) prime lFine uFine a b hFineLow hl hu hub
      Qcomp ca cb tw).2.2.1
  have hLp : 0<L:=by linarith
  have hco : 0≤ coeff:=
    (source_original_two_cell_coefficient_bound434
      (sourceOriginalProbeCellA434 m (sourceNativeOriginalTb434 20 L)
        (sourceNativeOriginalVbig434 20 L) nu hAcell)
      (sourceOriginalProbeCellB434 m (sourceNativeOriginalTb434 20 L)
        (sourceNativeOriginalVbig434 20 L) nu hB) ja jb xi hxi
      ((source_original_probe_active_cell_A_mem_iff434 m _ _ nu hAcell xi hhA hxi ja).mp ha)
      ((source_original_probe_active_cell_B_mem_iff434 m _ _ nu hB xi hhB hxi jb).mp hb)).1
  have hMin : ∀ theta,theta∉major → ‖M theta‖≤ coeff*L^(-minorSaving):=by
    intro theta hOutside
    obtain ⟨t,ht⟩:=Quotient.exists_rep theta
    subst theta
    exact hMinorL J m hmJ hmm nu hnu Qcomp hAcell hB xi hhA hA1 hhB hB1 hxi
      rank hRank (-xi3) Z k hk s t hOutside
  have hBound:=parity_circle_product_major_minor434 first second M major
    (source_circle_rational_arcs_measurable434 Qmajor (L^cfg.Carc/Hp))
    (coeff*L^(-minorSaving)) (2*Karc*L^(2*(cfg.cm : ℝ)-majorSaving))
    (Kglobal*L^(parityGlobalMarkExponent434 mmax))
    (mul_nonneg hco (Real.rpow_nonneg hLp.le _))
    (fun theta=>parity_actual_cell_coupled_kernel_norm434
      L J m hmJ nu hnu hAcell hB rank (-xi3) Z k s theta)
    hMin hMajorBound hGlobalBound
  have hPower : L^(-minorSaving)*L^(parityGlobalMarkExponent434 mmax)=
      L^(parityGlobalMarkExponent434 mmax-minorSaving):=by
    rw [←Real.rpow_add hLp]
    congr 1
    ring
  have hFactor : (coeff*L^(-minorSaving))*(Kglobal*L^(parityGlobalMarkExponent434 mmax))=
      coeff*Kglobal*L^(parityGlobalMarkExponent434 mmax-minorSaving):=by
    calc
      _=(coeff*Kglobal)*(L^(-minorSaving)*L^(parityGlobalMarkExponent434 mmax)):=by ring
      _=_:=by rw [hPower]
  exact hBound.trans_eq (congrArg
    (fun t : ℝ=>2*Karc*L^(2*(cfg.cm : ℝ)-majorSaving)+t) hFactor)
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
/-- The original actual source contract, with one precision choice before the fine parameters. -/
theorem parity_eventually_B633_actual_coupled_family_bound_common_precision434_four
    (jQ mmax cm : ℕ)
    (CZ Carc Cchi Ck majorSaving Cfreq Ftail minorSaving D CQ Cxi : ℝ)
    (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck) (hD : 0 ≤ D)
    (hMinorSaving : 2*minorSaving+2+2*(parityCellKernelMomentExponent434 mmax : ℝ) ≤ D)
    (hcm : Ck+D+3 ≤ (cm : ℝ))
    (hCarc : (cm : ℝ) ≤ Carc) (hCchi : (cm : ℝ) ≤ Cchi) (hCchiPos : 0<Cchi)
    (hMinorArc : D+2 ≤ Carc) :
    let s0:=⌈Cfreq+1⌉₊
    let s1:=⌈Cfreq⌉₊
    let vexp:=⌈max Cfreq Ftail+1⌉₊
    ∃ (A : ℝ) (hA : 64 ≤ A) (eta : ℝ → ℂ),
      ContDiff ℝ ∞ eta ∧
      (∀ u : ℝ,eta u≠0 → 1/A ≤ u ∧ u ≤ A) ∧
      (∀ u∈Set.Icc (1/128 : ℝ) (64*Real.exp 2+1),eta u=1) ∧
      (∀ u : ℝ,‖eta u‖ ≤ 1) ∧
      ∃ (K : ℕ → ℝ) (hK : ∀ j,0 ≤ K j),
        (∀ L : ℝ,
          sourceLogDerivativeBudget 0 K L (fun u : ℝ=>eta (Real.exp u)) ∧
          sourceLogDerivativeBudget 0 K L
            (fun u : ℝ=>eta (Real.exp u)/(Real.exp u : ℂ))) ∧
        let cfg0:=parityComparisonFixed434 jQ mmax cm s0 s1 vexp CZ Carc Cchi
          hCarc hCchi hCchiPos 0 (by norm_num) K hK
        let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
        let Kg:=parityGlobalMarkConstant434 mmax
        let Kglobal:=(A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
        0<Kglobal ∧ 0 ≤ parityGlobalMarkExponent434 mmax ∧
        ∃ Karc : ℝ,0<Karc ∧ ∃ B : ℕ,∃ S : ℝ,
          2*((B : ℝ)+1)+3<S ∧
          ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
          ∀ᶠ L : ℝ in atTop,
            (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
            jQ  ≤  sourceOriginalLiteralDepth 20 L ∧
            ParityB633ActualCoupledCircleFamilyBounds434Four cfg eta L jQ mmax CZ Ck S beta gamma
              CQ Cxi majorSaving Karc Cfreq Ftail minorSaving Kglobal := by
  dsimp only
  obtain ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,hKglobal,hEglobal,
      Karc,hKarc,B,S,hSB,hCircle⟩:=
    parity_eventually_B633_actual_coupled_circle_bound_common_precision434_four jQ mmax cm
      CZ Carc Cchi Ck majorSaving Cfreq Ftail minorSaving D
      hCZ hCk hD hMinorSaving hcm hCarc hCchi hCchiPos hMinorArc
  refine ⟨A,hA,eta,hs,hSupp,hOne,hNorm,K,hK,hBudgets,hKglobal,hEglobal,
    Karc,hKarc,B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hCircle := hCircle beta gamma hbeta hgamma
  let cfg0:=parityComparisonFixed434 jQ mmax cm ⌈Cfreq+1⌉₊ ⌈Cfreq⌉₊
    ⌈max Cfreq Ftail+1⌉₊ CZ Carc Cchi hCarc hCchi hCchiPos 0 (by norm_num) K hK
  let cfg:=parityEnlargedComparisonFixed434 cfg0 A (by linarith)
  let Kg:=parityGlobalMarkConstant434 mmax
  let Kglobal:=(A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
  let EG:=parityGlobalMarkExponent434 mmax
  filter_upwards [hCircle,parity_eventually_actual_rank_family_power434 CQ Cxi,
    eventually_ge_atTop (1 : ℝ)] with L hCircleL hFamilyPower hL
  refine ⟨hCircleL.1,hCircleL.2.1,?_⟩
  unfold ParityB633ActualCoupledCircleFamilyBounds434Four
  intro hFamily Z hZlo hZhi J m hmJ hmm h xi hh h1 hxi band hband slot delta freq k hk hKcap
    chi rho xi1 xi2 xi3 sigma prime lFine uFine a b hFineLow hl hu hub Q hQ hXi tw
  let F:=sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let E:=b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let G:=b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let EF:=(m : ℝ)*(3+(Real.log 2)⁻¹)*Real.log 2
  let P:=sourceNativeOriginalTb434 20 L
  let V:=sourceNativeOriginalVbig434 20 L
  let Fam:=sourceOriginalTwoBlockProbePatterns434
    (sourceNativeOriginalBigBlockA434 20 L) (sourceNativeOriginalBigBlockB434 20 L) m
  let R:=fun nu : SourceOriginalProbePattern434 (sourceNativeOriginalBigType434 20 L) m=>
    parityCanonicalRankIndices434 m nu Q h h xi P V
  let C:=fun (nu : SourceOriginalProbePattern434 (sourceNativeOriginalBigType434 20 L) m)
      (r : ParityPrimitiveRankIndex434 Q)=>
    sourceOriginalTwoCellCoefficient434 (sourceOriginalProbeCellA434 m P V nu h)
      (sourceOriginalProbeCellB434 m P V nu h) r.1.1 r.2.1
  let N:=parityPositiveNaturalPositions434
    (b654ParityIntervalWindow434 J Ck L 1 (parityDyadicLimit434 L))
  let Hp:=fun r : ParityPrimitiveRankIndex434 Q=>
    Real.exp ((r.1.1 : ℝ)*h)*Real.exp ((r.2.1 : ℝ)*h)
  let first:=fun (nu : SourceOriginalProbePattern434 (sourceNativeOriginalBigType434 20 L) m)
      (r : ParityPrimitiveRankIndex434 Q) (s : ℝ)=>
    sourceNatFourierPoly N (parityMellinFourierFirst434 s
      (fun n=>eta ((n : ℝ)/(Z*Hp r))*
        parityActualRankEndpoint434 L hFamily J m hmJ nu h h r (1/2) E (-(rho+xi3)) tw true n))
  let second:=fun (nu : SourceOriginalProbePattern434 (sourceNativeOriginalBigType434 20 L) m)
      (r : ParityPrimitiveRankIndex434 Q)=>
    sourceNatFourierPoly N (fun n=>eta ((n : ℝ)/(Z*Hp r))*
      parityActualRankEndpoint434 L hFamily J m hmJ nu h h r (1/2) G (-rho) tw false n)
  let I:=fun (nu : SourceOriginalProbePattern434 (sourceNativeOriginalBigType434 20 L) m)
      (r : ParityPrimitiveRankIndex434 Q) (s : ℝ)=>
    ∫ theta : AddCircle (1 : ℝ),
      parityActualCellCoupledKernel434 L J m hmJ nu h h r (-xi3) Z k s theta*
        star (first nu r s theta)*second nu r theta ∂AddCircle.haarAddCircle
  let amplitude:=parityActualCellCoupledCircleFamily434 L hFamily J m hmJ Q h xi rho xi3 Ck Z k E G tw eta
  have h2 : (2*k)≠0:=mul_ne_zero (by norm_num) hk
  have hAmp (s : ℝ) : amplitude s=∑ nu∈Fam,∑ r∈R nu,I nu r s:=by
    simp only [amplitude,parityActualCellCoupledCircleFamily434,h2,ite_false]
    change (∑ nu : ↥Fam,∑ r∈R nu.val,I nu.val r s)=_
    exact Finset.sum_coe_sort Fam (fun nu=>∑ r∈R nu,I nu r s)
  have hTriangle (s : ℝ) : ‖amplitude s‖ ≤ ∑ nu∈Fam,∑ r∈R nu,‖I nu r s‖:=by
    rw [hAmp]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun nu hnu=>norm_sum_le _ _))
  have hBudgets:=hFamilyPower m Q (fun _=>h) (fun _=>h)
    (fun nu hnu=>hh) (fun nu hnu=>hh) xi hxi hQ hXi
  have hLp : 0<L:=by linarith
  have hCount : (∑ nu∈Fam,((R nu).card : ℝ)) ≤ L^(EF+4*CQ+2*Cxi):=hBudgets.1
  have hCost : (∑ nu∈Fam,∑ r∈R nu,C nu r) ≤ L^(EF+4*CQ+4*Cxi):=hBudgets.2
  have hGlobalEach (nu) (hnu : nu∈Fam) (r) (hr : r∈R nu) (s : ℝ) :
      ‖I nu r s‖ ≤ Kglobal*L^EG:=by
    obtain ⟨hra,hrb⟩:=Finset.mem_product.mp hr
    obtain ⟨ha,hca⟩:=Finset.mem_product.mp hra
    obtain ⟨hb,hcb⟩:=Finset.mem_product.mp hrb
    have hi:=(hCircleL.2.2.1 eta hSupp hNorm hFamily Z hZlo hZhi J m hmJ hmm nu hnu h h xi
      hh hh hxi h1 h1 r.1.1 r.2.1 ha hb band hband slot delta freq k hk hKcap
      chi rho xi1 xi2 xi3 sigma s (-xi3) prime lFine uFine a b hFineLow hl hu hub
      Q r.1.2 r.2.2 tw).2.2.2
    change ‖∫ theta : AddCircle (1 : ℝ),
      star (first nu r s theta)*second nu r theta*
        parityActualCellCoupledKernel434 L J m hmJ nu h h r (-xi3) Z k s theta
          ∂AddCircle.haarAddCircle‖ ≤ Kglobal*L^EG at hi
    calc
      ‖I nu r s‖ = ‖∫ theta : AddCircle (1 : ℝ),
          star (first nu r s theta)*second nu r theta*
            parityActualCellCoupledKernel434 L J m hmJ nu h h r (-xi3) Z k s theta
              ∂AddCircle.haarAddCircle‖ := by
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun theta=>by
          change parityActualCellCoupledKernel434 L J m hmJ nu h h r (-xi3) Z k s theta*
            star (first nu r s theta)*second nu r theta =
            star (first nu r s theta)*second nu r theta*
            parityActualCellCoupledKernel434 L J m hmJ nu h h r (-xi3) Z k s theta
          ring)
      _ ≤ Kglobal*L^EG := hi
  constructor
  · intro s
    calc
      ‖amplitude s‖ ≤ ∑ nu∈Fam,∑ r∈R nu,Kglobal*L^EG:=
        (hTriangle s).trans (Finset.sum_le_sum (fun nu hnu=>
          Finset.sum_le_sum (fun r hr=>hGlobalEach nu hnu r hr s)))
      _=(∑ nu∈Fam,((R nu).card : ℝ))*(Kglobal*L^EG):=by
        simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul]
      _ ≤ L^(EF+4*CQ+2*Cxi)*(Kglobal*L^EG):=
        mul_le_mul_of_nonneg_right hCount (mul_nonneg hKglobal.le (Real.rpow_nonneg hLp.le _))
      _=Kglobal*L^(EG+EF+4*CQ+2*Cxi):=by
        calc
          _=Kglobal*(L^(EF+4*CQ+2*Cxi)*L^EG):=by ring
          _=_:=by rw [←Real.rpow_add hLp];congr 1;ring
  · intro hrho hxi1 hxi2 hxi3 hsigma s hsTail
    let BM:=2*Karc*L^(2*(cfg.cm : ℝ)-majorSaving)
    let BN:=Kglobal*L^(EG-minorSaving)
    have hBM : 0 ≤ BM:=by dsimp [BM];positivity
    have hBN : 0 ≤ BN:=mul_nonneg hKglobal.le (Real.rpow_nonneg hLp.le _)
    have hLowEach (nu) (hnu : nu∈Fam) (r) (hr : r∈R nu) :
        ‖I nu r s‖ ≤ BM+C nu r*BN:=by
      obtain ⟨hra,hrb⟩:=Finset.mem_product.mp hr
      obtain ⟨ha,hca⟩:=Finset.mem_product.mp hra
      obtain ⟨hb,hcb⟩:=Finset.mem_product.mp hrb
      have hi:=hCircleL.2.2.2 hFamily Z hZlo hZhi J m hmJ hmm nu hnu h h xi
        hh hh hxi h1 h1 r.1.1 r.2.1 ha hb band hband slot delta freq k hk hKcap
        chi rho xi1 xi2 xi3 sigma s hrho hxi1 hxi2 hxi3 hsigma hsTail
        prime lFine uFine a b hFineLow hl hu hub Q r.1.2 r.2.2 hca hcb tw
      change ‖I nu r s‖ ≤ BM+(C nu r*Kglobal)*L^(EG-minorSaving) at hi
      simpa only [BN,mul_assoc] using hi
    calc
      ‖amplitude s‖ ≤ ∑ nu∈Fam,∑ r∈R nu,(BM+C nu r*BN):=
        (hTriangle s).trans (Finset.sum_le_sum (fun nu hnu=>
          Finset.sum_le_sum (fun r hr=>hLowEach nu hnu r hr)))
      _=(∑ nu∈Fam,((R nu).card : ℝ))*BM+(∑ nu∈Fam,∑ r∈R nu,C nu r)*BN:=by
        simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul]
      _ ≤ L^(EF+4*CQ+2*Cxi)*BM+L^(EF+4*CQ+4*Cxi)*BN:=
        add_le_add (mul_le_mul_of_nonneg_right hCount hBM) (mul_le_mul_of_nonneg_right hCost hBN)
      _=2*Karc*L^(2*(cfg.cm : ℝ)-majorSaving+EF+4*CQ+2*Cxi)+
          Kglobal*L^(EG-minorSaving+EF+4*CQ+4*Cxi):=by
        dsimp only [BM,BN]
        have hM : L^(EF+4*CQ+2*Cxi)*L^(2*(cfg.cm : ℝ)-majorSaving)=
            L^(2*(cfg.cm : ℝ)-majorSaving+EF+4*CQ+2*Cxi):=by
          rw [←Real.rpow_add hLp];congr 1;ring
        have hN : L^(EF+4*CQ+4*Cxi)*L^(EG-minorSaving)=
            L^(EG-minorSaving+EF+4*CQ+4*Cxi):=by
          rw [←Real.rpow_add hLp];congr 1;ring
        calc
          _=(2*Karc)*(L^(EF+4*CQ+2*Cxi)*L^(2*(cfg.cm : ℝ)-majorSaving))+
              Kglobal*(L^(EF+4*CQ+4*Cxi)*L^(EG-minorSaving)):=by ring
          _=_:=by rw [hM,hN]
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
/-- The original actual source contract, with one precision choice before the fine parameters. -/
theorem parity_eventually_B633_actual_rank_main_saving_common_precision434_four
    (jQ mmax : ℕ)
    (targetSaving Cpsi Ftail Cfreq CZ Ck CQ Cxi : ℝ) (Kpsi : ℕ → ℝ)
    (hCpsi : 0 ≤ Cpsi) (hKpsi : ∀ j,0 ≤ Kpsi j) (hCF : Cpsi < Ftail)
    (hCZ : 0 ≤ CZ) (hCk : 0 ≤ Ck) :
    ∃ B : ℕ, ∃ S : ℝ, 2*((B : ℝ)+1)+3 < S ∧
      ∀ (beta gamma : ℝ), 0 < beta → 0 < gamma →
          ∀ᶠ L : ℝ in atTop,
        (sourceNativeOriginalSmallIndices434 20 L).Nonempty ∧
        jQ ≤ sourceOriginalLiteralDepth 20 L ∧
        ParityB633ActualRankMainSaving434Four L jQ mmax CZ Ck S beta gamma
          targetSaving Cfreq CQ Cxi Cpsi Kpsi := by
  let lowSaving := b662CutoffSavingExponent434 targetSaving Cpsi
  let EFmax := (mmax : ℝ)*(3+(Real.log 2)⁻¹)*Real.log 2
  let Eglobal := parityGlobalMarkExponent434 mmax
  let minorSaving := max 0 (Eglobal+EFmax+4*CQ+4*Cxi+lowSaving+2)
  let D := 2*minorSaving+2+2*(parityCellKernelMomentExponent434 mmax : ℝ)
  let cm := Nat.ceil (Ck+D+3)
  let Carc := (cm : ℝ)+D+2
  let Cchi := (cm : ℝ)+1
  let majorSaving := 2*(cm : ℝ)+EFmax+4*CQ+2*Cxi+lowSaving+2
  let Cglobal := Eglobal+EFmax+4*CQ+2*Cxi+1
  have hMinor0 : 0 ≤ minorSaving := le_max_left _ _
  have hMoment0 : 0 ≤ (parityCellKernelMomentExponent434 mmax : ℝ) := Nat.cast_nonneg _
  have hD : 0 ≤ D := by dsimp only [D]; linarith
  have hCm0 : 0 ≤ (cm : ℝ) := Nat.cast_nonneg _
  have hcm : Ck+D+3 ≤ (cm : ℝ) := Nat.le_ceil _
  have hCarc : (cm : ℝ) ≤ Carc := by dsimp only [Carc]; linarith
  have hCchi : (cm : ℝ) ≤ Cchi := by dsimp only [Cchi]; linarith
  have hCchiPos : 0 < Cchi := by dsimp only [Cchi]; linarith
  have hMinorArc : D+2 ≤ Carc := by dsimp only [Carc]; linarith
  have hMinorPrec : 2*minorSaving+2+2*(parityCellKernelMomentExponent434 mmax : ℝ) ≤ D := le_rfl
  have hFamily := parity_eventually_B633_actual_coupled_family_bound_common_precision434_four
    jQ mmax cm CZ Carc Cchi Ck majorSaving Cfreq Ftail minorSaving D CQ Cxi
    hCZ hCk hD hMinorPrec hcm hCarc hCchi hCchiPos hMinorArc
  dsimp only at hFamily
  obtain ⟨A,hA,eta,hEtaSmooth,hEtaSupport,hEtaOne,hEtaNorm,Keta,hKeta,hEtaBudget,
    hKglobal,hEglobal,Karc,hKarc,B,S,hSB,hFull⟩ := hFamily
  let Kg := parityGlobalMarkConstant434 mmax
  let Kglobal := (A*Kg)^2*(A+1)*(1+(Real.log (A+1)+3/2))^16
  have hKglobal' : 0 < Kglobal := hKglobal
  have hMajorAllocation : 2*(cm : ℝ)+EFmax+4*CQ+2*Cxi+lowSaving+2 ≤ majorSaving := le_rfl
  have hMinorAllocation : Eglobal+EFmax+4*CQ+4*Cxi+lowSaving+2 ≤ minorSaving := le_max_right _ _
  have hMellin := parity_eventually_actual_main_mellin_transfer434 targetSaving Cpsi Ftail Cglobal
    CZ Ck Kpsi hCpsi hKpsi hCF hCZ hCk
  refine ⟨B,S,hSB,?_⟩
  intro beta gamma hbeta hgamma
  have hFull := hFull beta gamma hbeta hgamma
  filter_upwards [hFull,hMellin,eventually_ge_atTop (max 2 (2*Karc+Kglobal))]
    with L hFullL hTransfer hLarge
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hLarge
  have hKL : 2*Karc+Kglobal ≤ L := (le_max_right _ _).trans hLarge
  refine ⟨hFullL.1,hFullL.2.1,?_⟩
  unfold ParityB633ActualRankMainSaving434Four
  intro hS Z hZlo hZhi J m hmJ hmm h xi hh h1 hxi band hband slot delta freq k hk hK
    chi rho xi1 xi2 xi3 sigma prime lFine uFine a b hFine hl hu hub Q hQ hX tw
    hrho hxi1 hxi2 hxi3 hsigma psi hSmooth hSupport hReg
  dsimp only
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  let Ecore := b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
  let Gcore := b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
  let EF := (m : ℝ)*(3+(Real.log 2)⁻¹)*Real.log 2
  have hEF : EF ≤ EFmax := parity_rank_family_exponent_mono434 m mmax hmm
  have hAbsorb := parity_coupled_family_power_absorb434 L lowSaving Eglobal EF EFmax CQ Cxi
    (cm : ℝ) majorSaving minorSaving Karc Kglobal hL2 hEF hKarc.le hKglobal'.le hKL
    hMajorAllocation hMinorAllocation
  have hPair := hFullL.2.2 hS Z hZlo hZhi J m hmJ hmm h xi hh h1 hxi band hband
    slot delta freq k hk hK chi rho xi1 xi2 xi3 sigma prime lFine uFine a b
    hFine hl hu hub Q hQ hX tw
  dsimp only at hPair
  have hLow (s : ℝ) (hs : |s| ≤ L^Ftail) :
      ‖parityActualCellCoupledCircleFamily434 L hS J m hmJ Q h xi rho xi3 Ck Z k Ecore Gcore tw eta s‖ ≤
        L^(-b662CutoffSavingExponent434 targetSaving Cpsi) := by
    exact (hPair.2 hrho hxi1 hxi2 hxi3 hsigma s hs).trans hAbsorb.1
  have hAll (s : ℝ) :
      ‖parityActualCellCoupledCircleFamily434 L hS J m hmJ Q h xi rho xi3 Ck Z k Ecore Gcore tw eta s‖ ≤
        L^Cglobal := by
    exact (hPair.1 s).trans hAbsorb.2
  exact hTransfer hS J m hmJ Q h xi rho xi3 Z k h1 hZlo hK Ecore Gcore tw psi eta
    hSmooth hSupport hReg hEtaOne hLow hAll
end Green64Analytic.Parity
end
end
