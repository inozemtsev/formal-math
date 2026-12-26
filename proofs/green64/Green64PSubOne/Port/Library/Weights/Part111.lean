module

public import Green64.Library.Weights.Part111
public import Green64PSubOne.Port.Library.Weights.Part110

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Weights.Part111` to the shift 4u+1.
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
/-- Literal actual r20 rank-arc contract at a fixed enlarged physical
support A. Every original field is retained; the actual carrier now ends
at ceil(A*Z*Hp). The original modulus is 2*natAbs(k), without an even-k
restriction or any replacement of the full marked endpoint. -/
def ParityEnlargedActualRankComparisonCellArc434Four
    (cfg : SourceComparisonFixed434) (L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma targetSaving Karc : ℝ) : Prop :=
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
    2 ≤ lFine → uFine ≤ 2*lFine → (uFine:ℝ) ≤ Real.exp (2*L) →
  ∀ (Qcomp : ℕ) (aux : SourceOriginalProbeAuxIndex434 m nu → ℕ),
    aux ∈ Fintype.piFinset (sourceOriginalProbeAuxPrimeSets434 m nu
      (sourceNativeOriginalTb434 20 L)) →
    sourceOriginalLiteralLogCell434 hA ja (sourceOriginalProbeDA434 m nu aux) →
    sourceOriginalLiteralLogCell434 hB jb (sourceOriginalProbeDB434 m nu aux) →
  ∀ (ca cb : Σ q : Fin Qcomp, DirichletCharacter ℂ (q.val+1)) (tw sourceSide : Bool),
  let Hp := Real.exp ((ja:ℝ)*hA)*Real.exp ((jb:ℝ)*hB)
  let P := sourceNativeOriginalTb434 20 L
  let Vm := sourceNativeOriginalVbig434 20 L
  let row := if sourceSide then parityFirstRankMark434 J 1 m hmJ nu hB jb cb
    else paritySecondRankMark434 J 1 m hmJ nu hA ja ca
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  ∃ data : SourceComparisonData434
      (sourceNativeOriginalTsType434 20 L hFamily) (sourceNativeOriginalBigType434 20 L)
      cfg (Real.exp L) L (Z*Hp) Hp,
    (data.Z=Z ∧ data.Ncap=⌈cfg.A*(Z*Hp)⌉₊ ∧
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
    data.sigma0=sigma0 ∧ data.sigma1=sigma1 ∧ data.v1=v1 ∧ data.psi1=psi) ∧
    data.endpoint = sourceOriginalFullEndpointCoefficients434 (2*(8*k).natAbs)
      (sourceNativeOriginalS434 20 L hFamily) (sourceNativeOriginalTs434 20 L hFamily) P cfg.q0
      (sourceNativeOriginalVs434 20 L hFamily) (sourceNativeOriginalVsmall434 20 L hFamily) Vm
      (fun _=>1) (sourceOriginalProbeFreeMarkCount434 J 1 m hmJ nu) row 0
      (sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L band)
      F.alpha (fun n=>star (F.residual n)) (chi.ringHomComp (starRingEnd ℂ)) sigma0 sigma1
      (fun n=>psi ((n:ℝ)/(Z*Hp))*sourcePhase n v1) ∧
    ∀ (eps : Bool) (den h : ℕ), 0 < den → (den:ℝ) ≤ L^cfg.cm →
      (∫ theta in {theta : ℝ | |theta| ≤ L^cfg.Carc/Hp},
        ‖sourceCircleFourierPoly data.support
          (sourceSignedCoefficients434 data.Ptw eps data.endpoint)
          (((h:ℝ)/(den:ℝ)+theta:ℝ):AddCircle (1:ℝ))‖^2) ≤
        Karc*(Z*Hp)*L^(-targetSaving)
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
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
/-- Actual source rank-arc conclusion for the constructed endpoint pair.
The first cutoff is eta(u)/u and the second is eta(u). There is no cutoff
argument and no support, derivative, data or arc premise in this interface. -/
def ParityConstructedActualRankComparisonCellArc434Four
    (cfg : SourceComparisonFixed434) (eta : ℝ → ℂ) (L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma targetSaving Karc : ℝ) : Prop :=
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
  ∀ (prime : Bool) (lFine uFine a b : ℕ), Real.exp (beta*L)≤(lFine:ℝ) →
    2 ≤ lFine → uFine ≤ 2*lFine → (uFine:ℝ) ≤ Real.exp (2*L) →
  ∀ (Qcomp : ℕ) (aux : SourceOriginalProbeAuxIndex434 m nu → ℕ),
    aux ∈ Fintype.piFinset (sourceOriginalProbeAuxPrimeSets434 m nu
      (sourceNativeOriginalTb434 20 L)) →
    sourceOriginalLiteralLogCell434 hA ja (sourceOriginalProbeDA434 m nu aux) →
    sourceOriginalLiteralLogCell434 hB jb (sourceOriginalProbeDB434 m nu aux) →
  ∀ (ca cb : Σ q : Fin Qcomp, DirichletCharacter ℂ (q.val+1)) (tw sourceSide : Bool),
  let psi : ℝ → ℂ := if sourceSide then (fun u => eta u/(u : ℂ)) else eta
  let Hp := Real.exp ((ja:ℝ)*hA)*Real.exp ((jb:ℝ)*hB)
  let P := sourceNativeOriginalTb434 20 L
  let Vm := sourceNativeOriginalVbig434 20 L
  let row := if sourceSide then parityFirstRankMark434 J 1 m hmJ nu hB jb cb
    else paritySecondRankMark434 J 1 m hmJ nu hA ja ca
  let F := sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  ∃ data : SourceComparisonData434
      (sourceNativeOriginalTsType434 20 L hFamily) (sourceNativeOriginalBigType434 20 L)
      cfg (Real.exp L) L (Z*Hp) Hp,
    (data.Z=Z ∧ data.Ncap=⌈cfg.A*(Z*Hp)⌉₊ ∧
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
    data.sigma0=sigma0 ∧ data.sigma1=sigma1 ∧ data.v1=v1 ∧ data.psi1=psi) ∧
    data.endpoint = sourceOriginalFullEndpointCoefficients434 (2*(8*k).natAbs)
      (sourceNativeOriginalS434 20 L hFamily) (sourceNativeOriginalTs434 20 L hFamily) P cfg.q0
      (sourceNativeOriginalVs434 20 L hFamily) (sourceNativeOriginalVsmall434 20 L hFamily) Vm
      (fun _=>1) (sourceOriginalProbeFreeMarkCount434 J 1 m hmJ nu) row 0
      (sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L band)
      F.alpha (fun n=>star (F.residual n)) (chi.ringHomComp (starRingEnd ℂ)) sigma0 sigma1
      (fun n=>psi ((n:ℝ)/(Z*Hp))*sourcePhase n v1) ∧
    ∀ (eps : Bool) (den h : ℕ), 0 < den → (den:ℝ) ≤ L^cfg.cm →
      (∫ theta in {theta : ℝ | |theta| ≤ L^cfg.Carc/Hp},
        ‖sourceCircleFourierPoly data.support
          (sourceSignedCoefficients434 data.Ptw eps data.endpoint)
          (((h:ℝ)/(den:ℝ)+theta:ℝ):AddCircle (1:ℝ))‖^2) ≤
        Karc*(Z*Hp)*L^(-targetSaving)
end Green64Analytic.Parity
end
end
