module

public import Green64.Library.Analysis.Estimates.Part016
public import Green64PSubOne.Port.Library.Weights.Part113

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Analysis.Estimates.Part016` to the shift 4u+1.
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
set_option maxHeartbeats 16000000
set_option maxRecDepth 26000
/-- Two genuine actual B633 Mellin endpoint arc energies on the original
positive harmonic carrier, and their balanced real arc-product bound.
The first endpoint retains the literal harmonic inverse, so its energy
has scale 1/Y while the second has scale Y. Auxiliary cell admissibility
is explicit; the coupled auxiliary multiplier is not normalized away. -/
def ParityB633ActualHarmonicRankCellArc434Four
    (cfg : SourceComparisonFixed434) (eta : ℝ → ℂ) (L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma targetSaving Karc Cfreq Ftail : ℝ) : Prop :=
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
  ∀ (Qcomp : ℕ) (aux : SourceOriginalProbeAuxIndex434 m nu → ℕ),
    aux ∈ Fintype.piFinset (sourceOriginalProbeAuxPrimeSets434 m nu
      (sourceNativeOriginalTb434 20 L)) →
    sourceOriginalLiteralLogCell434 hA ja (sourceOriginalProbeDA434 m nu aux) →
    sourceOriginalLiteralLogCell434 hB jb (sourceOriginalProbeDB434 m nu aux) →
  ∀ (ca cb : Σ q : Fin Qcomp, DirichletCharacter ℂ (q.val+1)) (tw : Bool),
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
  ∀ (den h : ℕ),0<den → (den : ℝ)≤L^cfg.cm →
    let angle:=fun theta : ℝ=>(((h : ℝ)/(den : ℝ)+theta : ℝ) : AddCircle (1 : ℝ))
    (∫ theta in {theta : ℝ | |theta|≤L^cfg.Carc/Hp},‖first (angle theta)‖^2)≤
      (Karc/Y)*L^(-targetSaving) ∧
    (∫ theta in {theta : ℝ | |theta|≤L^cfg.Carc/Hp},‖second (angle theta)‖^2)≤
      Karc*Y*L^(-targetSaving) ∧
    (∫ theta in {theta : ℝ | |theta|≤L^cfg.Carc/Hp},
      ‖star (first (angle theta))*second (angle theta)‖)≤Karc*L^(-targetSaving)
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
set_option maxHeartbeats 16000000
set_option maxRecDepth 26000
/-- Actual first/second harmonic endpoint energies on the COMPLETE
rational major-circle union. The original physical carrier, same eta,
all marks and the original actual auxiliary witness remain explicit.
Overlaps and wrapping arcs are counted by the certified finite-union
inequality, with the exact denominator loss 2*cm. -/
def ParityB633ActualHarmonicRankCellCircleMajor434Four
    (cfg : SourceComparisonFixed434) (eta : ℝ → ℂ) (L : ℝ) (jQ mmax : ℕ)
    (CZ Ck S beta gamma targetSaving Karc Cfreq Ftail : ℝ) : Prop :=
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
  ∀ (Qcomp : ℕ) (aux : SourceOriginalProbeAuxIndex434 m nu → ℕ),
    aux ∈ Fintype.piFinset (sourceOriginalProbeAuxPrimeSets434 m nu
      (sourceNativeOriginalTb434 20 L)) →
    sourceOriginalLiteralLogCell434 hA ja (sourceOriginalProbeDA434 m nu aux) →
    sourceOriginalLiteralLogCell434 hB jb (sourceOriginalProbeDB434 m nu aux) →
  ∀ (ca cb : Σ q : Fin Qcomp, DirichletCharacter ℂ (q.val+1)) (tw : Bool),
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
  ∀ Qmajor : ℕ,(Qmajor : ℝ)≤L^cfg.cm →
    let major:=sourceCircleRationalArcs434 Qmajor (L^cfg.Carc/Hp)
    (∫ theta in major,‖first theta‖^2 ∂AddCircle.haarAddCircle)≤
      (2*Karc/Y)*L^(2*(cfg.cm : ℝ)-targetSaving) ∧
    (∫ theta in major,‖second theta‖^2 ∂AddCircle.haarAddCircle)≤
      2*Karc*Y*L^(2*(cfg.cm : ℝ)-targetSaving) ∧
    (∫ theta in major,‖star (first theta)*second theta‖ ∂AddCircle.haarAddCircle)≤
      2*Karc*L^(2*(cfg.cm : ℝ)-targetSaving)
end Green64Analytic.Parity
end
end
