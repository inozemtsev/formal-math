module

public import Green64.Library.Weights.Part113
public import Green64PSubOne.Port.Library.Weights.Part111

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Weights.Part113` to the shift 4u+1.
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
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
/-- Exact actual r20 B633 endpoint binding after the original cutoff's
Mellin frequency has been inserted. The first side uses eta(u)/u, the
second eta(u); both use the same conjugated residual and character as
B629. The first phase is -(rho+xi3)-2*pi*s and the second is -rho. -/
theorem parity_actual_B633_rank_cutoff_original434_four
    (L : ℝ) (hL : 1<L)
    (hS : (sourceNativeOriginalSmallIndices434 20 L).Nonempty)
    (J m : ℕ) (hmJ : m≤J)
    (nu : SourceOriginalProbePattern434 (sourceNativeOriginalBigType434 20 L) m)
    {Q : ℕ} (hA hB : ℝ) (r : ParityPrimitiveRankIndex434 Q) (q : ℝ)
    (band : Fin (sourceOriginalLiteralDepth 20 L+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L) band slot).length → ℝ)
    (k : ℤ) (chi : DirichletCharacter ℂ (2*(8*k).natAbs))
    (prime : Bool) (S gamma : ℝ) (lFine uFine a b : ℕ)
    (xi1 xi2 xi3 rho sigma s Y : ℝ) (eta : ℝ → ℂ)
    (tw sourceSide : Bool) (n : ℕ) (hn : 0<n) :
    let F:=sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
      (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
      (2*(8*k).natAbs) chi 0 0
    let core:=if sourceSide then
      b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma
      else b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma
    let v:=if sourceSide then -(rho+xi3)-2*Real.pi*s else -rho
    let psi : ℝ → ℂ:=if sourceSide then (fun u=>eta u/(u : ℂ)) else eta
    psi ((n : ℝ)/Y)*
        parityActualRankEndpoint434 L hS J m hmJ nu hA hB r q core v tw sourceSide n=
      sourceSignedCoefficients434 (if tw then sourceNativeOriginalG434 20 L else ∅) true
        (sourceOriginalFullEndpointCoefficients434 (2*(8*k).natAbs)
          (sourceNativeOriginalS434 20 L hS) (sourceNativeOriginalTs434 20 L hS)
          (sourceNativeOriginalTb434 20 L) q (sourceNativeOriginalVs434 20 L hS)
          (sourceNativeOriginalVsmall434 20 L hS) (sourceNativeOriginalVbig434 20 L)
          (fun _=>1) (sourceOriginalProbeFreeMarkCount434 J 1 m hmJ nu)
          (if sourceSide then parityFirstRankMark434 J 1 m hmJ nu hB r.2.1 r.2.2
           else paritySecondRankMark434 J 1 m hmJ nu hA r.1.1 r.1.2) 0
          (sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L band)
          F.alpha (fun u=>star (F.residual u)) (chi.ringHomComp (starRingEnd ℂ))
          (if sourceSide then -(xi2-rho) else xi1+rho) (-sigma)
          (fun u=>psi ((u : ℝ)/Y)*sourcePhase u v)) (n : ℤ) := by
  dsimp only
  let F:=sourceNativePrimeCore 20 (sourceOriginalLiteralDepth 20 L) L band slot delta freq
    (Finset.Icc a b) (b629ActualFineAlpha434 prime L S gamma lFine uFine)
    (2*(8*k).natAbs) chi 0 0
  have hslot : ((Finset.Icc F.lo F.hi).filter Nat.Prime)=
      sourceOriginalQActualBands 20 (sourceOriginalLiteralDepth 20 L) L band :=
    parity_native_core_prime_slot434 20 _ L band slot delta freq _ _ _ chi 0 0
  cases sourceSide
  · simpa only [Bool.false_eq_true,ite_false,b633ParitySecondCore434,hslot] using
      parity_actual_rank_cutoff_original434 L hL hS J m hmJ nu hA hB r q
        (b633ParitySecondCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi1 rho sigma)
        (-rho) tw false Y eta n hn
  · simpa only [ite_true,b633ParityEFirstCore434,hslot] using
      parity_actual_rank_cutoff_original434 L hL hS J m hmJ nu hA hB r q
        (b633ParityEFirstCore434 F.alpha F.residual (2*(8*k).natAbs) chi F.lo F.hi xi2 rho sigma)
        (-(rho+xi3)-2*Real.pi*s) tw true Y (fun u=>eta u/(u : ℂ)) n hn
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
set_option maxHeartbeats 14000000
set_option maxRecDepth 26000
/-- Actual B633 rank endpoint arc energy, expressed directly through the
independent full endpoint. The finite support is the enlarged source cap;
the original global harmonic carrier is not silently identified with it.
The full typed auxiliary cell membership, original modulus and parity are
retained. The first physical cutoff is eta(u)/u and the second eta(u). -/
def ParityB633ActualRankCellArc434Four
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
  let endpoint : ℤ → ℂ:=fun z=>psi ((z.toNat : ℝ)/Y)*
    parityActualRankEndpoint434 L hFamily J m hmJ nu hA hB rank cfg.q0 core v tw sourceSide z.toNat
  ∀ (den h : ℕ), 0<den → (den : ℝ)≤L^cfg.cm →
    (∫ theta in {theta : ℝ | |theta|≤L^cfg.Carc/Hp},
      ‖sourceCircleFourierPoly ((Finset.Icc 1 ⌈cfg.A*Y⌉₊).image (fun n : ℕ=>(n : ℤ)))
        endpoint (((h : ℝ)/(den : ℝ)+theta : ℝ) : AddCircle (1 : ℝ))‖^2) ≤
      Karc*Y*L^(-targetSaving)
end Green64Analytic.Parity
end
end
