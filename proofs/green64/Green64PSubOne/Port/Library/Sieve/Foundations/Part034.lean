module

public import Green64.Library.Sieve.Foundations.Part034
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part033

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part034` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 2700000
/-- SOURCE-FAITHFUL character projection OF THE ACTUAL ORIGINAL
B633 FIRST/SECOND PRIME-SLOT CORES, with genuine b629 fine alpha,
Q-reserved B509 residual, both H0 prime slots, W1, both signs and
all five imaginary powers. The whole χ sum is taken BEFORE imposing
integer odd e=(m'-m)/k. No χ-individual ghost vanishing is claimed.

The unrestricted finite m,m',z,z' family is arbitrary, including
zero-fine-alpha terms; the identity holds termwise at the COMPLETE
χ-sum level, not after applying norm to a signed subset. This
closes the missing literal B633 χ-dependent cofactor extraction,
but NOT the entire source n/e/z reindex or Parity4.17 saving. -/
theorem parity_eventually_original_unrestricted_actual_B633_full_chi_projector434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (rho xi1 xi2 xi3 : ℝ) (signed : Bool)
        {ι : Type} [DecidableEq ι] (s : Finset ι)
        (m mp z zp : ι → ℕ),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*k.natAbs) (1 : DirichletCharacter ℂ (2*k.natAbs)) 0 0
      let A : ι → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
        (m i) (mp i) (z i) (zp i)
      (∑i∈s, (A i*alpha (m i)*star (alpha (mp i))) *
        (if k∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/k)
          then (1:ℂ) else 0)) =
      ∑chi : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs chi *
        (∑i∈s,
          let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
            (2*k.natAbs) chi 0 0
          parityOriginalHistoricalB633PhysicalPairTerm434
            L rho xi1 xi2 xi3 signed alpha F.residual
            (2*k.natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)) := by
  filter_upwards [parity_eventually_original_full_unrestricted_actual_alpha_odd_e_projector434_four
    S beta gamma Ck hS hbeta hgamma] with L hProj
  refine ⟨hProj.1,?_⟩
  intro prime l u hl hlow K k hk hkBound d band slot δ ξ
    rho xi1 xi2 xi3 signed ι decι s m mp z zp
  dsimp only
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*k.natAbs) (1 : DirichletCharacter ℂ (2*k.natAbs)) 0 0
  let A : ι → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    (m i) (mp i) (z i) (zp i)
  have hMask := hProj.2 prime l u hl hlow K k hk hkBound s m mp A
  dsimp only at hMask
  calc
    _ = ∑chi : DirichletCharacter ℂ (2*k.natAbs),
      parityShiftTwoMaskCoefficient434 k.natAbs chi *
        (∑i∈s, (A i*alpha (m i)*star (alpha (mp i))) *
          chi (mp i:ZMod (2*k.natAbs)) *
          star (chi (m i:ZMod (2*k.natAbs)))) := hMask
    _ = _ := by
      apply Finset.sum_congr rfl
      intro chi hchi
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*k.natAbs) chi 0 0
      have hInv := parity_original_historical_B633_reserved_source_chi_invariant434
        d L band slot δ ξ K alpha (2*k.natAbs) chi 1
      have hChar := parity_original_historical_B633_full_character_factor434
        L rho xi1 xi2 xi3 signed alpha F.residual
        (2*k.natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
      change (A i*alpha (m i)*star (alpha (mp i))) *
        chi (mp i:ZMod (2*k.natAbs)) *
        star (chi (m i:ZMod (2*k.natAbs))) =
        parityOriginalHistoricalB633PhysicalPairTerm434
          L rho xi1 xi2 xi3 signed alpha F.residual
          (2*k.natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
      rw [hChar]
      dsimp only [A]
      rw [hInv.1,hInv.2.1,hInv.2.2]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 2300000
/-- Literal original B633, single cofactor pair, arbitrary m,m',z,z' (including
zero coefficients): the *entire* Parity(2.6) character projection equals the
correct odd-integer e detector. No SOURCE n/e artificial cutoff is inserted. -/
theorem parity_eventually_original_actual_B633_pointwise_full_chi434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (rho xi1 xi2 xi3 : ℝ) (signed : Bool) (m mp z zp : ℕ),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*k.natAbs) (1 : DirichletCharacter ℂ (2*k.natAbs)) 0 0
      let A := parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi m mp z zp
      (A*alpha m*star (alpha mp)) *
        (if k∣(mp:ℤ)-(m:ℤ) ∧ Odd (((mp:ℤ)-(m:ℤ))/k)
         then (1:ℂ) else 0) =
        ∑chi : DirichletCharacter ℂ (2*k.natAbs),
          parityShiftTwoMaskCoefficient434 k.natAbs chi *
            (let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
              (2*k.natAbs) chi 0 0
             parityOriginalHistoricalB633PhysicalPairTerm434
              L rho xi1 xi2 xi3 signed alpha F.residual
              (2*k.natAbs) chi F.lo F.hi m mp z zp) := by
  filter_upwards [parity_eventually_original_unrestricted_actual_B633_full_chi_projector434_four
    S beta gamma Ck hS hbeta hgamma] with L hProj
  refine ⟨hProj.1,?_⟩
  intro prime l u hl hlow K k hk hkBound d band slot δ ξ
    rho xi1 xi2 xi3 signed m mp z zp
  dsimp only
  have h := hProj.2 prime l u hl hlow K k hk hkBound d band slot δ ξ
    rho xi1 xi2 xi3 signed ({()} : Finset Unit)
    (fun _ => m) (fun _ => mp) (fun _ => z) (fun _ => zp)
  simpa only [Finset.sum_singleton] using h
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 2300000
/-- For the actual B633 ORIGINAL cofactor/ordinary-divisor carrier, the
COMPLETE Parity character projector has no off-physical weighted ghosts.
This includes EVERY noninteger/even/negative reconstructed e and zero
fine-alpha or prime-slot term. Crucially nothing is assumed about the
individual characters vanishing when e is not an odd integer. The
only index conditions are the genuine positive endpoints, original
rough-cofactor dyad, ordinary-P divisor constraints and shift z'=z+2k.
This is a source-weighted equality, not a false signed-subsum inequality. -/
theorem parity_eventually_original_full_chi_B633_ghost_weighted_zero434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 8≤L ∧
      ∀ (hLw : 8≤L) (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (hOddC : parityOriginalOddCarrier434Four d L)
        (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (rho xi1 xi2 xi3 U E V Z : ℝ) (signed : Bool),
      0 < U → 0 < E → 0 < V → 0 < Z →
      (∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)≤2*U) →
      ∀ (m mp z zp : ℕ)
        (hm : 0 < m) (hmp : 0 < mp) (hz : 0 < z) (hzp : 0 < zp)
        (hmK : m∈K) (hmpK : mp∈K) (hNe : m≠mp)
        (hShift : (z:ℤ)+2*k=(zp:ℤ))
        (hDivMp : mp∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) z)
        (hDivM : m∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) zp),
      ∀ (buf : ℝ → ℂ) (a b : ℝ),
      (hSmooth : ContDiff ℝ ∞ buf) →
      (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b) →
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
      let A := parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi m mp z zp
      let Wproj := (A*alpha m*star (alpha mp)) *
        (if (8*k)∣(mp:ℤ)-(m:ℤ) ∧ Odd (((mp:ℤ)-(m:ℤ))/(8*k))
         then (1:ℂ) else 0)
      (hGhost : ¬(∃ en : ℕ, Odd en ∧ 0 < en ∧
        ∃ n : ℕ,
          n∈parityOriginalHistoricalFullNEnvelope434 V ∧
          (mp,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
            d L band slot δ (Nat.ceil (6*U*V)) en m K
            (parityOriginalHistoricalFullNEnvelope434 V) k
            (parityOriginalHistoricalActualZDyadicScale434 z) ∧
          parityOriginalHistoricalCanonicalZ434Four en m mp n=z)) →
      Wproj * parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
        (parityOriginalHistoricalRealLogTriple434 U Z m mp z) = 0 := by
  filter_upwards [parity_eventually_original_actual_B633_pointwise_full_chi434_four
      S beta gamma (Ck+1) hS hbeta hgamma,
    parity_eventually_original_projected_actual_B633_weighted_ghost_zero434_four
      S beta gamma Ck hS hbeta hgamma] with L hProj hGhostL
  refine ⟨hGhostL.1,?_⟩
  intro hLw prime l u hl hlow K k hk hkBound d hOddC band slot δ ξ
    rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    m mp z zp hm hmp hz hzp hmK hmpK hNe hShift hDivMp hDivM
    buf a b hSmooth hBufSupport
  dsimp only
  intro hGhost
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let A := parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi m mp z zp
  let Wproj := (A*alpha m*star (alpha mp)) *
    (if (8*k)∣(mp:ℤ)-(m:ℤ) ∧ Odd (((mp:ℤ)-(m:ℤ))/(8*k))
     then (1:ℂ) else 0)
  let f : ℂ := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
    (parityOriginalHistoricalRealLogTriple434 U Z m mp z)
  change Wproj * f = 0
  by_cases hMask : (8*k)∣(mp:ℤ)-(m:ℤ) ∧ Odd (((mp:ℤ)-(m:ℤ))/(8*k))
  · let eInt : ℤ := ((mp:ℤ)-(m:ℤ))/(8*k)
    have hDet : (mp:ℤ)-(m:ℤ)=eInt*(8*k) := by
      exact (Int.ediv_mul_cancel hMask.1).symm
    have hPoint := hProj.2 prime l u hl hlow K (8*k) (mul_ne_zero (by norm_num) hk)
      (parity_eight_k_bound434_four L Ck hGhostL.1 k hkBound)
      d band slot δ ξ rho xi1 xi2 xi3 signed m mp z zp
    change Wproj = ∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
      parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
        (let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
          (2*(8*k).natAbs) chi 0 0
         parityOriginalHistoricalB633PhysicalPairTerm434
          L rho xi1 xi2 xi3 signed alpha F.residual
          (2*(8*k).natAbs) chi F.lo F.hi m mp z zp) at hPoint
    rw [hPoint,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro chi hchi
    let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
      (2*(8*k).natAbs) chi 0 0
    have hZero := hGhostL.2 hLw prime l u hl hlow K k hk hkBound
      d hOddC band slot δ ξ chi rho xi1 xi2 xi3 U E V Z signed m mp z zp
      eInt hU hE hV hZ hm hmp hz hzp hDyad hNe hDet hMask.2
      hShift hDivMp hDivM buf a b hSmooth hBufSupport hGhost
    change parityOriginalHistoricalB633PhysicalPairTerm434
      L rho xi1 xi2 xi3 signed alpha F.residual
      (2*(8*k).natAbs) chi F.lo F.hi m mp z zp * f = 0 at hZero
    calc
      _ = parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
        (parityOriginalHistoricalB633PhysicalPairTerm434
          L rho xi1 xi2 xi3 signed alpha F.residual
          (2*(8*k).natAbs) chi F.lo F.hi m mp z zp * f) := by ring
      _ = 0 := by rw [hZero]; ring
  · have hW : Wproj=0 := by
      dsimp [Wproj]
      simp [hMask]
    simp [hW]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 2200000
/-- The ORIGINAL Parity (4.16) whole-character projective Fourier-ball
identity with an ARBITRARY complex index-dependent weight g_i. This
allows the LITERAL smooth dyadic ψ(z/Z) to be inserted BEFORE
Fourier-ball truncation and character summation, preserving every
original core, signed epsilon, H0 residual, and nonlinear Schwartz
η_eη_n, and does not assume that a complex subfamily is monotone.
For g_i=ψ(z_i/Z) this is precisely the source-relevant extension.
No source e,n image equality or spectral saving is claimed. -/
theorem parity_eventually_original_unrestricted_actual_B633_psi_weighted_projected_fourier_ball434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (rho xi1 xi2 xi3 : ℝ) (signed : Bool)
        {ι : Type} [DecidableEq ι] (s : Finset ι)
        (m mp z zp : ι → ℕ)
        (g : ι → ℂ)
        (t : ι → EuclideanSpace ℝ (Fin 3))
        (f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) (R : ℝ),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*k.natAbs) (1 : DirichletCharacter ℂ (2*k.natAbs)) 0 0
      let A : ι → ℂ := fun i => g i * parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
        (m i) (mp i) (z i) (zp i)
      let Wodd : ι → ℂ := fun i => A i*alpha (m i)*star (alpha (mp i))*
        (if k∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/k)
          then (1:ℂ) else 0)
      (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤R}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434 s Wodd t f ζ) =
      ∑chi : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs chi *
        (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤R}:Set _),
          parityOriginal3DPhysicalFiniteTwistedSource434 s
            (fun i => g i *
              (let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
                (2*k.natAbs) chi 0 0
              parityOriginalHistoricalB633PhysicalPairTerm434
                L rho xi1 xi2 xi3 signed alpha F.residual
                (2*k.natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)))
            t f ζ) := by
  filter_upwards [parity_eventually_original_actual_alpha_odd_e_projected_fourier_ball434_four
    S beta gamma Ck hS hbeta hgamma] with L hProj
  refine ⟨hProj.1,?_⟩
  intro prime l u hl hlow K k hk hkBound d band slot δ ξ
    rho xi1 xi2 xi3 signed ι decι s m mp z zp g t f R
  dsimp only
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*k.natAbs) (1 : DirichletCharacter ℂ (2*k.natAbs)) 0 0
  let A : ι → ℂ := fun i => g i * parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    (m i) (mp i) (z i) (zp i)
  let Wodd : ι → ℂ := fun i => A i*alpha (m i)*star (alpha (mp i))*
    (if k∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/k)
      then (1:ℂ) else 0)
  have hBall := hProj.2 prime l u hl hlow K k hk hkBound
    s m mp A t f R
  dsimp only at hBall
  change (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤R}:Set _),
    parityOriginal3DPhysicalFiniteTwistedSource434 s Wodd t f ζ) = _
  rw [hBall]
  apply Finset.sum_congr rfl
  intro chi hchi
  congr 1
  let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*k.natAbs) chi 0 0
  have hInv := parity_original_historical_B633_reserved_source_chi_invariant434
    d L band slot δ ξ K alpha (2*k.natAbs) chi 1
  have hW : (fun i : ι => (A i*alpha (m i)*star (alpha (mp i))) *
      chi (mp i:ZMod (2*k.natAbs)) *
      star (chi (m i:ZMod (2*k.natAbs)))) =
      (fun i : ι => g i * parityOriginalHistoricalB633PhysicalPairTerm434
        L rho xi1 xi2 xi3 signed alpha F.residual
        (2*k.natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)) := by
    funext i
    have hChar := parity_original_historical_B633_full_character_factor434
      L rho xi1 xi2 xi3 signed alpha F.residual
      (2*k.natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
    rw [hChar]
    dsimp only [A]
    rw [hInv.1,hInv.2.1,hInv.2.2]
    ring
  rw [hW]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 2500000
/-- Original Parity (4.16) complete character-summed Fourier-ball equality
with arbitrary complex ψ-like weight g(z,m',m), before and after the
ONLY justified cofactor index filters m,m' ∈ K and m != m'.
These filters are removed from the FULL character sum, not from each
individual χ separately. Source alpha, H0, W1 and signed epsilon
remain literal; no n/e physical mask is inserted. -/
theorem parity_eventually_original_unrestricted_actual_B633_psi_full_chi_carrier_filter434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (rho xi1 xi2 xi3 : ℝ) (signed : Bool)
        {ι : Type} [DecidableEq ι] (s : Finset ι)
        (m mp z zp : ι → ℕ)
        (g : ι → ℂ)
        (t : ι → EuclideanSpace ℝ (Fin 3))
        (f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) (T : ℝ),
      let good : ι → Prop := fun i => m i∈K ∧ mp i∈K ∧ m i≠mp i
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*k.natAbs) (1 : DirichletCharacter ℂ (2*k.natAbs)) 0 0
      let A : ι → ℂ := fun i => g i * parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
        (m i) (mp i) (z i) (zp i)
      let Wchi : DirichletCharacter ℂ (2*k.natAbs) → ι → ℂ := fun chi i =>
        let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
          (2*k.natAbs) chi 0 0
        g i * parityOriginalHistoricalB633PhysicalPairTerm434
          L rho xi1 xi2 xi3 signed alpha F.residual
          (2*k.natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
      (∑chi : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs chi *
          (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
            parityOriginal3DPhysicalFiniteTwistedSource434 s (Wchi chi) t f ζ)) =
      (∑chi : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs chi *
          (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
            parityOriginal3DPhysicalFiniteTwistedSource434
              (s.filter good) (Wchi chi) t f ζ)) := by
  filter_upwards [parity_eventually_original_unrestricted_actual_B633_psi_weighted_projected_fourier_ball434_four
    S beta gamma Ck hS hbeta hgamma] with L hProj
  refine ⟨hProj.1,?_⟩
  intro prime l u hl hlow K k hk hkBound d band slot δ ξ
    rho xi1 xi2 xi3 signed ι decι s m mp z zp g t f T
  dsimp only
  let good : ι → Prop := fun i => m i∈K ∧ mp i∈K ∧ m i≠mp i
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*k.natAbs) (1 : DirichletCharacter ℂ (2*k.natAbs)) 0 0
  let A : ι → ℂ := fun i => g i * parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    (m i) (mp i) (z i) (zp i)
  let Wchi : DirichletCharacter ℂ (2*k.natAbs) → ι → ℂ := fun chi i =>
    let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
      (2*k.natAbs) chi 0 0
    g i * parityOriginalHistoricalB633PhysicalPairTerm434
      L rho xi1 xi2 xi3 signed alpha F.residual
      (2*k.natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
  let Wproj : ι → ℂ := fun i => A i*alpha (m i)*star (alpha (mp i))*
    (if k∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/k)
     then (1:ℂ) else 0)
  have hFull := hProj.2 prime l u hl hlow K k hk hkBound
    d band slot δ ξ rho xi1 xi2 xi3 signed s m mp z zp g t f T
  have hRestr := hProj.2 prime l u hl hlow K k hk hkBound
    d band slot δ ξ rho xi1 xi2 xi3 signed (s.filter good)
    m mp z zp g t f T
  have hFilter := parity_original_actual_odd_projector_ball_carrier_filter434
    s K (b629ActualFineAlpha434 prime L S gamma l u) k m mp A t f T
  change (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434 s Wproj t f ζ) =
    (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434 (s.filter good) Wproj t f ζ)
    at hFilter
  change (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434 s Wproj t f ζ) =
    ∑chi : DirichletCharacter ℂ (2*k.natAbs),
      parityShiftTwoMaskCoefficient434 k.natAbs chi *
      (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434 s (Wchi chi) t f ζ)
    at hFull
  change (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434 (s.filter good) Wproj t f ζ) =
    ∑chi : DirichletCharacter ℂ (2*k.natAbs),
      parityShiftTwoMaskCoefficient434 k.natAbs chi *
      (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434
          (s.filter good) (Wchi chi) t f ζ)
    at hRestr
  exact hFull.symm.trans (hFilter.trans hRestr)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 2400000
/-- Original B633 χ-projected low-frequency Fourier-BALL transfer
with an ARBITRARY complex scalar index weight g_i (particularly
Parity's fixed smooth dyadic ψ(z/Z)). The physical complement has zero
FULL SOURCE Fourier signal only after the exact χ projector, while
its ball is explicitly paid by the true ψ-weighted positive mass
and Schwartz moment/T^H. Original residual H0, W1, ε, actual α,
positive cofactor/divisor carrier and true h=-2 shift remain literal.
No per-character signed-subset inequality or new analytic saving. -/
theorem parity_eventually_original_full_chi_actual_B633_psi_ball_le_signed_correlator434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 8≤L ∧
      ∀ (hLw : 8≤L) (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (hOddC : parityOriginalOddCarrier434Four d L)
        (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (rho xi1 xi2 xi3 U E V Z : ℝ) (signed : Bool),
      0<U → 0<E → 0<V → 0<Z →
      (∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)≤2*U) →
      ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
        (m mp z zp : ι → ℕ) (g : ι → ℂ),
      (∀ i∈s, 0 < m i ∧ 0 < mp i ∧ 0 < z i ∧ 0 < zp i ∧
        m i ∈ K ∧ mp i ∈ K ∧ m i ≠ mp i ∧
        (z i:ℤ)+2*k=(zp i:ℤ) ∧
        mp i∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (z i) ∧
        m i∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (zp i)) →
      ∀ (buf : ℝ → ℂ) (a b : ℝ)
        (hSmooth : ContDiff ℝ ∞ buf)
        (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
        (H : ℕ) (T : ℝ), 0<T →
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
      let A : ι → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
        (m i) (mp i) (z i) (zp i)
      let Wproj : ι → ℂ := fun i => g i * A i*alpha (m i)*star (alpha (mp i))*
        (if (8*k)∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/(8*k))
         then (1:ℂ) else 0)
      let Wchi : DirichletCharacter ℂ (2*(8*k).natAbs) → ι → ℂ := fun chi i =>
        let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
          (2*(8*k).natAbs) chi 0 0
        g i * parityOriginalHistoricalB633PhysicalPairTerm434
          L rho xi1 xi2 xi3 signed alpha F.residual
          (2*(8*k).natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
      let physical : ι → Prop := fun i =>
        ∃ en : ℕ, Odd en ∧ 0 < en ∧
          ∃ n : ℕ,
            n∈parityOriginalHistoricalFullNEnvelope434 V ∧
            (mp i,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
              d L band slot δ (Nat.ceil (6*U*V)) en (m i) K
              (parityOriginalHistoricalFullNEnvelope434 V) k
              (parityOriginalHistoricalActualZDyadicScale434 (z i)) ∧
            parityOriginalHistoricalCanonicalZ434Four en (m i) (mp i) n=z i
      let t : ι → EuclideanSpace ℝ (Fin 3) := fun i =>
        parityOriginalHistoricalRealLogTriple434 U Z (m i) (mp i) (z i)
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
      ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
          parityOriginal3DPhysicalFiniteTwistedSource434
            (s.filter physical) Wproj t f ζ‖ ≤
      ‖∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
          parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
            (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
              parityOriginal3DPhysicalFiniteTwistedSource434
                s (Wchi chi) t f ζ)‖ +
      parityOriginal3DPhysicalFiniteCoefficientMass434
        (s.filter (fun i => ¬physical i)) Wproj *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H) := by
  filter_upwards [parity_eventually_original_full_chi_B633_ghost_weighted_zero434_four
      S beta gamma Ck hS hbeta hgamma,
    parity_eventually_original_unrestricted_actual_B633_psi_weighted_projected_fourier_ball434_four
      S beta gamma (Ck+1) hS hbeta hgamma] with L hGhostL hProjL
  refine ⟨hGhostL.1,?_⟩
  intro hLw prime l u hl hlow K k hk hkBound d hOddC band slot δ ξ
    rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    ι decι s m mp z zp g hCarrier buf a b hSmooth hBufSupport H T hT
  dsimp only
  classical
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let A : ι → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    (m i) (mp i) (z i) (zp i)
  let Wproj : ι → ℂ := fun i => g i*A i*alpha (m i)*star (alpha (mp i))*
    (if (8*k)∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/(8*k))
     then (1:ℂ) else 0)
  let Wchi : DirichletCharacter ℂ (2*(8*k).natAbs) → ι → ℂ := fun chi i =>
    let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
      (2*(8*k).natAbs) chi 0 0
    g i * parityOriginalHistoricalB633PhysicalPairTerm434
      L rho xi1 xi2 xi3 signed alpha F.residual
      (2*(8*k).natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
  let physical : ι → Prop := fun i =>
    ∃ en : ℕ, Odd en ∧ 0 < en ∧ ∃ n : ℕ,
      n∈parityOriginalHistoricalFullNEnvelope434 V ∧
      (mp i,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
        d L band slot δ (Nat.ceil (6*U*V)) en (m i) K
        (parityOriginalHistoricalFullNEnvelope434 V) k
        (parityOriginalHistoricalActualZDyadicScale434 (z i)) ∧
      parityOriginalHistoricalCanonicalZ434Four en (m i) (mp i) n=z i
  let t : ι → EuclideanSpace ℝ (Fin 3) := fun i =>
    parityOriginalHistoricalRealLogTriple434 U Z (m i) (mp i) (z i)
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
  have hWeighted : ∀i∈s, ¬physical i → Wproj i*f (t i)=0 := by
    intro i hi hnot
    rcases hCarrier i hi with ⟨hm,hmp,hz,hzp,hmK,hmpK,hNe,hShift,hDivMp,hDivM⟩
    have hZero := hGhostL.2 hLw prime l u hl hlow K k hk hkBound
      d hOddC band slot δ ξ rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
      (m i) (mp i) (z i) (zp i) hm hmp hz hzp hmK hmpK hNe
      hShift hDivMp hDivM buf a b hSmooth hBufSupport hnot
    change (A i*alpha (m i)*star (alpha (mp i))*
      (if (8*k)∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/(8*k))
       then (1:ℂ) else 0))*f (t i)=0 at hZero
    change (g i*A i*alpha (m i)*star (alpha (mp i))*
      (if (8*k)∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/(8*k))
       then (1:ℂ) else 0))*f (t i)=0
    calc
      _ = g i * ((A i*alpha (m i)*star (alpha (mp i))*
        (if (8*k)∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/(8*k))
         then (1:ℂ) else 0))*f (t i)) := by ring
      _ = 0 := by rw [hZero]; ring
  have hTransfer := parity_original_historical_weighted_3d_source_ball_le_full_plus_ghost434
    s physical Wproj t H L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
    T hT hWeighted
  have hProject := hProjL.2 prime l u hl hlow K (8*k) (mul_ne_zero (by norm_num) hk)
    (parity_eight_k_bound434_four L Ck hGhostL.1 k hkBound)
    d band slot δ ξ rho xi1 xi2 xi3 signed s m mp z zp g t f T
  change (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434 s Wproj t f ζ) =
    ∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
      parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
      (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434 s (Wchi chi) t f ζ) at hProject
  rw [hProject] at hTransfer
  exact hTransfer
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 2400000
/-- Source-true arbitrary smooth ψ-like complex weight B633 physical
Fourier-ball inequality on the entire unrestricted original (z,m',m)
cofactor index family, without manually gated K or offdiagonal
subsets. The full Parity character projector is applied before removing
those indices and before Fourier truncation. Explicit ghost coefficient
mass, actual 3D Schwartz moment and true W1/parity/H0 remain unchanged.
The original source-to-unrestricted Sigma geometric bijection and
uniform full k,Z/branch sum remain separate debts. -/
theorem parity_eventually_original_unrestricted_actual_B633_psi_ball_le_full_chi_correlator434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 8≤L ∧
      ∀ (hLw : 8≤L) (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (hOddC : parityOriginalOddCarrier434Four d L)
        (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (rho xi1 xi2 xi3 U E V Z : ℝ) (signed : Bool),
      0<U → 0<E → 0<V → 0<Z →
      (∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)≤2*U) →
      ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
        (m mp z zp : ι → ℕ) (g : ι → ℂ),
      (∀ i∈s, 0 < m i ∧ 0 < mp i ∧ 0 < z i ∧ 0 < zp i ∧
          (z i:ℤ)+2*k=(zp i:ℤ) ∧
        mp i∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (z i) ∧
        m i∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (zp i)) →
      ∀ (buf : ℝ → ℂ) (a b : ℝ)
        (hSmooth : ContDiff ℝ ∞ buf)
        (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
        (H : ℕ) (T : ℝ), 0<T →
      let good : ι → Prop := fun i => m i∈K ∧ mp i∈K ∧ m i≠mp i
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
      let A : ι → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
        (m i) (mp i) (z i) (zp i)
      let Wproj : ι → ℂ := fun i => g i*A i*alpha (m i)*star (alpha (mp i))*
        (if (8*k)∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/(8*k))
         then (1:ℂ) else 0)
      let Wchi : DirichletCharacter ℂ (2*(8*k).natAbs) → ι → ℂ := fun chi i =>
        let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
          (2*(8*k).natAbs) chi 0 0
        g i * parityOriginalHistoricalB633PhysicalPairTerm434
          L rho xi1 xi2 xi3 signed alpha F.residual
          (2*(8*k).natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
      let physical : ι → Prop := fun i =>
        ∃ en : ℕ, Odd en ∧ 0 < en ∧
          ∃ n : ℕ,
            n∈parityOriginalHistoricalFullNEnvelope434 V ∧
            (mp i,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
              d L band slot δ (Nat.ceil (6*U*V)) en (m i) K
              (parityOriginalHistoricalFullNEnvelope434 V) k
              (parityOriginalHistoricalActualZDyadicScale434 (z i)) ∧
            parityOriginalHistoricalCanonicalZ434Four en (m i) (mp i) n=z i
      let t : ι → EuclideanSpace ℝ (Fin 3) := fun i =>
        parityOriginalHistoricalRealLogTriple434 U Z (m i) (mp i) (z i)
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
      ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
          parityOriginal3DPhysicalFiniteTwistedSource434
            (s.filter physical) Wproj t f ζ‖ ≤
      ‖∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
          parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
            (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
              parityOriginal3DPhysicalFiniteTwistedSource434
                s (Wchi chi) t f ζ)‖ +
      parityOriginal3DPhysicalFiniteCoefficientMass434
        ((s.filter good).filter (fun i => ¬physical i)) Wproj *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H) := by
  filter_upwards [parity_eventually_original_full_chi_actual_B633_psi_ball_le_signed_correlator434_four
      S beta gamma Ck hS hbeta hgamma,
    parity_eventually_original_unrestricted_actual_B633_psi_full_chi_carrier_filter434_four
      S beta gamma (Ck+1) hS hbeta hgamma] with L hOldL hIndexL
  refine ⟨hOldL.1,?_⟩
  intro hLw prime l u hl hlow K k hk hkBound d hOddC band slot δ ξ
    rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    ι decι s m mp z zp g hCarrier buf a b hSmooth hBufSupport H T hT
  dsimp only
  classical
  let good : ι → Prop := fun i => m i∈K ∧ mp i∈K ∧ m i≠mp i
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let A : ι → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    (m i) (mp i) (z i) (zp i)
  let Wproj : ι → ℂ := fun i => g i*A i*alpha (m i)*star (alpha (mp i))*
    (if (8*k)∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/(8*k))
     then (1:ℂ) else 0)
  let Wchi : DirichletCharacter ℂ (2*(8*k).natAbs) → ι → ℂ := fun chi i =>
    let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
      (2*(8*k).natAbs) chi 0 0
    g i * parityOriginalHistoricalB633PhysicalPairTerm434
      L rho xi1 xi2 xi3 signed alpha F.residual
      (2*(8*k).natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
  let physical : ι → Prop := fun i =>
    ∃ en : ℕ, Odd en ∧ 0 < en ∧ ∃ n : ℕ,
      n∈parityOriginalHistoricalFullNEnvelope434 V ∧
      (mp i,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
        d L band slot δ (Nat.ceil (6*U*V)) en (m i) K
        (parityOriginalHistoricalFullNEnvelope434 V) k
        (parityOriginalHistoricalActualZDyadicScale434 (z i)) ∧
      parityOriginalHistoricalCanonicalZ434Four en (m i) (mp i) n=z i
  let t : ι → EuclideanSpace ℝ (Fin 3) := fun i =>
    parityOriginalHistoricalRealLogTriple434 U Z (m i) (mp i) (z i)
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
  have hCarrierGood : ∀i∈s.filter good,
      0 < m i ∧ 0 < mp i ∧ 0 < z i ∧ 0 < zp i ∧
      m i∈K ∧ mp i∈K ∧ m i≠mp i ∧
      (z i:ℤ)+2*k=(zp i:ℤ) ∧
      mp i∣sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (z i) ∧
      m i∣sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (zp i) := by
    intro i hi
    have hs := (Finset.mem_filter.mp hi).1
    obtain ⟨hmK,hmpK,hNe⟩ := (Finset.mem_filter.mp hi).2
    rcases hCarrier i hs with ⟨hm,hmp,hz,hzp,hShift,hDivMp,hDivM⟩
    exact ⟨hm,hmp,hz,hzp,hmK,hmpK,hNe,hShift,hDivMp,hDivM⟩
  have hBound := hOldL.2 hLw prime l u hl hlow K k hk hkBound
    d hOddC band slot δ ξ rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    (s.filter good) m mp z zp g hCarrierGood
    buf a b hSmooth hBufSupport H T hT
  have hIndex := hIndexL.2 prime l u hl hlow K (8*k) (mul_ne_zero (by norm_num) hk)
    (parity_eight_k_bound434_four L Ck hOldL.1 k hkBound)
    d band slot δ ξ rho xi1 xi2 xi3 signed s m mp z zp g t f T
  have hPhysFilter := parity_original_actual_odd_projector_ball_carrier_filter434
    (s.filter physical) K (b629ActualFineAlpha434 prime L S gamma l u)
    (8*k) m mp (fun i => g i*A i) t f T
  have hSwap : (s.filter physical).filter good =
      (s.filter good).filter physical := by
    ext i
    simp only [Finset.mem_filter]
    tauto
  change (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434 (s.filter physical) Wproj t f ζ) =
    (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434
        ((s.filter physical).filter good) Wproj t f ζ) at hPhysFilter
  rw [hSwap] at hPhysFilter
  change (∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
      parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
      (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434 s (Wchi chi) t f ζ)) =
    (∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
      parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
      (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434
          (s.filter good) (Wchi chi) t f ζ)) at hIndex
  dsimp only at hBound
  rw [← hPhysFilter, ← hIndex] at hBound
  exact hBound
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 2650000
/-- ACTUAL unrestricted Parity(4.17) positive Sigma(z,m',m), not an
arbitrary manually gated family: original smooth dyadic ψ(z/Z)
weights and the exact full odd-e character projector are applied
to every original B633 H0/α/W1/ε cofactor pair before 3D ball
truncation. Physical B509 source e/n events are controlled by the
whole unrestricted original χ sum plus the genuine Schwartz ghost
mass/T^H. The only z hypothesis is source-positive N; it does not
assume a sharp source e/n gate or a spectral saving on a subset. -/
theorem parity_eventually_original_actual_B633_positive_sigma_psi_ball_le_full_chi434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 8≤L ∧
      ∀ (hLw : 8≤L) (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (hOddC : parityOriginalOddCarrier434Four d L)
        (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (rho xi1 xi2 xi3 U E V Z : ℝ) (signed : Bool),
      0<U → 0<E → 0<V → 0<Z →
      (∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)≤2*U) →
      ∀ (N : Finset ℕ), (∀ z∈N,0<z) →
      ∀ (buf : ℝ → ℂ) (a b : ℝ)
        (hSmooth : ContDiff ℝ ∞ buf)
        (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
        (H : ℕ) (T : ℝ), 0<T →
      let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
      let s : Finset I := parityOriginalHistoricalActualB633PositiveSigma434 L k N
      let m : I → ℕ := fun i => i.2.2
      let mp : I → ℕ := fun i => i.2.1
      let z : I → ℕ := fun i => i.1
      let zp : I → ℕ := fun i => (((i.1:ℤ)+2*k).toNat)
      let g : I → ℂ := fun i => parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z)
      let good : I → Prop := fun i => m i∈K ∧ mp i∈K ∧ m i≠mp i
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
      let A : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
        L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
        (m i) (mp i) (z i) (zp i)
      let Wproj : I → ℂ := fun i => g i*A i*alpha (m i)*star (alpha (mp i))*
        (if (8*k)∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/(8*k))
         then (1:ℂ) else 0)
      let Wchi : DirichletCharacter ℂ (2*(8*k).natAbs) → I → ℂ := fun chi i =>
        let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
          (2*(8*k).natAbs) chi 0 0
        g i * parityOriginalHistoricalB633PhysicalPairTerm434
          L rho xi1 xi2 xi3 signed alpha F.residual
          (2*(8*k).natAbs) chi F.lo F.hi (m i) (mp i) (z i) (zp i)
      let physical : I → Prop := fun i =>
        ∃ en : ℕ, Odd en ∧ 0 < en ∧
          ∃ n : ℕ,
            n∈parityOriginalHistoricalFullNEnvelope434 V ∧
            (mp i,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
              d L band slot δ (Nat.ceil (6*U*V)) en (m i) K
              (parityOriginalHistoricalFullNEnvelope434 V) k
              (parityOriginalHistoricalActualZDyadicScale434 (z i)) ∧
            parityOriginalHistoricalCanonicalZ434Four en (m i) (mp i) n=z i
      let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
        parityOriginalHistoricalRealLogTriple434 U Z (m i) (mp i) (z i)
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
      ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
          parityOriginal3DPhysicalFiniteTwistedSource434
            (s.filter physical) Wproj t f ζ‖ ≤
      ‖∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
          parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
            (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
              parityOriginal3DPhysicalFiniteTwistedSource434
                s (Wchi chi) t f ζ)‖ +
      parityOriginal3DPhysicalFiniteCoefficientMass434
        ((s.filter good).filter (fun i => ¬physical i)) Wproj *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H) := by
  filter_upwards [parity_eventually_original_unrestricted_actual_B633_psi_ball_le_full_chi_correlator434_four
      S beta gamma Ck hS hbeta hgamma] with L hMain
  refine ⟨hMain.1,?_⟩
  intro hLw prime l u hl hlow K k hk hkBound d hOddC band slot δ ξ
    rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    N hN buf a b hSmooth hBufSupport H T hT
  dsimp only
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let s : Finset I := parityOriginalHistoricalActualB633PositiveSigma434 L k N
  let m : I → ℕ := fun i => i.2.2
  let mp : I → ℕ := fun i => i.2.1
  let z : I → ℕ := fun i => i.1
  let zp : I → ℕ := fun i => (((i.1:ℤ)+2*k).toNat)
  let g : I → ℂ := fun i => parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z)
  have hCarrier : ∀ i ∈ s, 0 < m i ∧ 0 < mp i ∧ 0 < z i ∧
      0 < zp i ∧ (z i:ℤ)+2*k=(zp i:ℤ) ∧
      mp i∣sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (z i) ∧
      m i∣sourceOriginalOrdinaryPart
        (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) (zp i) := by
    intro i hi
    exact parity_original_historical_actual_positive_sigma_is_legal_cofactor434
      L k N hN i hi
  exact hMain.2 hLw prime l u hl hlow K k hk hkBound
    d hOddC band slot δ ξ rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    s m mp z zp g hCarrier buf a b hSmooth hBufSupport H T hT
end Green64Analytic.Parity
end
end
