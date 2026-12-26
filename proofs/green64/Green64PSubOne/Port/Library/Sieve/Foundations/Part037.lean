module

public import Green64.Library.Sieve.Foundations.Part037
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part036

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part037` to the shift 4u+1.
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
set_option maxHeartbeats 3300000
/-- Fixed original k,Z FULL-ODD physical post-Cauchy complex Fourier
ball is bounded by the genuine unrestricted signed Parity(4.17) chi
correlation PLUS TWO source-paid Schwartz ghost moments. The source
integrand genuinely sums every odd e and all m,m',n, with no Pfree-e
gate or guessed multiplicity. The true Parity 2|k| projector is inserted
before complex norm and before Fourier truncation, and the actual
B509 H0/W1/epsilon and b629 fine alpha are kept literal. It does
NOT assert the full k/Z/fine-cell original Type II or sieve. -/
theorem parity_eventually_original_actual_Bprime_all_m_projected_ball_le_eq417_plus_two_ghost434_four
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
      |((2*k:ℤ):ℝ)|≤Z/128 →
      ∀ (buf : ℝ → ℂ) (a b : ℝ)
        (hSmooth : ContDiff ℝ ∞ buf)
        (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
        (H : ℕ) (T : ℝ), 0<T →
      let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
      let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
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
      let image : I → Prop := fun i =>
        parityOriginalHistoricalFullOddPsiImageAtSigma434Four
          d L E V Z band slot δ (Nat.ceil (6*U*V)) K k alpha i
      let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
        parityOriginalHistoricalRealLogTriple434 U Z (m i) (mp i) (z i)
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
      let Ssrc : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun m =>
        parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
          d L E V band slot δ (Nat.ceil (6*U*V)) m K k
      let phi : ℕ → (ℕ × (ℕ × ℕ)) → I :=
        parityOriginalHistoricalUngatedSourceToSigma434Four
      ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
          (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
            (∑m0∈K, ∑q∈Ssrc m0,
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four q.1 m0 q.2.1 q.2.2:ℝ)/Z) *
              alpha m0 * star (alpha q.2.1) *
              (A (phi m0 q) *
                (if (8*k)∣((phi m0 q).2.1:ℤ)-((phi m0 q).2.2:ℤ) ∧
                  Odd (((((phi m0 q).2.1:ℤ)-((phi m0 q).2.2:ℤ))/(8*k)))
                 then (1:ℂ) else 0)) *
              parityOriginal3DPhysicalLogFourierPhase434 ζ (t (phi m0 q)))‖ ≤
      ‖∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
          parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
            (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
              (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
              (let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
                  (2*(8*k).natAbs) chi 0 0
               parityOriginalHistoricalActualB633FullFourierCofactor434
                 L rho xi1 xi2 xi3 U Z k N alpha F.residual
                 (2*(8*k).natAbs) chi F.lo F.hi signed
                 parityOriginalHistoricalDyadicSmoothPsi434 ζ))‖ +
      2 * ((L^(2*parityOriginalW1PolylogExponent434)*
          ((Nat.ceil (65*Z):ℕ):ℝ)*
          (1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15) *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)) := by
  filter_upwards
    [parity_eventually_original_actual_B633_full_odd_source_image_psi_ball_le_eq417_plus_two_ghost434_four
       S beta gamma Ck hS hbeta hgamma,
     parity_actual_fine_K_restricted_rough434 S beta gamma hS hbeta hgamma]
    with L hCorr hRough
  refine ⟨hCorr.1,?_⟩
  intro hLw prime l u hl hlow K k hk hkBound d hOddC band slot δ ξ
    rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    hkZ buf a b hSmooth hBufSupport H T hT
  classical
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*(8*k).natAbs) (1 : DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let A : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
  let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
    parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
  have hN : ∀z∈N, 0<z := by
    intro z hz
    exact (Finset.mem_Icc.mp hz).1
  have hOld := hCorr.2 hLw prime l u hl hlow K k hk hkBound
    d hOddC band slot δ ξ rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ
    hDyad N hN hkZ buf a b hSmooth hBufSupport H T hT
  have hActualRough (n : ℕ) (hn : alpha n≠0) :
      sourceD20Rough (Real.exp (Real.sqrt L)) n :=
    hRough prime l u hl hlow K n hn
  have hSupportAlpha (n : ℕ) (hn : alpha n≠0) : n∈K := by
    by_contra hnot
    have hz : alpha n=0 := by simp [alpha,restrictSequence,hnot]
    exact hn hz
  have hBridge :=
    parity_original_full_odd_Bprime_all_m_projected_fourier_ball_eq_source_image434_four
      d L E V U Z hLw hU hE hV hZ band slot δ
      (Nat.ceil (6*U*V)) K k hk alpha hActualRough hSupportAlpha A
      buf a b hSmooth hBufSupport T
  dsimp only at hOld hBridge ⊢
  -- The two terms have identical source indices and complete Schwartz
  -- Fourier kernel; only the commutative order of the five pair weights
  -- differs between their two previously checked normal forms.
  rw [hBridge]
  convert hOld using 1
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
set_option maxHeartbeats 3600000
/-- The ACTUAL source all-odd physical Bprime Fourier ball itself
(with NO projected factor inserted in its original term) satisfies
unrestricted signed Parity (4.17) plus BOTH paid ghost bounds. The
projector 1 is inserted into every actual physical (e,m,m',n)
source atom by the independently native-proved whole-character
mask one, BEFORE restricting the complex sum or Fourier integral.
No false individual Dirichlet-character vanishing or signed subsum
norm monotonicity is used. Still fixed original k and dyadic Z;
global type-II k/Z/fine-cell summation is separate. -/
theorem parity_eventually_original_actual_Bprime_all_m_unmasked_ball_le_eq417_plus_two_ghost434_four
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
      |((2*k:ℤ):ℝ)|≤Z/128 →
      ∀ (buf : ℝ → ℂ) (a b : ℝ)
        (hSmooth : ContDiff ℝ ∞ buf)
        (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
        (H : ℕ) (T : ℝ), 0<T →
      let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
      let N : Finset ℕ := Finset.Icc 1 ⌊64*Z⌋₊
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
      let image : I → Prop := fun i =>
        parityOriginalHistoricalFullOddPsiImageAtSigma434Four
          d L E V Z band slot δ (Nat.ceil (6*U*V)) K k alpha i
      let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
        parityOriginalHistoricalRealLogTriple434 U Z (m i) (mp i) (z i)
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
      let Ssrc : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun m =>
        parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
          d L E V band slot δ (Nat.ceil (6*U*V)) m K k
      let phi : ℕ → (ℕ × (ℕ × ℕ)) → I :=
        parityOriginalHistoricalUngatedSourceToSigma434Four
      ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
          (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
            (∑m0∈K, ∑q∈Ssrc m0,
              parityOriginalHistoricalDyadicSmoothPsi434
                ((parityOriginalHistoricalCanonicalZ434Four q.1 m0 q.2.1 q.2.2:ℝ)/Z) *
              alpha m0 * star (alpha q.2.1) *
              A (phi m0 q) *
              parityOriginal3DPhysicalLogFourierPhase434 ζ (t (phi m0 q)))‖ ≤
      ‖∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
          parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
            (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
              (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
              (let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
                  (2*(8*k).natAbs) chi 0 0
               parityOriginalHistoricalActualB633FullFourierCofactor434
                 L rho xi1 xi2 xi3 U Z k N alpha F.residual
                 (2*(8*k).natAbs) chi F.lo F.hi signed
                 parityOriginalHistoricalDyadicSmoothPsi434 ζ))‖ +
      2 * ((L^(2*parityOriginalW1PolylogExponent434)*
          ((Nat.ceil (65*Z):ℕ):ℝ)*
          (1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15) *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H)) := by
  filter_upwards
    [parity_eventually_original_actual_Bprime_all_m_projected_ball_le_eq417_plus_two_ghost434_four
      S beta gamma Ck hS hbeta hgamma] with L hP
  refine ⟨hP.1,?_⟩
  intro hLw prime l u hl hlow K k hk hkBound d hOddC band slot δ ξ
    rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    hkZ buf a b hSmooth hBufSupport H T hT
  classical
  have hBound := hP.2 hLw prime l u hl hlow K k hk hkBound
    d hOddC band slot δ ξ rho xi1 xi2 xi3 U E V Z signed
    hU hE hV hZ hDyad hkZ buf a b hSmooth hBufSupport H T hT
  dsimp only at hBound ⊢
  convert hBound using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ζ
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro q hq
  have hMask := parity_original_all_m_full_odd_Bprime_source_character_mask_one434_four
    d L E V band slot δ (Nat.ceil (6*U*V)) m K k q hq
  -- The only difference is the already-proved whole-character
  -- projector equal to 1 at each genuine odd physical atom.
  simp only [hMask]
  ring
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
set_option maxHeartbeats 9000000
/-- The ACTUAL, literal B' full-odd low-frequency source signal,
not a new analytic majorant. The fixed parameters include the actual
fine b629 alpha and original source Q/P labels. Its fibre counts
one natural e,n,m,m',z source event with its true multiplicity; the
full character mask has already been inserted in the original atom.
The cutoff f is the original five-factor Parity (4.14) Schwartz kernel. -/
def parityOriginalActualBprimeFineLowfreqSignal434Four
    (d : ℕ) (L U E V : ℝ) (hLw : 8≤L) (Z : ℝ) (k : ℤ)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (freq : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (K : Finset ℕ) (alpha : ℕ → ℂ)
    (rho xi1 xi2 xi3 T : ℝ) (signed : Bool)
    (buf : ℝ → ℂ) (A : ℝ) (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → -Real.log A≤t ∧ t≤Real.log A) : ℂ :=
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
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
  ∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
    (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
      (∑m0∈K, ∑q∈sourceTerms m0,
        parityOriginalHistoricalDyadicSmoothPsi434
          ((parityOriginalHistoricalCanonicalZ434Four q.1 m0 q.2.1 q.2.2:ℝ)/Z) *
        alpha m0 * star (alpha q.2.1) *
        At (phi m0 q) *
        parityOriginal3DPhysicalLogFourierPhase434 ζ
          (parityOriginalHistoricalRealLogTriple434 U Z
            (phi m0 q).2.2 (phi m0 q).2.1 (phi m0 q).1))
end Green64Analytic.Parity
end
end
