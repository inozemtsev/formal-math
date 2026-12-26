module

public import Green64.Library.Sieve.Foundations.Part036
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part035

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part036` to the shift 4u+1.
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
set_option maxHeartbeats 2500000
/-- ACTUAL original Parity4.17 projected physical B509 terms outside the
FULL-ODD e<=2E,n<=3V correct SOURCE image have **zero full Fourier
signal**, pointwise after multiplication by the *original* nonlinear
η_eη_n Schwartz kernel. This is not zero at each χ separately and
not necessarily zero after restricting the Fourier integral to a
ball; the ball discrepancy must be paid by the source H-moment.

Here A is ANY character-free B633 physical atom (in application the
literal H0/W1/epsilon/phase B633 coefficient); the two actual fine
alpha factors, genuine smooth ψ_Z and original integer-odd projector
remain explicit. There is NO source e-Pfree or artificial sharp gate. -/
theorem parity_original_ungated_physical_outside_full_odd_image_weighted_zero434_four
    (d : ℕ) (L E V U Z : ℝ)
    (hL : 8≤L) (hE : 0 < E) (hV : 0 < V) (hU : 0 < U) (hZ : 0 < Z)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (k : ℤ) (hk : k≠0)
    (alpha : ℕ → ℂ) (i : Σ z : ℕ, Σ mp : ℕ, ℕ)
    (hz : 0 < i.1)
    (hPhysical : ∃ en : ℕ, Odd en ∧ 0 < en ∧
      ∃ n : ℕ,
        n∈parityOriginalHistoricalFullNEnvelope434 V ∧
        (i.2.1,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
          d L band slot δ Y en i.2.2 K
          (parityOriginalHistoricalFullNEnvelope434 V) k
          (parityOriginalHistoricalActualZDyadicScale434 i.1) ∧
        parityOriginalHistoricalCanonicalZ434Four en i.2.2 i.2.1 n=i.1)
    (hOutside : ¬parityOriginalHistoricalFullOddPsiImageAtSigma434Four
      d L E V Z band slot δ Y K k alpha i)
    (A : ℂ) (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b) :
    (parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
        A * alpha i.2.2 * star (alpha i.2.1) *
        (if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
         then (1:ℂ) else 0)) *
      parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
        (parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1) = 0 := by
  let g := parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z)
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
      (parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1)
  let w : ℂ := (g*A*alpha i.2.2*star (alpha i.2.1)*
      (if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
        then (1:ℂ) else 0))
  change w*f=0
  by_contra hnz
  have hg : g≠0 := by
    intro hzero
    apply hnz
    simp only [w,hzero,zero_mul]
  have ha : alpha i.2.2≠0 := by
    intro hzero
    apply hnz
    simp only [w,hzero,mul_zero,zero_mul]
  have hb : alpha i.2.1≠0 := by
    intro hzero
    apply hnz
    simp only [w,hzero,star_zero,mul_zero,zero_mul]
  have hf : f≠0 := by
    intro hzero
    apply hnz
    simp only [hzero,mul_zero]
  have himage := parity_original_ungated_physical_nonzero_implies_full_odd_psi_image434_four
    d L E V U Z hL hE hV hU hZ band slot δ Y K k hk alpha i hz
    hPhysical ha hb hg buf a b hSmooth hBufSupport hf
  exact hOutside himage
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 3300000
/-- The actual B509 source-image Fourier BALL, not only its full
Fourier integral, is controlled by the genuine physical source
ball PLUS the explicitly paid Schwartz moment of the extra physical
indices. The complete source image is the real full-odd-e<=2E,
n<=3V Q/P/H0 support with actual alpha and psi, no Pfree e.
The proof never bounds a selected complex sum by the unrestricted
signed sum; all missing physical terms have zero weighted full
Schwartz signal, so only their truncated Fourier tails are charged. -/
theorem parity_original_actual_full_odd_source_image_ball_le_physical_plus_ghost434_four
    (d : ℕ) (L E V U Z : ℝ)
    (hL : 8≤L) (hE : 0 < E) (hV : 0 < V) (hU : 0 < U) (hZ : 0 < Z)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (k : ℤ) (hk : k≠0)
    (alpha : ℕ → ℂ)
    (s : Finset (Σ z : ℕ, Σ mp : ℕ, ℕ))
    (hS : ∀i∈s,0 < i.1)
    (A : (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
    (H : ℕ) (T : ℝ) (hT : 0 < T) :
    let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
    let physical : I → Prop := fun i =>
      ∃ en : ℕ, Odd en ∧ 0 < en ∧ ∃n : ℕ,
        n∈parityOriginalHistoricalFullNEnvelope434 V ∧
        (i.2.1,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
          d L band slot δ Y en i.2.2 K
          (parityOriginalHistoricalFullNEnvelope434 V) k
          (parityOriginalHistoricalActualZDyadicScale434 i.1) ∧
        parityOriginalHistoricalCanonicalZ434Four en i.2.2 i.2.1 n=i.1
    let image : I → Prop := fun i =>
      parityOriginalHistoricalFullOddPsiImageAtSigma434Four
        d L E V Z band slot δ Y K k alpha i
    let W : I → ℂ := fun i =>
      parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z)*
        A i * alpha i.2.2 * star (alpha i.2.1)*
        (if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
          then (1:ℂ) else 0)
    let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
      parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1
    let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
    ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434
          (s.filter image) W t f ζ‖ ≤
    ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434
          (s.filter physical) W t f ζ‖ +
    parityOriginal3DPhysicalFiniteCoefficientMass434
      ((s.filter physical).filter (fun i => ¬image i)) W *
      (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H) := by
  classical
  dsimp only
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let physical : I → Prop := fun i =>
    ∃ en : ℕ, Odd en ∧ 0 < en ∧ ∃n : ℕ,
      n∈parityOriginalHistoricalFullNEnvelope434 V ∧
      (i.2.1,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
        d L band slot δ Y en i.2.2 K
        (parityOriginalHistoricalFullNEnvelope434 V) k
        (parityOriginalHistoricalActualZDyadicScale434 i.1) ∧
      parityOriginalHistoricalCanonicalZ434Four en i.2.2 i.2.1 n=i.1
  let image : I → Prop := fun i =>
    parityOriginalHistoricalFullOddPsiImageAtSigma434Four
      d L E V Z band slot δ Y K k alpha i
  let W : I → ℂ := fun i =>
    parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z)*
      A i*alpha i.2.2*star (alpha i.2.1)*
      (if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
        then (1:ℂ) else 0)
  let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
    parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1
  have hImagePhysical : ∀ i∈s, image i → physical i := by
    intro i hi him
    exact parity_original_ungated_actual_psi_source_image_implies_B633_physical434_four
      d L E V Z band slot δ Y i.2.2 K k alpha i him
  have hFilterEq : (s.filter physical).filter image=s.filter image := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1,
         (Finset.mem_filter.mp hi).2⟩
    · intro hi
      obtain ⟨hs,him⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hs,hImagePhysical i hs him⟩,him⟩
  have hZero : ∀i∈s.filter physical, ¬image i → W i *
      parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport (t i)=0 := by
    intro i hi hNot
    obtain ⟨hs,hPhys⟩ := Finset.mem_filter.mp hi
    exact parity_original_ungated_physical_outside_full_odd_image_weighted_zero434_four
      d L E V U Z hL hE hV hU hZ band slot δ Y K k hk
      alpha i (hS i hs) hPhys hNot (A i) buf a b hSmooth hBufSupport
  have hTransfer := parity_original_historical_weighted_3d_source_ball_le_full_plus_ghost434
    (s.filter physical) image W t H L hL U E (2*V) (8*Z) (8*k)
    buf a b hSmooth hBufSupport T hT hZero
  rw [hFilterEq] at hTransfer
  exact hTransfer
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 3200000
/-- REAL corrected full-odd e<=2E, n<=3V source-image projected
B633 lowfrequency 3D Fourier ball at fixed original (k,Z) is
controlled by the COMPLETE signed unrestricted Parity4.17 χ-summed
Fourier ball plus exactly TWICE the source-proven positive original
B633 Sigma ghost mass times true finite Schwartz H-moment/T^H.
The two charges are (a) source-image complement inside true B509
physical predicate, (b) physical complement inside unrestricted
Sigma. Both full Fourier ghost signals are zero for real source
reasons, and their BALL errors are paid without assuming signed
subsum monotonicity. The source-image has literal genuine b629 fine
alpha, original h=-2, full odd e with possible P-prime factors,
true C∞ psi_Z and H0/W1/epsilon cofactor atoms. This does NOT
identify the literal full Bprime physical-source coefficient outer
with the Sigma image Fourier source, or sum k,Z/fine families. -/
theorem parity_eventually_original_actual_B633_full_odd_source_image_psi_ball_le_eq417_plus_two_ghost434_four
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
        |((2*k:ℤ):ℝ)|≤Z/128 →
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
      let image : I → Prop := fun i =>
        parityOriginalHistoricalFullOddPsiImageAtSigma434Four
          d L E V Z band slot δ (Nat.ceil (6*U*V)) K k alpha i
      let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
        parityOriginalHistoricalRealLogTriple434 U Z (m i) (mp i) (z i)
      let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
      ‖∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
          parityOriginal3DPhysicalFiniteTwistedSource434
            (s.filter image) Wproj t f ζ‖ ≤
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
  filter_upwards [parity_eventually_original_actual_B633_psi_ball_le_eq417_plus_proven_polylog_ghost434_four
      S beta gamma Ck hS hbeta hgamma,
    parity_eventually_original_B633_any_sigma_ghost_positive_mass_polylog434_four
      S beta gamma Ck hS hbeta hgamma] with L hPhysicalL hGhostL
  refine ⟨hPhysicalL.1,?_⟩
  intro hLw prime l u hl hlow K k hk hkBound d hOddC band slot δ ξ
    rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    N hN hkZ buf a b hSmooth hBufSupport H T hT
  dsimp only
  classical
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let s : Finset I := parityOriginalHistoricalActualB633PositiveSigma434 L k N
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F0 := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*(8*k).natAbs) (1:DirichletCharacter ℂ (2*(8*k).natAbs)) 0 0
  let A : I → ℂ := fun i => parityOriginalHistoricalB633CharacterFreeAtom434
    L rho xi1 xi2 xi3 signed F0.residual F0.lo F0.hi
    i.2.2 i.2.1 i.1 (((i.1:ℤ)+2*k).toNat)
  let Wproj : I → ℂ := fun i =>
    parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z)*
      A i*alpha i.2.2*star (alpha i.2.1)*
      (if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
        then (1:ℂ) else 0)
  let physical : I → Prop := fun i =>
    ∃ en : ℕ, Odd en ∧ 0 < en ∧ ∃n : ℕ,
      n∈parityOriginalHistoricalFullNEnvelope434 V ∧
      (i.2.1,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
        d L band slot δ (Nat.ceil (6*U*V)) en i.2.2 K
        (parityOriginalHistoricalFullNEnvelope434 V) k
        (parityOriginalHistoricalActualZDyadicScale434 i.1) ∧
      parityOriginalHistoricalCanonicalZ434Four en i.2.2 i.2.1 n=i.1
  let image : I → Prop := fun i =>
    parityOriginalHistoricalFullOddPsiImageAtSigma434Four
      d L E V Z band slot δ (Nat.ceil (6*U*V)) K k alpha i
  let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
    parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
  let M : ℝ := L^(2*parityOriginalW1PolylogExponent434)*
    ((Nat.ceil (65*Z):ℕ):ℝ)*(1+Real.log ((Nat.ceil (65*Z):ℕ):ℝ))^15
  let B : ℝ := parityOriginal3DSourceMomentFiniteBudget434 H f/T^H
  let G : ℂ := ∑chi : DirichletCharacter ℂ (2*(8*k).natAbs),
    parityShiftTwoMaskCoefficient434 (8*k).natAbs chi *
      (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
        (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
        (let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
          (2*(8*k).natAbs) chi 0 0
         parityOriginalHistoricalActualB633FullFourierCofactor434
          L rho xi1 xi2 xi3 U Z k N alpha F.residual
          (2*(8*k).natAbs) chi F.lo F.hi signed
          parityOriginalHistoricalDyadicSmoothPsi434 ζ))
  let ball (Q : I → Prop) : ℂ :=
    ∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434 (s.filter Q) Wproj t f ζ
  have hPos : ∀i∈s,0 < i.1 := by
    intro i hi
    have hPair := parity_original_historical_actual_positive_sigma_is_legal_cofactor434
      L k N hN i hi
    exact hPair.2.2.1
  have hPhys := hPhysicalL.2 hLw prime l u hl hlow K k hk hkBound
    d hOddC band slot δ ξ rho xi1 xi2 xi3 U E V Z signed hU hE hV hZ hDyad
    N hN hkZ buf a b hSmooth hBufSupport H T hT
  change ‖ball physical‖ ≤ ‖G‖ + M*B at hPhys
  have hImage := parity_original_actual_full_odd_source_image_ball_le_physical_plus_ghost434_four
    d L E V U Z hLw hE hV hU hZ band slot δ
    (Nat.ceil (6*U*V)) K k hk alpha s hPos A
    buf a b hSmooth hBufSupport H T hT
  change ‖ball image‖ ≤ ‖ball physical‖ +
    parityOriginal3DPhysicalFiniteCoefficientMass434
      ((s.filter physical).filter (fun i=>¬image i)) Wproj*B at hImage
  have hGhost := hGhostL.2 prime l u hl hlow K k hk hkBound
    d band slot δ ξ rho xi1 xi2 xi3 Z signed N hZ hkZ image
  have hW (i : I) : Wproj i =
      parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z)*
      (A i*alpha i.2.2*star (alpha i.2.1)*
      (if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
        then (1:ℂ) else 0)) := by
    dsimp [Wproj]
    ring
  have hMass : parityOriginal3DPhysicalFiniteCoefficientMass434
      ((s.filter physical).filter (fun i=>¬image i)) Wproj ≤ M := by
    have hSub : (s.filter physical).filter (fun i=>¬image i) ⊆
        s.filter (fun i=>¬image i) := by
      intro i hi
      obtain ⟨hp,hnot⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,hnot⟩
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hSub
      (fun i hi hnot => norm_nonneg (Wproj i))
    have hGhost' : (∑i∈s.filter (fun i=>¬image i), ‖Wproj i‖) ≤ M := by
      have hEqual : (∑i∈s.filter (fun i=>¬image i), ‖Wproj i‖) =
          ∑i∈s.filter (fun i=>¬image i),
          ‖parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z)*
          (A i*alpha i.2.2*star (alpha i.2.1)*
          (if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
            then (1:ℂ) else 0))‖ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hW i]
      change (∑i∈s.filter (fun i=>¬image i),
          ‖parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z)*
            (A i*alpha i.2.2*star (alpha i.2.1)*
            (if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
              then (1:ℂ) else 0))‖) ≤ M at hGhost
      exact hEqual.trans_le hGhost
    exact hs.trans hGhost'
  have hB : 0≤B := by
    unfold B parityOriginal3DSourceMomentFiniteBudget434
      parityOriginal3DSourceFiniteSeminormBudget434
    have hC := parity_original_3d_source_geometric_constant_nonneg434
    positivity
  change ‖ball image‖ ≤ ‖G‖+2*(M*B)
  calc
    _ ≤ ‖ball physical‖ +
      parityOriginal3DPhysicalFiniteCoefficientMass434
        ((s.filter physical).filter (fun i=>¬image i)) Wproj*B := hImage
    _ ≤ ‖ball physical‖ + M*B := by
      simpa only [add_comm] using
        (add_le_add_left (mul_le_mul_of_nonneg_right hMass hB) (‖ball physical‖))
    _ ≤ (‖G‖+M*B)+M*B := by
      simpa only [add_comm] using (add_le_add_right hPhys (M*B))
    _ = _ := by ring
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
set_option maxHeartbeats 2600000
/-- Literal corrected h=-2 original Cauchy physical pair with odd
source e and its ACTUAL canonical signed off-diagonal shift k:
Parity(2.6)'s WHOLE-CHARACTER odd-integral e detector is exactly 1.
No oddness/congruence premise is artificially imposed on unrestricted
B633 pairs. This is only asserted for genuine physical B509 e,m,m',n. -/
theorem parity_original_ungated_actual_source_odd_shift_mask_one434_four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) (k : ℤ) (he : Odd e)
    (hNe : m≠mp)
    (hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n)
    (hK : parityOriginalHistoricalOffdiagK434Four e m mp=k) :
    (if (8*k)∣(mp:ℤ)-(m:ℤ) ∧ Odd (((mp:ℤ)-(m:ℤ))/(8*k))
      then (1:ℂ) else 0) = 1 := by
  have hDet := parity_original_historical_ungated_physical_k_exact_cofactor_shift434_four
    d L band slot δ Y e m mp n he hNe hValid
  rw [hK] at hDet
  have hk : k≠0 := by
    intro hzero
    rw [hzero,mul_zero,mul_zero] at hDet
    have hh : mp=m := by exact_mod_cast (sub_eq_zero.mp hDet)
    exact hNe hh.symm
  have hdiv : (8*k)∣(mp:ℤ)-(m:ℤ) := ⟨(e:ℤ),by rw [hDet];ring⟩
  have hquot : ((mp:ℤ)-(m:ℤ))/(8*k) = (e:ℤ) := by
    rw [hDet]
    rw [mul_comm (e:ℤ) (8*k)]
    exact Int.mul_ediv_cancel_left (e:ℤ) (mul_ne_zero (by norm_num) hk)
  have hodd : Odd (((mp:ℤ)-(m:ℤ))/(8*k)) := by
    rw [hquot]
    exact_mod_cast he
  exact if_pos ⟨hdiv,hodd⟩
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
set_option maxHeartbeats 2600000
/-- A genuine Sigma point in the fixed-m original full-odd source
image remembers its external Cauchy cofactor m exactly. In particular,
there is no additional multiplicity when summing the fixed-m signed
reindex over all original fine-cofactor m. -/
theorem parity_original_ungated_sigma_source_image_remembers_m434_four
    (d : ℕ) (L E V Z : ℝ)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y m : ℕ) (K : Finset ℕ) (k : ℤ) (alpha : ℕ → ℂ)
    (i : Σ z : ℕ, Σ mp : ℕ, ℕ)
    (hi : i ∈ (parityOriginalHistoricalUngatedActualPsiNonzeroSigmaSource434Four
      d L E V Z band slot δ Y m K k alpha).image
        (parityOriginalHistoricalUngatedSourceToSigma434Four m)) :
    i.2.2 = m := by
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hi
  rfl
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
set_option maxHeartbeats 2600000
/-- The exact outer sum over ALL original cofactor m has no extra
copy-count: the FULL-ODD original post-Cauchy (e,n,m,m',z) signed
coefficient equals the full Parity Sigma source-image signed coefficient.
The arbitrary W permits the literal H0, W1, epsilon, source Schwartz
Fourier phase and full-character-projected mask; no Pfree-e gate,
subsum-norm monotonicity, or quotient by a putative multiplicity is used.
Only roughness of the actual alpha when nonzero is needed. -/
theorem parity_original_ungated_full_odd_Bprime_all_m_to_true_sigma434_four
    (d : ℕ) (L E V Z : ℝ) (hL : 1≤L) (hZ : 0<Z)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (k : ℤ) (hk : k≠0)
    (alpha : ℕ → ℂ)
    (hRough : ∀t,alpha t≠0 →
      sourceD20Rough (Real.exp (Real.sqrt L)) t)
    (W : (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ) :
    let B := parityOriginalHistoricalActualB633PositiveSigma434 L k
      (Finset.Icc 1 ⌊64*Z⌋₊)
    let S := fun m => parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot δ Y m K k
    let f := parityOriginalHistoricalUngatedSourceToSigma434Four
    (∑ m∈K, ∑q∈S m,
       parityOriginalHistoricalDyadicSmoothPsi434
         ((parityOriginalHistoricalCanonicalZ434Four q.1 m q.2.1 q.2.2:ℝ)/Z) *
         alpha m * star (alpha q.2.1) * W (f m q)) =
    ∑i∈B.filter (fun i => i.2.2∈K ∧
       parityOriginalHistoricalFullOddPsiImageAtSigma434Four
         d L E V Z band slot δ Y K k alpha i),
       parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
         alpha i.2.2 * star (alpha i.2.1) * W i := by
  classical
  dsimp only
  let B := parityOriginalHistoricalActualB633PositiveSigma434 L k
    (Finset.Icc 1 ⌊64*Z⌋₊)
  let S := fun m => parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
    d L E V band slot δ Y m K k
  let f := parityOriginalHistoricalUngatedSourceToSigma434Four
  let img := fun m => (parityOriginalHistoricalUngatedActualPsiNonzeroSigmaSource434Four
    d L E V Z band slot δ Y m K k alpha).image (f m)
  let g : (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ := fun i =>
    parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
      alpha i.2.2 * star (alpha i.2.1) * W i
  have hRemember (i : Σ z : ℕ, Σ mp : ℕ, ℕ) (m : ℕ)
      (hi : i∈img m) : i.2.2 = m :=
    parity_original_ungated_sigma_source_image_remembers_m434_four
      d L E V Z band slot δ Y m K k alpha i hi
  have hFixed (m : ℕ) :
    (∑q∈S m,
       parityOriginalHistoricalDyadicSmoothPsi434
         ((parityOriginalHistoricalCanonicalZ434Four q.1 m q.2.1 q.2.2:ℝ)/Z) *
         alpha m * star (alpha q.2.1) * W (f m q)) =
    ∑i∈B.filter (fun i => i∈img m),g i := by
    have hBase := parity_original_ungated_actual_full_odd_psi_source_eq_real_417_sigma_image434_four
      d L E V Z hL hZ band slot δ Y m K k hk alpha hRough W
    change (∑q∈S m,
      parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four q.1 m q.2.1 q.2.2:ℝ)/Z) *
        alpha m * star (alpha q.2.1) * W (f m q)) =
      ∑i∈B.filter (fun i => i∈img m),
        parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
        alpha m * star (alpha i.2.1) * W i at hBase
    rw [hBase]
    apply Finset.sum_congr rfl
    intro i hi
    have hh := hRemember i m (Finset.mem_filter.mp hi).2
    simp only [g,hh]
  have hIndex (i : Σ z : ℕ, Σ mp : ℕ, ℕ) (m : ℕ) :
      i∈img m ↔ m=i.2.2 ∧
        parityOriginalHistoricalFullOddPsiImageAtSigma434Four
          d L E V Z band slot δ Y K k alpha i := by
    constructor
    · intro hi
      have hh := hRemember i m hi
      constructor
      · exact hh.symm
      · simpa [parityOriginalHistoricalFullOddPsiImageAtSigma434Four, img, hh] using hi
    · rintro ⟨rfl,hi⟩
      exact hi
  calc
    (∑m∈K, ∑q∈S m,
      parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four q.1 m q.2.1 q.2.2:ℝ)/Z) *
        alpha m * star (alpha q.2.1) * W (f m q)) =
      ∑m∈K, ∑i∈B.filter (fun i => i∈img m), g i := by
        apply Finset.sum_congr rfl
        intro m _
        exact hFixed m
    _ = ∑i∈B, ∑m∈K,
        if i∈img m then g i else 0 := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
    _ = ∑i∈B,
        if i.2.2∈K ∧ parityOriginalHistoricalFullOddPsiImageAtSigma434Four
            d L E V Z band slot δ Y K k alpha i then g i else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [hIndex]
          by_cases him : parityOriginalHistoricalFullOddPsiImageAtSigma434Four
            d L E V Z band slot δ Y K k alpha i
          · simp [him]
          · simp [him]
    _ = ∑i∈B.filter (fun i => i.2.2∈K ∧
          parityOriginalHistoricalFullOddPsiImageAtSigma434Four
            d L E V Z band slot δ Y K k alpha i), g i := by
          simp only [Finset.sum_filter]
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
set_option maxHeartbeats 3000000
/-- Exact ORIGINAL whole-m source-image Fourier BALL equality at fixed
signed k,Z. Its LHS enumerates physical odd e, m, m' and n exactly
once; its RHS enumerates the literal positive B633 Sigma image. The
same real nonlinear Parity(4.14) Schwartz kernel and true log triples
are present on both sides. Any W can be the exact original H0/W1,
signed epsilon, prime-rest and fully projected character coefficient;
this is an equality, not a false inequality between complex subsums. -/
theorem parity_original_full_odd_Bprime_all_m_source_fourier_ball_eq_sigma434_four
    (d : ℕ) (L E V U Z : ℝ) (hLw : 8≤L)
    (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (k : ℤ) (hk : k≠0)
    (alpha : ℕ → ℂ)
    (hRough : ∀t,alpha t≠0 →
      sourceD20Rough (Real.exp (Real.sqrt L)) t)
    (W : (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀x:ℝ, buf x≠0 → a≤x ∧ x≤b)
    (T : ℝ) :
    let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
    let B := parityOriginalHistoricalActualB633PositiveSigma434 L k
      (Finset.Icc 1 ⌊64*Z⌋₊)
    let S := fun m => parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot δ Y m K k
    let phi := parityOriginalHistoricalUngatedSourceToSigma434Four
    let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
      parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1
    let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
    let Wproj : I → ℂ := fun i =>
      parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
        alpha i.2.2 * star (alpha i.2.1) * W i
    (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
        (∑m∈K, ∑q∈S m,
          parityOriginalHistoricalDyadicSmoothPsi434
            ((parityOriginalHistoricalCanonicalZ434Four q.1 m q.2.1 q.2.2:ℝ)/Z) *
              alpha m * star (alpha q.2.1) * W (phi m q) *
              parityOriginal3DPhysicalLogFourierPhase434 ζ (t (phi m q)))) =
    ∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434
        (B.filter (fun i => i.2.2∈K ∧
          parityOriginalHistoricalFullOddPsiImageAtSigma434Four
            d L E V Z band slot δ Y K k alpha i)) Wproj t f ζ := by
  classical
  dsimp only
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let B := parityOriginalHistoricalActualB633PositiveSigma434 L k
    (Finset.Icc 1 ⌊64*Z⌋₊)
  let S := fun m => parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
    d L E V band slot δ Y m K k
  let phi := parityOriginalHistoricalUngatedSourceToSigma434Four
  let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
    parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
  let Wproj : I → ℂ := fun i =>
    parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
      alpha i.2.2 * star (alpha i.2.1) * W i
  apply integral_congr_ae
  filter_upwards [] with ζ
  have hR := parity_original_ungated_full_odd_Bprime_all_m_to_true_sigma434_four
    d L E V Z (by linarith : 1≤L) hZ band slot δ Y K k hk alpha hRough
    (fun i => W i * parityOriginal3DPhysicalLogFourierPhase434 ζ (t i))
  change
    (∑m∈K, ∑q∈S m,
      parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four q.1 m q.2.1 q.2.2:ℝ)/Z) *
        alpha m * star (alpha q.2.1) *
        (W (phi m q) * parityOriginal3DPhysicalLogFourierPhase434 ζ (t (phi m q)))) =
    ∑i∈B.filter (fun i => i.2.2∈K ∧
      parityOriginalHistoricalFullOddPsiImageAtSigma434Four
        d L E V Z band slot δ Y K k alpha i),
        parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
        alpha i.2.2 * star (alpha i.2.1) *
        (W i * parityOriginal3DPhysicalLogFourierPhase434 ζ (t i)) at hR
  dsimp only [parityOriginal3DPhysicalFiniteTwistedSource434]
  congr 1
  calc
    (∑m∈K, ∑q∈S m,
      parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four q.1 m q.2.1 q.2.2:ℝ)/Z) *
        alpha m * star (alpha q.2.1) * W (phi m q) *
        parityOriginal3DPhysicalLogFourierPhase434 ζ (t (phi m q))) =
      ∑m∈K, ∑q∈S m,
        parityOriginalHistoricalDyadicSmoothPsi434
          ((parityOriginalHistoricalCanonicalZ434Four q.1 m q.2.1 q.2.2:ℝ)/Z) *
          alpha m * star (alpha q.2.1) *
          (W (phi m q) * parityOriginal3DPhysicalLogFourierPhase434 ζ (t (phi m q))) := by
            apply Finset.sum_congr rfl
            intro m _
            apply Finset.sum_congr rfl
            intro q _
            ring
    _ = ∑i∈B.filter (fun i => i.2.2∈K ∧
        parityOriginalHistoricalFullOddPsiImageAtSigma434Four
          d L E V Z band slot δ Y K k alpha i),
        parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
        alpha i.2.2 * star (alpha i.2.1) *
        (W i * parityOriginal3DPhysicalLogFourierPhase434 ζ (t i)) := hR
    _ = ∑i∈B.filter (fun i => i.2.2∈K ∧
        parityOriginalHistoricalFullOddPsiImageAtSigma434Four
          d L E V Z band slot δ Y K k alpha i),
        Wproj i * parityOriginal3DPhysicalLogFourierPhase434 ζ (t i) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [Wproj]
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
set_option maxHeartbeats 2600000
/-- The true source Sigma-image forces its retained fine m coefficient
nonzero; since the original fine alpha is supported on K, the all-m
image cannot contain a spurious external m outside K. -/
theorem parity_original_full_odd_psi_sigma_image_m_in_fine_support434_four
    (d : ℕ) (L E V Z : ℝ)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (k : ℤ) (alpha : ℕ → ℂ)
    (hAlpha : ∀n,alpha n≠0 → n∈K)
    (i : Σ z : ℕ, Σ mp : ℕ, ℕ)
    (hi : parityOriginalHistoricalFullOddPsiImageAtSigma434Four
      d L E V Z band slot δ Y K k alpha i) : i.2.2∈K := by
  change i∈(parityOriginalHistoricalUngatedActualPsiNonzeroSigmaSource434Four
    d L E V Z band slot δ Y i.2.2 K k alpha).image
    (parityOriginalHistoricalUngatedSourceToSigma434Four i.2.2) at hi
  obtain ⟨q,hq,_⟩ := Finset.mem_image.mp hi
  exact hAlpha i.2.2 (Finset.mem_filter.mp hq).2.1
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
set_option maxHeartbeats 2600000
/-- Exact genuine source B' to full source-image B633 Fourier ball,
with the WHOLE odd-integral Parity (2.6) projector factor in the source
summand BEFORE restricting Sigma or taking norms. Every original
post-Cauchy physical (e,n,m,m',z) term is counted once. This theorem
retains the genuine Parity(4.14) Schwartz f, both alpha coefficients,
original dyadic psi, signed k and 2|k|-character modulus encoded
in the full projector. No individual-character cancellation or false
complex-subsum inequality is used. -/
theorem parity_original_full_odd_Bprime_all_m_projected_fourier_ball_eq_source_image434_four
    (d : ℕ) (L E V U Z : ℝ) (hLw : 8≤L)
    (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (k : ℤ) (hk : k≠0)
    (alpha : ℕ → ℂ)
    (hRough : ∀t,alpha t≠0 →
      sourceD20Rough (Real.exp (Real.sqrt L)) t)
    (hAlpha : ∀n,alpha n≠0 → n∈K)
    (A : (Σ z : ℕ, Σ mp : ℕ, ℕ) → ℂ)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
    (T : ℝ) :
    let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
    let B := parityOriginalHistoricalActualB633PositiveSigma434 L k
      (Finset.Icc 1 ⌊64*Z⌋₊)
    let S := fun m => parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot δ Y m K k
    let phi := parityOriginalHistoricalUngatedSourceToSigma434Four
    let t : I → EuclideanSpace ℝ (Fin 3) := fun i =>
      parityOriginalHistoricalRealLogTriple434 U Z i.2.2 i.2.1 i.1
    let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hLw U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
    let mask : I → ℂ := fun i =>
      if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
      then 1 else 0
    let Wproj : I → ℂ := fun i =>
      parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
        A i * alpha i.2.2 * star (alpha i.2.1) * mask i
    (∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ *
        (∑m∈K, ∑q∈S m,
          parityOriginalHistoricalDyadicSmoothPsi434
            ((parityOriginalHistoricalCanonicalZ434Four q.1 m q.2.1 q.2.2:ℝ)/Z) *
              alpha m * star (alpha q.2.1) *
              (A (phi m q) * mask (phi m q)) *
              parityOriginal3DPhysicalLogFourierPhase434 ζ (t (phi m q)))) =
    ∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
      parityOriginal3DPhysicalFiniteTwistedSource434
        (B.filter (fun i => parityOriginalHistoricalFullOddPsiImageAtSigma434Four
          d L E V Z band slot δ Y K k alpha i)) Wproj t f ζ := by
  classical
  dsimp only
  let I : Type := Σ z : ℕ, Σ mp : ℕ, ℕ
  let B := parityOriginalHistoricalActualB633PositiveSigma434 L k
    (Finset.Icc 1 ⌊64*Z⌋₊)
  let mask : I → ℂ := fun i =>
    if (8*k)∣(i.2.1:ℤ)-(i.2.2:ℤ) ∧ Odd (((i.2.1:ℤ)-(i.2.2:ℤ))/(8*k))
    then 1 else 0
  let Wproj : I → ℂ := fun i =>
    parityOriginalHistoricalDyadicSmoothPsi434 ((i.1:ℝ)/Z) *
      A i * alpha i.2.2 * star (alpha i.2.1) * mask i
  have hFilt : B.filter (fun i => i.2.2∈K ∧
      parityOriginalHistoricalFullOddPsiImageAtSigma434Four
        d L E V Z band slot δ Y K k alpha i) =
    B.filter (fun i => parityOriginalHistoricalFullOddPsiImageAtSigma434Four
      d L E V Z band slot δ Y K k alpha i) := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.2⟩
    · intro hi
      obtain ⟨hbi,him⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr
        ⟨hbi,parity_original_full_odd_psi_sigma_image_m_in_fine_support434_four
          d L E V Z band slot δ Y K k alpha hAlpha i him,him⟩
  have hFourier := parity_original_full_odd_Bprime_all_m_source_fourier_ball_eq_sigma434_four
    d L E V U Z hLw hU hE hV hZ band slot δ Y K k hk
    alpha hRough (fun i => A i * mask i) buf a b hSmooth hSupport T
  dsimp only at hFourier
  rw [hFilt] at hFourier
  convert hFourier using 1
  apply integral_congr_ae
  filter_upwards [] with ζ
  dsimp only [parityOriginal3DPhysicalFiniteTwistedSource434]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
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
set_option maxHeartbeats 2500000
/-- At every TRUE original all-odd post-Cauchy e,m,m',n atom,
without a Pfree-e gate, the WHOLE Parity (2.6) character projector
with modulus 2|k| is exactly 1. The oddness is proved from the
source FULL-odd e support and correct determinant m'-m=e*k;
it is not claimed for each individual Dirichlet character. -/
theorem parity_original_all_m_full_odd_Bprime_source_character_mask_one434_four
    (d : ℕ) (L E V : ℝ)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y m : ℕ) (K : Finset ℕ) (k : ℤ)
    (q : ℕ × (ℕ × ℕ))
    (hq : q∈parityOriginalHistoricalUngatedActualFixedMKSigmaSource434Four
      d L E V band slot δ Y m K k) :
    (if (8*k)∣((parityOriginalHistoricalUngatedSourceToSigma434Four m q).2.1:ℤ)-
        ((parityOriginalHistoricalUngatedSourceToSigma434Four m q).2.2:ℤ) ∧
      Odd (((((parityOriginalHistoricalUngatedSourceToSigma434Four m q).2.1:ℤ)-
        ((parityOriginalHistoricalUngatedSourceToSigma434Four m q).2.2:ℤ))/(8*k)))
    then (1:ℂ) else 0)=1 := by
  obtain ⟨_,_,_,he,hNe,hValid,hK⟩ :=
    parity_original_ungated_actual_fixed_m_k_source_legal434_four
      d L E V band slot δ Y m K k q hq
  dsimp only [parityOriginalHistoricalUngatedSourceToSigma434Four]
  exact parity_original_ungated_actual_source_odd_shift_mask_one434_four
    d L band slot δ Y q.1 m q.2.1 q.2.2 k he hNe hValid hK
end Green64Analytic.Parity
end
end
