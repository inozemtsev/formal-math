module

public import Green64.Library.Sieve.Foundations.Part033
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part032

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part033` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 1900000
/-- Corrected ORIGINAL Parity(2.5)--(2.6) COMPLETE physical
cofactor χ PROJECTOR over ANY unrestricted finite (m,m',z)
index set, retaining the literal actual b629 fine α_m and
conjugate α_m' pair factors even where one or BOTH vanish:

 Σ_i A_i α_m star(α_m') 1_{k|(m'-m), odd((m'-m)/k)}
   = Σχ cχ Σ_i A_i α_m star(α_m') χ(m') starχ(m).

Unlike the earlier native projector theorem, the full unrestricted
index set requires NO hypothesis of nonzero fine α at each i.
The proof first removes the zero-alpha terms EXACTLY, applies
the proven original odd+unit cofactor arithmetic, then restores
all zero terms; no additional prime-free-e source restriction,
no invented character bound, and no complex signed-subset
inequality. In particular fractional-even/nonintegral e ghosts
are killed by Fourier orthogonality AFTER the χ sum, not by the
per-character SOURCE eta_e smooth factor alone.
The remaining bridge to Parity(4.17) is still the physical source
n-integrality and n/u smoothing, which are different conditions. -/
theorem parity_eventually_original_full_unrestricted_actual_alpha_odd_e_projector434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ {I : Type} [DecidableEq I] (T : Finset I)
        (m mp : I → ℕ) (A : I → ℂ),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      (∑i∈T, (A i*alpha (m i)*star (alpha (mp i))) *
        (if k∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/k)
         then (1:ℂ) else 0)) =
      ∑χ : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs χ *
        (∑i∈T, (A i*alpha (m i)*star (alpha (mp i))) *
          χ (mp i:ZMod (2*k.natAbs)) *
          star (χ (m i:ZMod (2*k.natAbs)))) := by
  filter_upwards [parity_eventually_actual_fine_integer_pair_mask_fourier434_four
    S beta gamma Ck hS hbeta hgamma] with L hMask
  refine ⟨hMask.1,?_⟩
  intro prime l u hl hlow K k hk hkBound I decI T m mp A
  dsimp only
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let P : I → Prop := fun i => alpha (m i)≠0 ∧ alpha (mp i)≠0
  let TG := T.filter P
  let W : I → ℂ := fun i => A i*alpha (m i)*star (alpha (mp i))
  have hZero (i : I) (hi : ¬P i) : W i=0 := by
    by_cases hmi : alpha (m i)=0
    · simp [W,hmi]
    · have hmpi : alpha (mp i)=0 := by
        by_contra hh
        exact hi ⟨hmi,hh⟩
      simp [W,hmpi]
  have hFilter (F : I → ℂ)
      (hF : ∀i, ¬P i → F i=0) :
      (∑i∈T,F i)=(∑i∈TG,F i) := by
    change (∑i∈T,F i)=(∑i∈T.filter P,F i)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs with hh
    · rfl
    · exact hF i hh
  have hLhs :
      (∑i∈T, W i*(if k∣(mp i:ℤ)-(m i:ℤ) ∧
        Odd (((mp i:ℤ)-(m i:ℤ))/k) then (1:ℂ) else 0)) =
      (∑i∈TG,W i*(if k∣(mp i:ℤ)-(m i:ℤ) ∧
        Odd (((mp i:ℤ)-(m i:ℤ))/k) then (1:ℂ) else 0)) := by
    apply hFilter
    intro i hi
    rw [hZero i hi,zero_mul]
  have hRhs (χ : DirichletCharacter ℂ (2*k.natAbs)) :
      (∑i∈T,W i*χ (mp i:ZMod (2*k.natAbs))*
        star (χ (m i:ZMod (2*k.natAbs)))) =
      (∑i∈TG,W i*χ (mp i:ZMod (2*k.natAbs))*
        star (χ (m i:ZMod (2*k.natAbs)))) := by
    apply hFilter
    intro i hi
    rw [hZero i hi,zero_mul,zero_mul]
  have hNonzero (i : I) (hi : i∈TG) :
      alpha (m i)≠0 ∧ alpha (mp i)≠0 := (Finset.mem_filter.mp hi).2
  have hOld := hMask.2 prime l u hl hlow K k hk hkBound
    TG m mp hNonzero W
  change (∑i∈TG,W i*(if k∣(mp i:ℤ)-(m i:ℤ) ∧
    Odd (((mp i:ℤ)-(m i:ℤ))/k) then (1:ℂ) else 0)) =
    ∑χ : DirichletCharacter ℂ (2*k.natAbs),
      parityShiftTwoMaskCoefficient434 k.natAbs χ *
      (∑i∈TG,W i*χ (mp i:ZMod (2*k.natAbs))*
        star (χ (m i:ZMod (2*k.natAbs)))) at hOld
  calc
    _ = ∑i∈TG,W i*(if k∣(mp i:ℤ)-(m i:ℤ) ∧
        Odd (((mp i:ℤ)-(m i:ℤ))/k) then (1:ℂ) else 0) := hLhs
    _ = ∑χ : DirichletCharacter ℂ (2*k.natAbs),
      parityShiftTwoMaskCoefficient434 k.natAbs χ *
      (∑i∈TG,W i*χ (mp i:ZMod (2*k.natAbs))*
        star (χ (m i:ZMod (2*k.natAbs)))) := hOld
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [hRhs χ]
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
set_option maxHeartbeats 1400000
/-- ACTUAL ORIGINAL Parity(2.5)--(2.6) complete integer+ODD-e
cofactor projection COMMUTES with the GENUINE finite Euclidean
3D low-frequency Fourier BALL, including all zero original b629
fine-alpha coefficients. Original unitary complex norm and 2pi
Fourier phases are literal:

 integral_B Fhat * Σ_i A_i α_m conjα_mp [k|mp-m, e odd] phase_i
   = Σ_χ cχ integral_B Fhat *
       Σ_i A_i α_m conjα_mp χ(mp) conjχ(m) phase_i.

The character projector is NOT applied termwise to each χ;
fractional/incorrect-parity e ghost terms cancel only in the
COMPLETE χ sum before truncation. This is an EXACT equality of
actual integrals, not an assumed Parity4.17 saving, and it remains
valid for ANY Schwartz f, including the original cap-free B509
eta_eeta_n nonlinear source Schwartz. No source n-integrality or
unrestricted physical z support identification is claimed. -/
theorem parity_eventually_original_actual_alpha_odd_e_projected_fourier_ball434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ {I : Type} [DecidableEq I] (T : Finset I)
        (m mp : I → ℕ) (A : I → ℂ)
        (t : I → EuclideanSpace ℝ (Fin 3))
        (f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) (R : ℝ),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let W : I → ℂ := fun i => A i*alpha (m i)*star (alpha (mp i))
      let Wodd : I → ℂ := fun i => W i *
        (if k∣(mp i:ℤ)-(m i:ℤ) ∧
          Odd (((mp i:ℤ)-(m i:ℤ))/k) then (1:ℂ) else 0)
      let Wchi : DirichletCharacter ℂ (2*k.natAbs) → I → ℂ :=
        fun χ i => W i*χ (mp i:ZMod (2*k.natAbs))*
          star (χ (m i:ZMod (2*k.natAbs)))
      (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤R}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434 T Wodd t f ζ) =
      ∑χ : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs χ *
        (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤R}:Set _),
          parityOriginal3DPhysicalFiniteTwistedSource434 T (Wchi χ) t f ζ) := by
  filter_upwards [parity_eventually_original_full_unrestricted_actual_alpha_odd_e_projector434_four
    S beta gamma Ck hS hbeta hgamma] with L hProj
  refine ⟨hProj.1,?_⟩
  intro prime l u hl hlow K k hk hkBound I instI T m mp A t f R
  dsimp only
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let W : I → ℂ := fun i => A i*alpha (m i)*star (alpha (mp i))
  let Wodd : I → ℂ := fun i => W i *
    (if k∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/k)
      then (1:ℂ) else 0)
  let Wchi : DirichletCharacter ℂ (2*k.natAbs) → I → ℂ :=
    fun χ i => W i*χ (mp i:ZMod (2*k.natAbs))*
      star (χ (m i:ZMod (2*k.natAbs)))
  let B : I → ℂ := fun i =>
    ∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤R}:Set _),
      parityOriginal3DPhysicalLogFourierPhase434 ζ (t i)*
        (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3),ℂ)) ζ
  have hMask := hProj.2 prime l u hl hlow K k hk hkBound
    T m mp (fun i => A i*B i)
  dsimp only at hMask
  have hLhs : (∑i∈T,Wodd i*B i) =
      ∑i∈T,((A i*B i)*alpha (m i)*star (alpha (mp i)))*
        (if k∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/k)
          then (1:ℂ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [Wodd,W]
    ring
  have hRhs (χ : DirichletCharacter ℂ (2*k.natAbs)) :
      (∑i∈T,((A i*B i)*alpha (m i)*star (alpha (mp i)))*
        χ (mp i:ZMod (2*k.natAbs))*star (χ (m i:ZMod (2*k.natAbs)))) =
      ∑i∈T,Wchi χ i*B i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [Wchi,W]
    ring
  have hIntOdd := parity_original_historical_finite_fourier_ball_phase_coefficients434
    T Wodd t f R
  have hIntChi (χ : DirichletCharacter ℂ (2*k.natAbs)) :=
    parity_original_historical_finite_fourier_ball_phase_coefficients434
      T (Wchi χ) t f R
  change (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤R}:Set _),
    parityOriginal3DPhysicalFiniteTwistedSource434 T Wodd t f ζ) =
    ∑χ : DirichletCharacter ℂ (2*k.natAbs),
      parityShiftTwoMaskCoefficient434 k.natAbs χ *
        (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤R}:Set _),
          parityOriginal3DPhysicalFiniteTwistedSource434 T (Wchi χ) t f ζ)
  calc
    _ = ∑i∈T,Wodd i*B i := hIntOdd
    _ = ∑i∈T,((A i*B i)*alpha (m i)*star (alpha (mp i)))*
        (if k∣(mp i:ℤ)-(m i:ℤ) ∧ Odd (((mp i:ℤ)-(m i:ℤ))/k)
          then (1:ℂ) else 0) := hLhs
    _ = ∑χ : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs χ *
        (∑i∈T,((A i*B i)*alpha (m i)*star (alpha (mp i)))*
          χ (mp i:ZMod (2*k.natAbs))*
          star (χ (m i:ZMod (2*k.natAbs)))) := hMask
    _ = ∑χ : DirichletCharacter ℂ (2*k.natAbs),
        parityShiftTwoMaskCoefficient434 k.natAbs χ *
        (∑i∈T,Wchi χ i*B i) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          rw [hRhs χ]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [hIntChi χ]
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
set_option maxHeartbeats 1300000
/-- ORIGINAL Parity(4.14), RAW reverse arithmetic with NO historical
source finite u/Y or n/J mask. If positive cofactor endpoints
satisfy m*n=e*v+2 and z=m'*v with signed k given by
m'-m=e*k, BOTH genuine nonlinear logarithmic η_e and η_n
arguments at (log m/U, log m'/U, log z/Z) are literally e/E
and n/V, including the original h=-2 correction +2/(UV).
The reconstructed e,n are NATURAL and no extra prime-free-e gate
or invented numerical cutoffs enter. This is the exact bridge
needed before testing the SOURCE Schwartz kernel on B633 pairs. -/
theorem parity_original_historical_raw_reverse_log_cutoffs434_four
    (U E V Z : ℝ) (e m mp n v z : ℕ) (k : ℤ)
    (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
    (hm : 0 < m) (hmp : 0 < mp) (hz : 0 < z)
    (hk : k≠0)
    (hDet : (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k))
    (hMN : m*n=4*(e*v)+1) (hZprod : z=mp*v) :
    let t := parityOriginalHistoricalRealLogTriple434 U Z m mp z
    parityOriginalHistoricalEtaELogArg434 U E (8*k)
      (EuclideanSpace.equiv (Fin 3) ℝ t)=(e:ℝ)/E ∧
    parityOriginalHistoricalEtaNLogArg434 U (2*V) (8*Z) (8*k)
      (EuclideanSpace.equiv (Fin 3) ℝ t)=(n:ℝ)/V := by
  dsimp only
  have hCoords : (EuclideanSpace.equiv (Fin 3) ℝ)
      (parityOriginalHistoricalRealLogTriple434 U Z m mp z)=
      ![Real.log ((m:ℝ)/U),Real.log ((mp:ℝ)/U),Real.log ((z:ℝ)/Z)] := by
    unfold parityOriginalHistoricalRealLogTriple434
    exact (EuclideanSpace.equiv (Fin 3) ℝ).apply_symm_apply _
  have hEratio := parity_original_historical_log_dyadic_e_pullback434_four
    U E e m mp (8*k) hU hE hm hmp (mul_ne_zero (by norm_num) hk) hDet
  dsimp only at hEratio
  have hMN0 : m*n=4*(e*v)+1 := hMN
  have hEz : e*z=mp*(e*v) := by
    rw [hZprod]
    ring
  have hNratio := parity_original_historical_log_dyadic_n_pullback434_four
    U V Z e m mp n (e*v) z k hU hV hZ hm hmp hz hk
    hMN0 hDet hEz
  dsimp only at hNratio
  constructor
  · rw [hCoords]
    simpa [parityOriginalHistoricalEtaELogArg434] using hEratio.symm
  · rw [hCoords]
    simpa [parityOriginalHistoricalEtaNLogArg434] using hNratio.symm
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
set_option maxHeartbeats 1200000
/-- On a RAW recovered h=-2 original Parity(4.17) integer pair,
nonvanishing of the genuine smooth 3D Fourier source at the true
positive logarithmic triple IMPLIES that the ACTUAL original
Parity(4.10) source weight η_e(e/E)η_n(n/V) is nonzero. This does
not require finite SOURCE Y/J membership or selected Q/P e gate;
it follows from exact reconstructed source e,n log ratios and
literal matching of real/complex source η_eη_n definitions.
Crucially no claim is made for fractional or non-odd e: those
are handled by the complete Parity(2.6) χ projector, not by an
invalid termwise χ ghost support argument. -/
theorem parity_original_historical_reverse_real_log_nonzero_implies_actual_eta434_four
    (L : ℝ) (hL : 8≤L) (U E V Z : ℝ)
    (e m mp n v z : ℕ) (k : ℤ)
    (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
    (hm : 0 < m) (hmp : 0 < mp) (hz : 0 < z)
    (hk : k≠0)
    (hDet : (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k))
    (hMN : m*n=4*(e*v)+1) (hZprod : z=mp*v)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
    (hNZ : parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
      (parityOriginalHistoricalRealLogTriple434 U Z m mp z) ≠ 0) :
    parityOriginalHistoricalDyadicEtaWeight434 L E V hL e n≠0 := by
  let t := parityOriginalHistoricalRealLogTriple434 U Z m mp z
  have hArgs := parity_original_historical_raw_reverse_log_cutoffs434_four
    U E V Z e m mp n v z k hU hE hV hZ hm hmp hz hk hDet hMN hZprod
  dsimp only at hArgs
  have hEtaE : parityOriginalHistoricalDyadicEtaEAtLComplex434 L hL
      ((e:ℝ)/E) ≠ 0 := by
    intro hh
    apply hNZ
    apply parity_original_historical_actual_3d_source_zero_if_eta_e_zero434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport t
    rw [hArgs.1]
    exact hh
  have hEtaN : parityOriginalHistoricalActualEtaN434 ((n:ℝ)/V) ≠ 0 := by
    intro hh
    apply hNZ
    apply parity_original_historical_actual_3d_source_zero_if_eta_n_zero434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport t
    rw [hArgs.2]
    exact hh
  have hWeight :
      ((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e n:ℝ):ℂ) =
        parityOriginalHistoricalDyadicEtaEAtLComplex434 L hL ((e:ℝ)/E) *
        parityOriginalHistoricalActualEtaN434 ((n:ℝ)/V) := by
    simp [parityOriginalHistoricalDyadicEtaWeight434,
      parityOriginalHistoricalDyadicEtaEAtLComplex434,
      parityOriginalHistoricalActualEtaN434]
  intro hZero
  have hCast : ((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e n:ℝ):ℂ)=0 := by
    rw [hZero]
    rfl
  rw [hWeight] at hCast
  exact (mul_ne_zero hEtaE hEtaN) hCast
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
set_option maxHeartbeats 1350000
/-- THE ACTUAL original Parity(4.14)--(4.17) SOURCE ghost-support
implication for an arithmetic pair AFTER the COMPLETE INTEGER/
ODD-e Parity(2.6) Dirichlet-character projector. Let the unrestricted
original signed B633 two-prime-slot term be NONZERO, with positive
shifted z,z+2k, literal odd integer e=(mp-m)/k, source-rough
cofactors m,mp and gcd(m,k)=1, and both ORIGINAL P-ordinary-part
divisor cores. Suppose also that the TRUE nonlinear 3D Schwartz
eta_eeta_n pullback is NONZERO at (log(m/U),log(mp/U),log(z/Z)).
Then reverse (4.13) arithmetic reconstructs a COMMON POSITIVE
integer n, the Schwartz nonzero forces the ACTUAL original
η_e(e/E)η_n(n/V) nonzero, both reserved B509 H0 slots come from
the original B633 coefficient, and the pair belongs to the exact
CORRECTED cap-free natural B509 physical k/Z source carrier with
Ybox=ceil(6UV), n in the true η_n full envelope.

Thus there are NO additional FULL-B633 smooth-weighted physical
pairs with integer odd e, original P-rough divisor conditions and
nonzero B633 coefficient/Schwartz weight. No Pfree-e artifact,
no false signed-subsum bound, no extra analytic Parity4.17 saving.
Fractional/incorrect parity e require the WHOLE χ projector and
cannot be treated as per-character zero Fourier ghosts. -/
theorem parity_original_historical_projected_B633_nonzero_schwartz_is_true_source434_four
    (d : ℕ) (L E U V rho xi1 xi2 xi3 Z : ℝ)
    (hL : 8≤L) (hE : 0<E) (hU : 0<U) (hV : 0<V) (hZ : 0<Z)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (K : Finset ℕ) (alpha : ℕ → ℂ)
    (k : ℤ) (chi : DirichletCharacter ℂ (2*(8*k).natAbs))
    (signed : Bool) (e m mp z zp : ℕ)
    (he : Odd e) (hk : k≠0) (hC : parityOriginalOddCarrier434Four d L)
    (hm : 0 < m) (hmp : 0 < mp) (hz : 0 < z) (hzp : 0 < zp)
    (hmDyad : (m:ℝ)≤2*U) (hmpDyad : (mp:ℝ)≤2*U)
    (hmpMem : mp∈K) (hNe : m≠mp)
    (hDet : (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k))
    (hShift : (z:ℤ)+2*k=(zp:ℤ))
    (hCop : m.Coprime (8*k).natAbs)
    (hDivMp : mp∣sourceOriginalOrdinaryPart
      (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) z)
    (hDivM : m∣sourceOriginalOrdinaryPart
      (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) zp)
    (hNonzero :
      parityOriginalHistoricalB633PhysicalPairTerm434
        L rho xi1 xi2 xi3 signed alpha
        (sourceNativePrimeCore 20 d L band slot δ ξ K alpha
          (2*(8*k).natAbs) chi 0 0).residual
        (2*(8*k).natAbs) chi
        (sourceNativePrimeCore 20 d L band slot δ ξ K alpha
          (2*(8*k).natAbs) chi 0 0).lo
        (sourceNativePrimeCore 20 d L band slot δ ξ K alpha
          (2*(8*k).natAbs) chi 0 0).hi
        m mp z zp ≠ 0)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
    (hF : parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hBufSupport
      (parityOriginalHistoricalRealLogTriple434 U Z m mp z)≠0) :
    ∃n : ℕ,
      n∈parityOriginalHistoricalFullNEnvelope434 V ∧
      (mp,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
        d L band slot δ (Nat.ceil (6*U*V)) e m K
        (parityOriginalHistoricalFullNEnvelope434 V) k
        (parityOriginalHistoricalActualZDyadicScale434 z) ∧
      parityOriginalHistoricalCanonicalZ434Four e m mp n=z := by
  let P := Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)
  obtain ⟨v,vp,n0,hv,hvp,hzEq,hzpEq,hmn,hmnp⟩ :=
    parity_original_historical_reverse_417_divisor_pair_to_source_n434_four
      P m mp e z zp k hm hmp hz hzp hDet hShift hCop hDivMp hDivM
  have hVquot : z/mp=v := by
    rw [hzEq]
    exact Nat.mul_div_cancel_left v hmp
  have hEta : ∀n : ℕ,
      m*n=4*(e*(z/mp))+1 → mp*n=4*(e*(zp/m))+1 →
      parityOriginalHistoricalDyadicEtaWeight434 L E V hL e n≠0 := by
    intro n hMN hMpN
    have hRaw : m*n=4*(e*v)+1 := by simpa [hVquot] using hMN
    exact parity_original_historical_reverse_real_log_nonzero_implies_actual_eta434_four
      L hL U E V Z e m mp n v z k hU hE hV hZ hm hmp hz hk
      hDet hRaw hzEq buf a b hSmooth hBufSupport hF
  exact parity_original_historical_lowfreq_nonzero_B633_smooth_pair_in_full_box434_four
    d L E U V rho xi1 xi2 xi3 hL hE hU hV band slot δ ξ K alpha
    k chi signed e m mp z zp he hC hm hmp hz hzp hmDyad hmpDyad
    hmpMem hNe hDet hShift hCop hDivMp hDivM hNonzero hEta
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 1300000
/-- The actual original r20 b629 finite fine alpha automatically
makes EVERY NONZERO literal full B633 two-core summand coprime to
its signed small shift k, for |k|≤L^Ck. This discharges the
only extra Euclidean gcd(m,k) hypothesis of the native reverse
(4.17) divisor-pair-to-common-integer-n theorem, with no added
source roughness assumption or hidden restriction of complex
unrestricted terms. All zero B633 summands are harmless already. -/
theorem parity_eventually_original_literal_B633_nonzero_implies_coprime_k434_four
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
        (chi : DirichletCharacter ℂ (2*(8*k).natAbs))
        (rho xi1 xi2 xi3 : ℝ) (signed : Bool)
        (m mp z zp : ℕ),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*(8*k).natAbs) chi 0 0
      parityOriginalHistoricalB633PhysicalPairTerm434
        L rho xi1 xi2 xi3 signed alpha F.residual
        (2*(8*k).natAbs) chi F.lo F.hi m mp z zp≠0 →
      m.Coprime (8*k).natAbs ∧ mp.Coprime (8*k).natAbs ∧ m∈K ∧ mp∈K := by
  filter_upwards [parity_eventually_original_full_417_actual_two_fine_alpha_coprime_k434
    S beta gamma (Ck+1) hS hbeta hgamma, eventually_ge_atTop (8:ℝ)] with L hFine hL8
  refine ⟨hFine.1,?_⟩
  intro prime l u hl hlow K k hk hkBound d band slot δ ξ chi
    rho xi1 xi2 xi3 signed m mp z zp
  dsimp only
  intro hPair
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*(8*k).natAbs) chi 0 0
  have hAlpha := parity_original_historical_literal_B633_nonzero_forces_both_alpha434
    L rho xi1 xi2 xi3 signed alpha F.residual
    (2*(8*k).natAbs) chi F.lo F.hi m mp z zp hPair
  have hCoprime := hFine.2 prime l u hl hlow K (8*k) (mul_ne_zero (by norm_num) hk)
    (parity_eight_k_bound434_four L Ck hL8 k hkBound) m mp
    hAlpha.1 hAlpha.2
  have hKm : m∈K := by
    by_contra hh
    exact hAlpha.1 (by simp [alpha,restrictSequence,hh])
  have hKmp : mp∈K := by
    by_contra hh
    exact hAlpha.2 (by simp [alpha,restrictSequence,hh])
  exact ⟨hCoprime.1,hCoprime.2,hKm,hKmp⟩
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
set_option maxHeartbeats 1700000
/-- Positivity of the projected e for the 4u+1 cutoff parameters
(U,E,2V,8Z,8k): the e-argument only reads the first two log
coordinates, so the triple keeps its own Z. -/
theorem parity_original_historical_projected_signed_e_pos_nat434_four
    (L : ℝ) (hL : 8≤L) (U E V Z : ℝ)
    (m mp z : ℕ) (k e : ℤ)
    (hU : 0<U) (hE : 0<E)
    (hm : 0 < m) (hmp : 0 < mp) (hk : k≠0)
    (hDet : (mp:ℤ)-(m:ℤ)=e*(8*k))
    (buf : ℝ → ℂ) (a b : ℝ)
    (hBufSmooth : ContDiff ℝ ∞ buf)
    (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
    (hF : parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hBufSmooth hBufSupport
      (parityOriginalHistoricalRealLogTriple434 U Z m mp z)≠0) :
    ∃en : ℕ, 0<en ∧ (mp:ℤ)-(m:ℤ)=(en:ℤ)*(8*k) := by
  have hk8 : (8*k) ≠ 0 := mul_ne_zero (by norm_num) hk
  have hArg := parity_original_historical_signed_integer_e_log_argument434
    U E Z m mp z (8*k) e hU hE hm hmp hk8 hDet
  have hSupport := parity_original_historical_actual_3d_source_nonzero_real_windows434
    L hL U E (2*V) (8*Z) (8*k) buf a b hBufSmooth hBufSupport
    (parityOriginalHistoricalRealLogTriple434 U Z m mp z) hF
  dsimp only at hSupport
  have hERatio : (0:ℝ)<(e:ℝ)/E := by
    rw [←hArg]
    exact lt_trans (by positivity : (0:ℝ)<L^(-88:ℝ)/2) hSupport.1
  have hMul : (0:ℝ)<((e:ℝ)/E)*E := mul_pos hERatio hE
  have hEq : ((e:ℝ)/E)*E=(e:ℝ) := div_mul_cancel₀ _ (ne_of_gt hE)
  have heReal : (0:ℝ)<(e:ℝ) := by rwa [hEq] at hMul
  have hePos : 0 < e := by exact_mod_cast heReal
  refine ⟨e.toNat,by omega,?_⟩
  have hh : (e.toNat:ℤ)=e := by omega
  rw [hh]
  exact hDet

/-- TRUE ORIGINAL UNRESTRICTED Parity(4.17) projected pair arithmetic
without EXTERNAL assumptions that e is natural/positive, that
m is coprime to signed small k, or that m' belongs to actual
source K: those facts follow from the COMPLETE odd-integer-e χ
projector, the SOURCE eta_e positive support, and nonzero
original b629 fine alpha inside the LITERAL B633 complex pair.

For fixed original L large, every pair with:
* k != 0 and |k| <= L^Ck;
* eInt odd and mp-m=eInt*k (after χ projection);
* positive z, zp=z+2k and the genuine ordinary-P divisor cores;
* both cofactors in original dyadic [U,2U) WHEN their fine alpha
  is nonzero;
* actual unrestricted original B633 single pair != 0;
* actual original nonlinear C∞ eta_e*eta_n 3D Schwartz source
  != 0 at the true log(m/U),log(mp/U),log(z/Z)
produces a POSITIVE NATURAL odd e and a UNIQUE actual physical
shared integer n in the corrected cap-free B509 carrier with
Ybox=ceil(6UV). No synthetic sharp gate or spectral estimate.
This is the precise per-pair arithmetic contract needed to make
all projected off-source B633 ghost contributions vanish after
coefficient/source multiplication, *before* Fourier truncation. -/
theorem parity_eventually_original_projected_actual_B633_schwartz_pair_in_source434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 8≤L ∧
      ∀ (hLw : 8≤L) (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (hCarrier : parityOriginalOddCarrier434Four d L)
        (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (chi : DirichletCharacter ℂ (2*(8*k).natAbs))
        (rho xi1 xi2 xi3 U E V Z : ℝ) (signed : Bool)
        (m mp z zp : ℕ) (eInt : ℤ)
        (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
        (hm : 0 < m) (hmp : 0 < mp) (hz : 0 < z) (hzp : 0 < zp)
        (hDyad : ∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)≤2*U)
        (hNe : m≠mp)
        (hDet : (mp:ℤ)-(m:ℤ)=eInt*(8*k))
        (hOdd : Odd eInt)
        (hShift : (z:ℤ)+2*k=(zp:ℤ))
        (hDivMp : mp∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) z)
        (hDivM : m∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) zp)
        (buf : ℝ → ℂ) (a b : ℝ)
        (hBufSmooth : ContDiff ℝ ∞ buf)
        (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*(8*k).natAbs) chi 0 0
      parityOriginalHistoricalB633PhysicalPairTerm434
        L rho xi1 xi2 xi3 signed alpha F.residual
        (2*(8*k).natAbs) chi F.lo F.hi m mp z zp≠0 →
      parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hBufSmooth hBufSupport
        (parityOriginalHistoricalRealLogTriple434 U Z m mp z)≠0 →
      ∃ en : ℕ, Odd en ∧ 0<en ∧
        ∃ n : ℕ,
          n∈parityOriginalHistoricalFullNEnvelope434 V ∧
          (mp,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
            d L band slot δ (Nat.ceil (6*U*V)) en m K
            (parityOriginalHistoricalFullNEnvelope434 V) k
            (parityOriginalHistoricalActualZDyadicScale434 z) ∧
          parityOriginalHistoricalCanonicalZ434Four en m mp n=z := by
  filter_upwards [parity_eventually_original_literal_B633_nonzero_implies_coprime_k434_four
      S beta gamma Ck hS hbeta hgamma,
    eventually_ge_atTop (8:ℝ)] with L hAlpha hL
  refine ⟨hL,?_⟩
  intro hLw prime l u hl hlow K k hk hkBound d hCarrier band slot δ ξ chi
    rho xi1 xi2 xi3 U E V Z signed m mp z zp eInt
    hU hE hV hZ hm hmp hz hzp hDyad hNe hDet hOdd hShift
    hDivMp hDivM buf a b hBufSmooth hBufSupport
  dsimp only
  intro hB hF
  let alpha := restrictSequence K
    (b629ActualFineAlpha434 prime L S gamma l u)
  let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*(8*k).natAbs) chi 0 0
  obtain ⟨hCop,hCopMp,hKm,hKmp⟩ := hAlpha.2 prime l u hl hlow
    K k hk hkBound d band slot δ ξ chi rho xi1 xi2 xi3 signed
    m mp z zp hB
  obtain ⟨en,henPos,hDetNat⟩ :=
    parity_original_historical_projected_signed_e_pos_nat434_four
      L hLw U E V Z m mp z k eInt hU hE hm hmp hk hDet
      buf a b hBufSmooth hBufSupport hF
  have hCastProd : (en:ℤ)*(8*k)=eInt*(8*k) := hDetNat.symm.trans hDet
  have hCast : (en:ℤ)=eInt := by
    have hh : ((en:ℤ)-eInt)*(8*k)=0 := by
      linear_combination hCastProd
    have heq : (en:ℤ)-eInt=0 :=
      (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (by norm_num) hk)
    exact sub_eq_zero.mp heq
  have hEnOdd : Odd en := by
    exact_mod_cast (by simpa only [hCast] using hOdd : Odd (en:ℤ))
  obtain ⟨n,hn,hEvent,hZCan⟩ :=
    parity_original_historical_projected_B633_nonzero_schwartz_is_true_source434_four
      d L E U V rho xi1 xi2 xi3 Z hLw hE hU hV hZ
      band slot δ ξ K alpha k chi signed en m mp z zp
      hEnOdd hk hCarrier hm hmp hz hzp (hDyad m hKm).2 (hDyad mp hKmp).2
      hKmp hNe hDetNat hShift hCop hDivMp hDivM hB
      buf a b hBufSmooth hBufSupport hF
  exact ⟨en,hEnOdd,henPos,n,hn,hEvent,hZCan⟩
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
set_option maxHeartbeats 1800000
/-- Original unrestricted Parity(4.17) fully PROJECTED signed ghost
coefficient is pointwise zero AFTER multiplication by the ACTUAL
Parity(4.14) nonlinear 3D Schwartz source weight, whenever no true
capfree B509 physical (e,n,m,mp,z) event exists. The exact original
b629 fine-alpha, complete odd-integer e χ projector, original
P-ordinary cofactor divisors and z+2k shift are retained;
nonintegral and negative e ghosts cancel by the full χ projector
or by positive eta_e support, while full literal B633 terms already
zero cause no false Fourier support hypothesis.

This theorem is a concrete native discharge of the WEIGHTED ghost
zero condition for the arithmetic/projector-correct B633 index
carrier, not an unsupported assertion for each individual χ term.
It still requires a full finite double-cofactor/source index
bijection and legal χ/Fourier sum exchange before original full
Parity(4.17) lowfreq saving closes Type II. -/
theorem parity_eventually_original_projected_actual_B633_weighted_ghost_zero434_four
    (S beta gamma Ck : ℝ)
    (hS : 0<S) (hbeta : 0<beta) (hgamma : 0<gamma) :
    ∀ᶠ L : ℝ in atTop, 8≤L ∧
      ∀ (hLw : 8≤L) (prime : Bool) (l u : ℕ),
      2≤l → Real.exp (beta*L)≤(l:ℝ) →
      ∀ (K : Finset ℕ) (k : ℤ), k≠0 → (k.natAbs:ℝ)≤L^Ck →
      ∀ (d : ℕ) (hCarrier : parityOriginalOddCarrier434Four d L)
        (band : Fin (d+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 d L) band slot).length → ℝ)
        (chi : DirichletCharacter ℂ (2*(8*k).natAbs))
        (rho xi1 xi2 xi3 U E V Z : ℝ) (signed : Bool)
        (m mp z zp : ℕ) (eInt : ℤ)
        (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
        (hm : 0 < m) (hmp : 0 < mp) (hz : 0 < z) (hzp : 0 < zp)
        (hDyad : ∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)≤2*U)
        (hNe : m≠mp)
        (hDet : (mp:ℤ)-(m:ℤ)=eInt*(8*k))
        (hOdd : Odd eInt)
        (hShift : (z:ℤ)+2*k=(zp:ℤ))
        (hDivMp : mp∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) z)
        (hDivM : m∣sourceOriginalOrdinaryPart
          (Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)) zp)
        (buf : ℝ → ℂ) (a b : ℝ)
        (hBufSmooth : ContDiff ℝ ∞ buf)
        (hBufSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b),
      let alpha := restrictSequence K
        (b629ActualFineAlpha434 prime L S gamma l u)
      let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
        (2*(8*k).natAbs) chi 0 0
      (hGhost : ¬(∃ en : ℕ, Odd en ∧ 0<en ∧
        ∃ n : ℕ,
          n∈parityOriginalHistoricalFullNEnvelope434 V ∧
          (mp,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
            d L band slot δ (Nat.ceil (6*U*V)) en m K
            (parityOriginalHistoricalFullNEnvelope434 V) k
            (parityOriginalHistoricalActualZDyadicScale434 z) ∧
          parityOriginalHistoricalCanonicalZ434Four en m mp n=z)) →
      (parityOriginalHistoricalB633PhysicalPairTerm434
        L rho xi1 xi2 xi3 signed alpha F.residual
        (2*(8*k).natAbs) chi F.lo F.hi m mp z zp) *
      parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hBufSmooth hBufSupport
        (parityOriginalHistoricalRealLogTriple434 U Z m mp z)=0 := by
  filter_upwards [parity_eventually_original_projected_actual_B633_schwartz_pair_in_source434_four
    S beta gamma Ck hS hbeta hgamma] with L hReal
  refine ⟨hReal.1,?_⟩
  intro hLw prime l u hl hlow K k hk hkBound d hCarrier band slot δ ξ chi
    rho xi1 xi2 xi3 U E V Z signed m mp z zp eInt
    hU hE hV hZ hm hmp hz hzp hDyad hNe hDet hOdd hShift
    hDivMp hDivM buf a b hBufSmooth hBufSupport
  dsimp only
  intro hGhost
  let alpha := restrictSequence K (b629ActualFineAlpha434 prime L S gamma l u)
  let F := sourceNativePrimeCore 20 d L band slot δ ξ K alpha
    (2*(8*k).natAbs) chi 0 0
  let B : ℂ := parityOriginalHistoricalB633PhysicalPairTerm434
        L rho xi1 xi2 xi3 signed alpha F.residual
        (2*(8*k).natAbs) chi F.lo F.hi m mp z zp
  let f : ℂ := parityOriginalHistoricalActualDyadicCutoffSchwartz434
        L hLw U E (2*V) (8*Z) (8*k) buf a b hBufSmooth hBufSupport
        (parityOriginalHistoricalRealLogTriple434 U Z m mp z)
  change B*f=0
  by_cases hB : B=0
  · rw [hB]
    simp only [zero_mul]
  by_cases hf : f=0
  · rw [hf]
    simp only [mul_zero]
  have hActual := hReal.2 hLw prime l u hl hlow K k hk hkBound
    d hCarrier band slot δ ξ chi rho xi1 xi2 xi3 U E V Z signed
    m mp z zp eInt hU hE hV hZ hm hmp hz hzp hDyad hNe
    hDet hOdd hShift hDivMp hDivM buf a b hBufSmooth hBufSupport
    hB hf
  exact (hGhost hActual).elim
end Green64Analytic.Parity
end
end
