module

public import Green64.Library.Sieve.Foundations.Part040
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part039

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part040` to the shift 4u+1.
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
set_option maxHeartbeats 5500000
/-- Exact ORIGINAL physical B' post-Cauchy finite signed sum is
unchanged by inserting the actual C∞ dyadic ψ partition and
restricting its j-outer to the true globally attained physical
Z heights and immediately preceding half-scales. This is an
IDENTITY, not a norm inequality or hard ψ mask. Original actual
physical n,m' are retained once, and all odd e including P-group
factors remain permitted. The only weight-support premise says
nonzero W entails the SOURCE η_eη_n support; source z-range is
separate and must be discharged from corrected cap-free geometry.
Both are explicit, so no conditional TypeII claim is smuggled. -/
theorem parity_original_true_physical_full_smooth_dyadic_source_neighbor_reindex434_four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) (N : ℕ)
    (W : (ℕ×ℕ) → ℂ)
    (he : e∈parityOriginalHistoricalFullOddEEnvelope434 E)
    (hm : m∈K)
    (hk : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K)
    (hJ : J ⊆ parityOriginalHistoricalFullNEnvelope434 V)
    (hW : ∀q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k, W q≠0 →
      parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2≠0)
    (hZrange : ∀q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k, W q≠0 →
      (2:ℝ)≤(parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ) ∧
      (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)≤(2:ℝ)^(N+1)) :
    let ZG := parityOriginalHistoricalFullOddOriginalZUnion434Four
      d L E V hL band slot δ Y K
    let ZSmooth := parityOriginalActualSmoothPsiNeighborZEnvelope434 ZG
    let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k
    (∑q∈S,W q) =
      ∑j∈(Finset.range (N+1)).filter (fun j => (2:ℕ)^j∈ZSmooth),
        ∑q∈S,
          parityOriginalHistoricalDyadicSmoothPsi434
            ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(2:ℝ)^j)*W q := by
  classical
  let ZG := parityOriginalHistoricalFullOddOriginalZUnion434Four
    d L E V hL band slot δ Y K
  let ZSmooth := parityOriginalActualSmoothPsiNeighborZEnvelope434 ZG
  let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
    d L band slot δ Y e m K J k
  let F : ℕ → ℂ := fun j =>
    ∑q∈S,parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(2:ℝ)^j)*W q
  have hF : (∑q∈S,W q) = ∑j∈Finset.range (N+1),F j := by
    exact parity_original_true_physical_full_smooth_dyadic_reindex434_four
      d L band slot δ Y e m K J k N W hZrange
  have hNo (j : ℕ) (hj : j∈Finset.range (N+1))
      (hnot : (2:ℕ)^j∉ZSmooth) : F j=0 := by
    dsimp [F]
    apply Finset.sum_eq_zero
    intro q hq
    by_cases hw0 : W q=0
    · simp only [hw0,mul_zero]
    have hw : parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2≠0 :=
      hW q hq hw0
    have hz : 0<parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2 := by
      have hr := (hZrange q hq hw0).1
      have hh : (0:ℝ)<(parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ) := by linarith
      exact_mod_cast hh
    let Z : ℕ := parityOriginalHistoricalActualZDyadicScale434
      (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2)
    have hq0 := Finset.mem_filter.mp hq
    have hprod := Finset.mem_product.mp hq0.1
    have hJfull : q.2∈parityOriginalHistoricalFullNEnvelope434 V :=
      hJ hprod.2
    have hprodFull : q∈(parityOriginalHistoricalKPrimeFibre434Four e m K k).product
        (parityOriginalHistoricalFullNEnvelope434 V) :=
      Finset.mem_product.mpr ⟨hprod.1,hJfull⟩
    have hqZ : q∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
        d L band slot δ Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k Z := by
      apply Finset.mem_filter.mpr
      refine ⟨hprodFull,⟨hq0.2,hz,rfl⟩⟩
    have hpsi0 : parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/(2:ℝ)^j)=0 := by
      by_contra hnon
      have hmem := parity_original_full_odd_physical_smooth_psi_full_neighbor_support434_four
        d L E V hL band slot δ Y K e m k Z j q he hm hk hqZ hw hnon
      exact hnot hmem
    rw [hpsi0,zero_mul]
  let T : Finset ℕ := (Finset.range (N+1)).filter (fun j => (2:ℕ)^j∈ZSmooth)
  have hSubset : T⊆Finset.range (N+1) := Finset.filter_subset _ _
  have hFilter : (∑j∈Finset.range (N+1),F j) = ∑j∈T,F j := by
    apply (Finset.sum_subset hSubset ?_).symm
    intro j hj hnot
    have hNoZ : (2:ℕ)^j∉ZSmooth := by
      intro hh
      exact hnot (Finset.mem_filter.mpr ⟨hj,hh⟩)
    exact hNo j hj hNoZ
  dsimp only
  exact hF.trans hFilter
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
/-- **TRUE ORIGINAL SOURCE 3D ψ-SUPPORT EQUALITY**. For every
physical Q/P/B509 ungated odd-e, n, m,m',z event and every
smooth dyadic Z with ψ(z/Z)≠0, the source-constructed 3D
Schwartz kernel f at the exact physical log triple equals the
original actual η_e(e/E)η_n(n/V). The original h=-2 inverse
(4.14) and the true source k=(m'-m)/e are retained. This closes
the fatal missing half-dyad buffer: the old statement requiring
z∈[Z,2Z] alone cannot justify ψ support (1,4). -/
theorem parity_original_ungated_true_psi_dyadic_eta_physical_point_3d434_four
    (d : ℕ) (L : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m mp n : ℕ) (he : Odd e) (hneq : m≠mp)
    (hValid : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ Y e m mp n)
    (U E V Z : ℝ) (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
    (k : ℤ) (hk : parityOriginalHistoricalOffdiagK434Four e m mp=k)
    (hmLo : U≤(m:ℝ)) (hmHi : (m:ℝ)≤2*U)
    (hmpLo : U≤(mp:ℝ)) (hmpHi : (mp:ℝ)≤2*U)
    (hPsi : parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m mp n:ℝ)/Z)≠0)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → a≤t ∧ t≤b)
    (hOne4 : ∀t∈Set.Icc (0:ℝ) (Real.log 4),buf t=1) :
    ((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e n:ℝ):ℂ) =
    parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
      (parityOriginalHistoricalRealLogTriple434 U Z m mp
        (parityOriginalHistoricalCanonicalZ434Four e m mp n)) := by
  let etaE := parityOriginalHistoricalDyadicEtaEAtLComplex434 L hL
  let etaN := parityOriginalHistoricalActualEtaN434
  have hSource := parity_original_historical_ungated_source_eta_equals_euclidean_3d434_four
    d L band slot δ Y e m mp n he hneq hValid
    U E V Z hU hE hV hZ buf etaE etaN a b hSmooth
    (parity_original_historical_dyadic_eta_e_L_complex_smooth434 L hL)
    parity_original_historical_actual_eta_n_smooth434 hSupport
  rw [hk] at hSource
  have hLogs := parity_original_true_psi_log_triple_in_buffer434
    U Z m mp (parityOriginalHistoricalCanonicalZ434Four e m mp n)
    hU hZ hmLo hmHi hmpLo hmpHi hPsi
  have hb0 := hOne4 (Real.log ((m:ℝ)/U)) hLogs.1
  have hb1 := hOne4 (Real.log ((mp:ℝ)/U)) hLogs.2.1
  have hb2 := hOne4
    (Real.log ((parityOriginalHistoricalCanonicalZ434Four e m mp n:ℕ)/Z)) hLogs.2.2
  rw [hb0,hb1,hb2] at hSource
  have hWeight := parity_original_historical_dyadic_eta_weight_is_complex_product434
    L E V hL e n
  simp only [one_mul] at hSource
  exact hWeight.trans hSource.symm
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
set_option maxHeartbeats 10000000
/-- TRUE original SOURCE smooth-ψ Parity(4.14) full R³ Fourier
identity for an arbitrary finite family of physical h=-2 B509
prime-slot/rough-cofactor signed weights. No artificial dyadic
indicator z∈[Z,2Z] is imposed: the original ψ(z/Z) lives in (1,4),
and the actual C∞ log buffer equals one through log4. The identity
keeps repeated natural e,m',n,z source multiplicities; terms with
zero ψ vanish on BOTH sides without an impossible range hypothesis.
The external original Q-allocation Fourier frequencies do not enter
this identity and can be summed subsequently. -/
theorem parity_original_ungated_true_psi_physical_finite_3d_fourier434_four
    {ι : Type*} (S : Finset ι) (W : ι → ℂ) (mp n : ι → ℕ)
    (d : ℕ) (L : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (he : Odd e)
    (U E V Z : ℝ) (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
    (k : ℤ) (hmLo : U≤(m:ℝ)) (hmHi : (m:ℝ)≤2*U)
    (hPhysical : ∀i∈S,
      m≠mp i ∧
      parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot δ Y e m (mp i) (n i) ∧
      parityOriginalHistoricalOffdiagK434Four e m (mp i)=k ∧
      U≤(mp i:ℝ) ∧ (mp i:ℝ)≤2*U)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
    (hOne4 : ∀x∈Set.Icc (0:ℝ) (Real.log 4),buf x=1) :
    let t : ι → EuclideanSpace ℝ (Fin 3) :=
      parityOriginalHistoricalPhysicalFourierEventTriple434Four U Z e m mp n
    let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
    let Wpsi : ι → ℂ := fun i =>
      W i * parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four e m (mp i) (n i):ℝ)/Z)
    (∑i∈S,Wpsi i *
      ((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e (n i):ℝ):ℂ)) =
      ∫ζ : EuclideanSpace ℝ (Fin 3),
        parityOriginal3DPhysicalFiniteTwistedSource434 S Wpsi t f ζ := by
  classical
  dsimp only
  let t : ι → EuclideanSpace ℝ (Fin 3) :=
    parityOriginalHistoricalPhysicalFourierEventTriple434Four U Z e m mp n
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
  let Wpsi : ι → ℂ := fun i => W i *
    parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m (mp i) (n i):ℝ)/Z)
  have hTerm (i : ι) (hi : i∈S) :
      Wpsi i * ((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e (n i):ℝ):ℂ) =
      Wpsi i * f (t i) := by
    by_cases hψ : parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four e m (mp i) (n i):ℝ)/Z)=0
    · simp [Wpsi,hψ]
    · obtain ⟨hne,hvalid,hk,hmpLo,hmpHi⟩ := hPhysical i hi
      have hh := parity_original_ungated_true_psi_dyadic_eta_physical_point_3d434_four
        d L hL band slot δ Y e m (mp i) (n i) he hne hvalid
        U E V Z hU hE hV hZ k hk hmLo hmHi hmpLo hmpHi hψ
        buf a b hSmooth hSupport hOne4
      change ((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e (n i):ℝ):ℂ) =
        f (t i) at hh
      rw [hh]
  calc
    _ = parityOriginal3DPhysicalFiniteSignal434 S Wpsi t f := by
      unfold parityOriginal3DPhysicalFiniteSignal434
      apply Finset.sum_congr rfl
      intro i hi
      exact hTerm i hi
    _ = ∫ζ : EuclideanSpace ℝ (Fin 3),
        parityOriginal3DPhysicalFiniteTwistedSource434 S Wpsi t f ζ :=
      parity_original_3d_physical_finite_source_fourier_fubini434 S Wpsi t f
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
set_option maxHeartbeats 10000000
/-- The literal ORIGINAL smooth ψ(z/Z) signed physical source and
its common 3D Fourier BALL differ by the paid true H-th Schwartz
moment times the exact sum of ABSOLUTE physical signed coefficients.
This is an application to the ACTUAL η_eη_n source, not merely an
abstract truncation of an arbitrary artificially truncated cell.
The original ψ-neighbor half-dyad is fully included; no norm
monotonicity of signed subsets or extra count of source events. -/
theorem parity_original_ungated_true_psi_physical_finite_3d_ball_error434_four
    {ι : Type*} (S : Finset ι) (W : ι → ℂ) (mp n : ι → ℕ)
    (d : ℕ) (L : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (he : Odd e)
    (U E V Z : ℝ) (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
    (k : ℤ) (hmLo : U≤(m:ℝ)) (hmHi : (m:ℝ)≤2*U)
    (hPhysical : ∀i∈S,
      m≠mp i ∧
      parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot δ Y e m (mp i) (n i) ∧
      parityOriginalHistoricalOffdiagK434Four e m (mp i)=k ∧
      U≤(mp i:ℝ) ∧ (mp i:ℝ)≤2*U)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
    (hOne4 : ∀x∈Set.Icc (0:ℝ) (Real.log 4),buf x=1)
    (H : ℕ) (T : ℝ) (hT : 0<T) :
    let t : ι → EuclideanSpace ℝ (Fin 3) :=
      parityOriginalHistoricalPhysicalFourierEventTriple434Four U Z e m mp n
    let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
    let Wpsi : ι → ℂ := fun i =>
      W i * parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four e m (mp i) (n i):ℝ)/Z)
    ‖(∑i∈S,Wpsi i *
      ((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e (n i):ℝ):ℂ)) -
      (∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
        parityOriginal3DPhysicalFiniteTwistedSource434 S Wpsi t f ζ)‖ ≤
      parityOriginal3DPhysicalFiniteCoefficientMass434 S Wpsi *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H) := by
  classical
  dsimp only
  let t : ι → EuclideanSpace ℝ (Fin 3) :=
    parityOriginalHistoricalPhysicalFourierEventTriple434Four U Z e m mp n
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
  let Wpsi : ι → ℂ := fun i => W i *
    parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m (mp i) (n i):ℝ)/Z)
  have hSource := parity_original_ungated_true_psi_physical_finite_3d_fourier434_four
    S W mp n d L hL band slot δ Y e m he
    U E V Z hU hE hV hZ k hmLo hmHi hPhysical
    buf a b hSmooth hSupport hOne4
  dsimp only at hSource
  have hSourceFinite :
      (∑i∈S,Wpsi i *
        ((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e (n i):ℝ):ℂ)) =
      parityOriginal3DPhysicalFiniteSignal434 S Wpsi t f := by
    calc
      _ = ∫ζ : EuclideanSpace ℝ (Fin 3),
        parityOriginal3DPhysicalFiniteTwistedSource434 S Wpsi t f ζ := hSource
      _ = _ := (parity_original_3d_physical_finite_source_fourier_fubini434 S Wpsi t f).symm
  rw [hSourceFinite]
  exact parity_original_historical_actual_dyadic_finite_3d_truncation434
    S Wpsi t H L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport T hT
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
set_option maxHeartbeats 14000000
/-- Full actual original h=-2, r20 B509 PHYSICAL smooth ψ
contribution at one e,m,k,Z, with all genuine natural m',n
source events, Q/P prime-slot/rough fine alpha, W1, ε=1/E,
signed group and true moving η_e(e/E)η_n(n/V). The true ψ is
smooth and has support (1,4), not the sharp Z-binary indicator. -/
def parityOriginalActualTruePsiPhysicalCell434Four
    (d : ℕ) (L E V Z : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) : ℂ :=
  ∑q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k,
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
    parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/Z) *
    (((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2:ℝ):ℂ))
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
set_option maxHeartbeats 14000000
/-- The literal same physical source coefficient moved inside ONE
common 3D Fourier BALL, with a source-fixed log4 buffer. This is
the exact Fourier truncation candidate needed by full original
post-Cauchy SOURCE reconstruction, not the canonical binary Z
Fourier cell from the old incomplete half-neighbor interface. -/
def parityOriginalActualTruePsiPhysicalCellFourierBall434Four
    (d : ℕ) (L U E V Z : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ)
    (buf : ℝ → ℂ) (a b T : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t≠0 → a≤t ∧ t≤b) : ℂ :=
  let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
    d L band slot δ Y e m K J k
  let W : (ℕ×ℕ) → ℂ := fun q =>
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
    parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/Z)
  let t := parityOriginalHistoricalPhysicalFourierEventTriple434Four
    U Z e m (fun q : ℕ×ℕ=>q.1) (fun q : ℕ×ℕ=>q.2)
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
  ∫ ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
    parityOriginal3DPhysicalFiniteTwistedSource434 S W t f ζ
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
set_option maxHeartbeats 14000000
/-- The true original full-odd e,n,m,m' B509 physical smooth ψ
source contribution is approximated by the correctly buffered
3D Fourier BALL, with EXACT error bounded by actual positive
absolute physical source mass times finite source Schwartz moment.
No subset norm monotonicity and no incorrect z≤2Z hypothesis;
full neighboring smooth dyad z/Z up to 4 is LEGAL. -/
theorem parity_original_true_psi_ungated_physical_cell_ball_error434_four
    (d : ℕ) (L U E V Z : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ)
    (he : Odd e) (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
    (hm : m∈K) (hDyad : ∀mp∈K,U≤(mp:ℝ) ∧ (mp:ℝ)≤2*U)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀x:ℝ,buf x≠0 → a≤x ∧ x≤b)
    (hOne4 : ∀x∈Set.Icc (0:ℝ) (Real.log 4),buf x=1)
    (H : ℕ) (T : ℝ) (hT : 0<T) :
    let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot δ Y e m K J k
    let W : (ℕ×ℕ) → ℂ := fun q =>
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
      parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/Z)
    let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
    ‖parityOriginalActualTruePsiPhysicalCell434Four
        d L E V Z hL band slot δ ξ rho alpha signed Y e m K J k -
      parityOriginalActualTruePsiPhysicalCellFourierBall434Four
        d L U E V Z hL band slot δ ξ rho alpha signed Y e m K J k
        buf a b T hSmooth hSupport‖ ≤
      parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H) := by
  classical
  let S := parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
    d L band slot δ Y e m K J k
  let W : (ℕ×ℕ) → ℂ := fun q =>
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
    parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/Z)
  let mp : (ℕ×ℕ)→ℕ := fun q=>q.1
  let n : (ℕ×ℕ)→ℕ := fun q=>q.2
  have hPhysical : ∀q∈S,
      m≠mp q ∧ parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot δ Y e m (mp q) (n q) ∧
      parityOriginalHistoricalOffdiagK434Four e m (mp q)=k ∧
      U≤(mp q:ℝ) ∧ (mp q:ℝ)≤2*U := by
    intro q hq
    obtain ⟨hprod,hvalid⟩ := Finset.mem_filter.mp hq
    obtain ⟨hmp,hJ⟩ := Finset.mem_product.mp hprod
    obtain ⟨hmpK,hk⟩ := Finset.mem_filter.mp hmp
    obtain ⟨hne,hmK⟩ := Finset.mem_erase.mp hmpK
    obtain ⟨hl,hu⟩ := hDyad q.1 hmK
    exact ⟨hne.symm,hvalid,hk,hl,hu⟩
  let t := parityOriginalHistoricalPhysicalFourierEventTriple434Four
    U Z e m mp n
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
  have hMain := parity_original_ungated_true_psi_physical_finite_3d_ball_error434_four
    S (fun q => parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1)
    mp n d L hL band slot δ Y e m he U E V Z
    hU hE hV hZ k (hDyad m hm).1 (hDyad m hm).2 hPhysical
    buf a b hSmooth hSupport hOne4 H T hT
  dsimp only at hMain ⊢
  simpa only [parityOriginalActualTruePsiPhysicalCell434Four,
    parityOriginalActualTruePsiPhysicalCellFourierBall434Four,W,S,
    mp,n,t,f,mul_assoc] using hMain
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
set_option maxHeartbeats 13000000
/-- Actual full-odd h=-2 B509 physical carrier, restricted ONLY
where the original NONNEGATIVE smooth η_e(e/E)η_n(n/V) weight is
nonzero. This is the correct filter BEFORE truncating 3D Fourier:
zero-η events vanish in the complete source but can leave a
nonzero truncated Fourier ghost, so deleting them AFTER Fourier
is invalid. -/
def parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
    (d : ℕ) (L E V : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) : Finset (ℕ×ℕ) :=
  (parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
    d L band slot δ Y e m K J k).filter
      (fun q => parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2  ≠  0)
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
set_option maxHeartbeats 13000000
/-- Exact original source identity that removes ONLY zero actual
ηeηn terms BEFORE applying 3D Fourier inversion. All original
signed h=-2 Q/P/B509/H0 weights and the actual smooth ψ(z/Z)
remain unchanged. This filter is legal because source η=0 kills
the corresponding full physical contribution algebraically. -/
theorem parity_original_actual_true_psi_eta_active_source_exact434_four
    (d : ℕ) (L E V Z : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ) :
    parityOriginalActualTruePsiPhysicalCell434Four
      d L E V Z hL band slot δ ξ rho alpha signed Y e m K J k =
    ∑q∈parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
        d L E V hL band slot δ Y e m K J k,
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
      parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/Z) *
      (((parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2:ℝ):ℂ)) := by
  classical
  unfold parityOriginalActualTruePsiPhysicalCell434Four
    parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hη : parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2  ≠  0
  · rw [if_pos hη]
  · have hz : parityOriginalHistoricalDyadicEtaWeight434 L E V hL e q.2 = 0 :=
      not_ne_iff.mp hη
    rw [if_neg hη]
    simp [hz]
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
set_option maxHeartbeats 13000000
/-- The TRUE SOURCE restricted-eta C∞ smooth ψ 3D Fourier BALL
at one physical e,m,k,Z. In contrast to the unrestricted historical
B633 Fourier ball, this object contains NO zero-eta ghost events;
its full source integral is EXACTLY original source by previous
native identity. It is a mathematically separate Fourier object,
not yet identified with the unrestricted Parity(4.17) correlation. -/
def parityOriginalActualTruePsiEtaActiveFourierBall434Four
    (d : ℕ) (L U E V Z : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ)
    (buf : ℝ → ℂ) (a b T : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀t:ℝ,buf t ≠ 0 → a≤t ∧ t≤b) : ℂ :=
  let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
    d L E V hL band slot δ Y e m K J k
  let W : (ℕ×ℕ) → ℂ := fun q =>
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
    parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/Z)
  let t := parityOriginalHistoricalPhysicalFourierEventTriple434Four
    U Z e m (fun q : ℕ×ℕ=>q.1) (fun q : ℕ×ℕ=>q.2)
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
  ∫ζ in ({ζ : EuclideanSpace ℝ (Fin 3) | ‖ζ‖≤T}:Set _),
    parityOriginal3DPhysicalFiniteTwistedSource434 S W t f ζ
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
set_option maxHeartbeats 13000000
/-- Direct original source smoothed ψ physical cell minus its
**eta-active-only** low-frequency 3D Fourier BALL has paid error
bounded by EXACT eta-active positive coefficient mass M_H/T^H.
This avoids uncontrolled Fourier ghosts from e,n where original
η=0, preserves both real neighbor dyads z/Z<4, and retains full
natural source multiplicities and literal H0/W1/epsilon weights.
An honest separate bridge is required before using the Parity(4.17)
UNRESTRICTED Fourier-ball estimate on this restricted ball. -/
theorem parity_original_actual_true_psi_eta_active_cell_ball_error434_four
    (d : ℕ) (L U E V Z : ℝ) (hL : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (alpha : ℕ → ℂ) (signed : Bool)
    (Y e m : ℕ) (K J : Finset ℕ) (k : ℤ)
    (he : Odd e) (hU : 0<U) (hE : 0<E) (hV : 0<V) (hZ : 0<Z)
    (hm : m∈K) (hDyad : ∀mp∈K,U≤(mp:ℝ) ∧ (mp:ℝ)≤2*U)
    (buf : ℝ → ℂ) (a b : ℝ)
    (hSmooth : ContDiff ℝ ∞ buf)
    (hSupport : ∀x:ℝ,buf x ≠ 0 → a≤x ∧ x≤b)
    (hOne4 : ∀x∈Set.Icc (0:ℝ) (Real.log 4),buf x=1)
    (H : ℕ) (T : ℝ) (hT : 0<T) :
    let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
      d L E V hL band slot δ Y e m K J k
    let W : (ℕ×ℕ) → ℂ := fun q =>
      parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
        d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
      parityOriginalHistoricalDyadicSmoothPsi434
        ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/Z)
    let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
      L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
    ‖parityOriginalActualTruePsiPhysicalCell434Four
        d L E V Z hL band slot δ ξ rho alpha signed Y e m K J k -
      parityOriginalActualTruePsiEtaActiveFourierBall434Four
        d L U E V Z hL band slot δ ξ rho alpha signed Y e m K J k
        buf a b T hSmooth hSupport‖ ≤
      parityOriginal3DPhysicalFiniteCoefficientMass434 S W *
        (parityOriginal3DSourceMomentFiniteBudget434 H f/T^H) := by
  classical
  let S := parityOriginalActualTruePsiEtaActivePhysicalEvents434Four
    d L E V hL band slot δ Y e m K J k
  let W : (ℕ×ℕ) → ℂ := fun q =>
    parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1 *
    parityOriginalHistoricalDyadicSmoothPsi434
      ((parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2:ℝ)/Z)
  let mp : (ℕ×ℕ)→ℕ := fun q=>q.1
  let n : (ℕ×ℕ)→ℕ := fun q=>q.2
  have hPhysical : ∀q∈S,
      m≠mp q ∧ parityOriginalHistoricalUngatedPhysicalValidN434Four
        d L band slot δ Y e m (mp q) (n q) ∧
      parityOriginalHistoricalOffdiagK434Four e m (mp q)=k ∧
      U≤(mp q:ℝ) ∧ (mp q:ℝ)≤2*U := by
    intro q hq
    obtain ⟨hBase,hη⟩ := Finset.mem_filter.mp hq
    obtain ⟨hprod,hvalid⟩ := Finset.mem_filter.mp hBase
    obtain ⟨hmp,hJ⟩ := Finset.mem_product.mp hprod
    obtain ⟨hmpK,hk⟩ := Finset.mem_filter.mp hmp
    obtain ⟨hne,hmK⟩ := Finset.mem_erase.mp hmpK
    obtain ⟨hl,hu⟩ := hDyad q.1 hmK
    exact ⟨hne.symm,hvalid,hk,hl,hu⟩
  let t := parityOriginalHistoricalPhysicalFourierEventTriple434Four U Z e m mp n
  let f := parityOriginalHistoricalActualDyadicCutoffSchwartz434
    L hL U E (2*V) (8*Z) (8*k) buf a b hSmooth hSupport
  have hBase := parity_original_ungated_true_psi_physical_finite_3d_ball_error434_four
    S (fun q => parityOriginalHistoricalUngatedOffdiagPhysicalAtENMMp434Four
      d L band slot δ ξ rho alpha signed Y e q.2 m q.1)
    mp n d L hL band slot δ Y e m he U E V Z
    hU hE hV hZ k (hDyad m hm).1 (hDyad m hm).2 hPhysical
    buf a b hSmooth hSupport hOne4 H T hT
  have hSrc := parity_original_actual_true_psi_eta_active_source_exact434_four
    d L E V Z hL band slot δ ξ rho alpha signed Y e m K J k
  dsimp only at hBase ⊢
  rw [hSrc]
  simpa only [parityOriginalActualTruePsiEtaActiveFourierBall434Four,
    S,W,mp,n,t,f,mul_assoc] using hBase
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
set_option maxHeartbeats 7000000
/-- Every genuine ORIGINAL h=-2 full-odd physical e,m,k,m',n atom
with nonzero actual eta_e(e/E)eta_n(n/V) belongs to the TRUE
nonzero-source-weight global signed k support KSm. The proof
constructs its physical canonical z and its actual binary Z cell
and retains all source Q/P/H0 factors; no P-free-e selection. -/
theorem parity_original_full_odd_nonzero_weight_event_implies_smoothed_k434_four
    (d : ℕ) (L E V : ℝ) (hLw : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K : Finset ℕ) (k : ℤ)
    (he : e∈parityOriginalHistoricalFullOddEEnvelope434 E)
    (hm : m∈K) (hk : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K)
    (q : ℕ×ℕ)
    (hq : q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot delta Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k)
    (hWeight : parityOriginalHistoricalDyadicEtaWeight434 L E V hLw e q.2≠0) :
    k∈parityOriginalHistoricalFullOddSmoothedKUnion434Four
      d L E V hLw band slot delta Y K := by
  classical
  let J := parityOriginalHistoricalFullNEnvelope434 V
  let z := parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2
  let Z := parityOriginalHistoricalActualZDyadicScale434 z
  have heOdd : Odd e := (Finset.mem_filter.mp he).2
  have hqData := Finset.mem_filter.mp hq
  have hp := Finset.mem_product.mp hqData.1
  have hmp := Finset.mem_filter.mp hp.1
  have hNe : m≠q.1 := (Finset.mem_erase.mp hmp.1).1.symm
  have hz : 0<z := (parity_original_historical_ungated_physical_valid_k_z434_four
    d L band slot delta Y e m q.1 q.2 heOdd hNe hqData.2).2.1
  have hqZ : q∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
      d L band slot delta Y e m K J k Z := by
    exact Finset.mem_filter.mpr ⟨hqData.1,⟨hqData.2,hz,rfl⟩⟩
  have hZ : Z∈parityOriginalHistoricalUngatedFullOddNonzeroWeightZCells434Four
      d L E V hLw band slot delta Y e m K J k := by
    unfold parityOriginalHistoricalUngatedFullOddNonzeroWeightZCells434Four
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨q,hq,rfl⟩, ⟨q,hqZ,hWeight⟩⟩
  unfold parityOriginalHistoricalFullOddSmoothedKUnion434Four
  apply Finset.mem_biUnion.mpr
  refine ⟨e,he,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨m,hm,?_⟩
  exact Finset.mem_filter.mpr ⟨hk,⟨Z,hZ⟩⟩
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
set_option maxHeartbeats 7000000
/-- A missing k from the source ACTUAL smoothed KSm carrier means
literally every natural η_eη_n physical event coefficient is zero.
The conclusion is pointwise only for the nonnegative real eta-weight,
NOT for an individual character or a Fourier-truncated ghost. -/
theorem parity_original_full_odd_outside_smoothed_k_eta_zero434_four
    (d : ℕ) (L E V : ℝ) (hLw : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y e m : ℕ) (K : Finset ℕ) (k : ℤ)
    (he : e∈parityOriginalHistoricalFullOddEEnvelope434 E)
    (hm : m∈K) (hk : k∈parityOriginalHistoricalNonzeroKSupport434Four e m K)
    (hNoK : k∉parityOriginalHistoricalFullOddSmoothedKUnion434Four
      d L E V hLw band slot delta Y K)
    (q : ℕ×ℕ)
    (hq : q∈parityOriginalHistoricalUngatedFullOddKPhysicalEvents434Four
      d L band slot delta Y e m K (parityOriginalHistoricalFullNEnvelope434 V) k) :
    parityOriginalHistoricalDyadicEtaWeight434 L E V hLw e q.2=0 := by
  by_contra hh
  exact hNoK (parity_original_full_odd_nonzero_weight_event_implies_smoothed_k434_four
    d L E V hLw band slot delta Y e m K k he hm hk q hq hh)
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
set_option maxHeartbeats 6500000
/-- Each ORIGINAL physically attained nonzero eta-weight canonical
binary z-dyad is truly a power of TWO, since the source definition
uses 2^(Nat.log 2 z). This is not an arbitrary source Z label. -/
theorem parity_original_full_odd_nonzero_Z_union_is_binary_power434_four
    (d : ℕ) (L E V : ℝ) (hLw : 8≤L)
    (band : Fin (d+1)) (slot : Fin 20)
    (delta : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (Y : ℕ) (K : Finset ℕ) (Z : ℕ)
    (hZ : Z∈parityOriginalHistoricalFullOddOriginalZUnion434Four
      d L E V hLw band slot delta Y K) :
    ∃j : ℕ, Z=(2:ℕ)^j := by
  classical
  unfold parityOriginalHistoricalFullOddOriginalZUnion434Four at hZ
  obtain ⟨e,he,hR⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨m,hm,hR⟩ := Finset.mem_biUnion.mp hR
  obtain ⟨k,hk,hcell⟩ := Finset.mem_biUnion.mp hR
  have hImage := (Finset.mem_filter.mp hcell).1
  obtain ⟨q,hq,hEq⟩ := Finset.mem_image.mp hImage
  refine ⟨Nat.log 2 (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2),?_⟩
  simpa only [parityOriginalHistoricalPhysicalZScaleOfEvent434Four,
    parityOriginalHistoricalActualZDyadicScale434] using hEq.symm
end Green64Analytic.Parity
end
end
