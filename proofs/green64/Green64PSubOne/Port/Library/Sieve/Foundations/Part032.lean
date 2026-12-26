module

public import Green64.Library.Sieve.Foundations.Part032
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part031

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part032` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 27000000
/-- The REAL remaining source-boundary obligation in Parity(4.17)
can be discharged for a true B633 unrestricted two-prime-slot
pair, after FIRST choosing the geometrically CORRECT u cap
Ybox=ceil(6UV), provided its recovered shared n carries the
actual nonzero η_e(e/E)η_n(n/V) smoothing weight.

Original B633 nonzero ⇒ BOTH H0 reserved B509 slots (PROVED),
reverse ordinary-P divisors and shifted k recover ONE common n,
η_n≠0 ⇒ n∈Nfull, and full m,m'∈[U,2U) with η_n support
implies BOTH e*v and e*v'≤Ybox automatically. Hence the
unrestricted pair then belongs to the EXACT true ungated B509
physical k/Z source. All e including P-prime factors allowed.

The property hEta is only a SOURCE weight-nonzero hypothesis,
NOT a new analytic estimate or cancellation assumption. The
theorem is conditional on the corrected Ybox SOURCE model;
the prior Y0=floor(2exp L) selected input still requires a
separate SOURCE comparison. -/
theorem parity_original_historical_lowfreq_nonzero_B633_smooth_pair_in_full_box434_four
    (d : ℕ) (L E U V rho xi1 xi2 xi3 : ℝ)
    (hL : 8≤L) (hE : 0<E) (hU : 0<U) (hV : 0<V)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (K : Finset ℕ) (alpha : ℕ → ℂ)
    (k : ℤ) (chi : DirichletCharacter ℂ (2*(8*k).natAbs))
    (signed : Bool) (e m mp z zp : ℕ)
    (he : Odd e) (hC : parityOriginalOddCarrier434Four d L)
    (hm : 0 < m) (hmp : 0 < mp)
    (hz : 0 < z) (hzp : 0 < zp)
    (hmDyad : (m:ℝ)≤2*U) (hmpDyad : (mp:ℝ)≤2*U)
    (hmpMem : mp ∈ K) (hNe : m ≠ mp)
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
    (hEta : ∀n : ℕ,
      m*n=4*(e*(z/mp))+1 → mp*n=4*(e*(zp/m))+1 →
      parityOriginalHistoricalDyadicEtaWeight434 L E V hL e n≠0) :
    ∃n : ℕ,
      n∈parityOriginalHistoricalFullNEnvelope434 V ∧
      (mp,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
        d L band slot δ (Nat.ceil (6*U*V)) e m K
        (parityOriginalHistoricalFullNEnvelope434 V) k
        (parityOriginalHistoricalActualZDyadicScale434 z) ∧
      parityOriginalHistoricalCanonicalZ434Four e m mp n=z := by
  let P := Finset.univ.biUnion (sourceOriginalPAllActualBands 20 L)
  obtain ⟨v,vp,n,hv,hvp,hZ,hZp,hMN,hMpN⟩ :=
    parity_original_historical_reverse_417_divisor_pair_to_source_n434_four
      P m mp e z zp k hm hmp hz hzp hDet hShift hCop hDivMp hDivM
  have hVQuot : z/mp=v := by
    rw [hZ]
    exact Nat.mul_div_cancel_left v hmp
  have hVPQuot : zp/m=vp := by
    rw [hZp]
    exact Nat.mul_div_cancel_left vp hm
  have hEtaActual : parityOriginalHistoricalDyadicEtaWeight434 L E V hL e n≠0 := by
    apply hEta n
    · rw [hVQuot]; exact hMN
    · rw [hVPQuot]; exact hMpN
  have hNRange := (parity_original_historical_full_odd_nonzero_smooth_e_n_ranges434
    L E V hL hE hV e n hEtaActual).2.2
  have hnHi : (n:ℝ)≤3*V := hNRange.2.le
  have hJ : n∈parityOriginalHistoricalFullNEnvelope434 V :=
    parity_original_historical_ungated_nonzero_eta_n_in_full_envelope434
      L E V hL hE hV e n hEtaActual
  have hCaps := parity_original_historical_ungated_box_both_natural_u_caps434_four
    U V hU.le hV.le m mp n e v vp hmDyad hmpDyad hnHi hMN hMpN
  have hSlots := parity_original_historical_B633_pair_nonzero_requires_both_H0_slots434
    d L band slot δ ξ K alpha (2*(8*k).natAbs) chi
    rho xi1 xi2 xi3 signed m mp z zp
    (by rw [hVQuot]; exact hv) (by rw [hVPQuot]; exact hvp) hNonzero
  have hVS : sourceOriginalOrdinaryPart P v ∈
      parityOriginalReservedCartesianVStarSupport434 d L band slot δ := by
    rw [←hVQuot]
    exact hSlots.1
  have hVPS : sourceOriginalOrdinaryPart P vp ∈
      parityOriginalReservedCartesianVStarSupport434 d L band slot δ := by
    rw [←hVPQuot]
    exact hSlots.2
  have hvOdd : Odd v := parity_odd_of_ordinary_part_odd434_four P v hv.ne'
    (parity_odd_carrier_P_ne_two434_four hC)
    (parity_odd_carrier_vstar_odd434_four hC band slot δ _ hVS)
  have hvpOdd : Odd vp := parity_odd_of_ordinary_part_odd434_four P vp hvp.ne'
    (parity_odd_carrier_P_ne_two434_four hC)
    (parity_odd_carrier_vstar_odd434_four hC band slot δ _ hVPS)
  have hPosN : 0 < n := by
    have hh : 0 < m*n := by rw [hMN]; omega
    exact Nat.pos_of_mul_pos_left hh
  have hSource : parityOriginalHistoricalUngatedPhysicalValidN434Four
      d L band slot δ (Nat.ceil (6*U*V)) e m mp n :=
    (parity_original_historical_ungated_full_box_physical_iff_no_u_cap434_four
      d L U V hU.le hV.le band slot δ e m mp n he.pos
      hmDyad hmpDyad hnHi).mpr
      ⟨v,vp,hm,hmp,hPosN,hv,hvp,hMN,hMpN,hVS,hVPS,he.mul hvOdd,he.mul hvpOdd⟩
  have hK : parityOriginalHistoricalOffdiagK434Four e m mp=k :=
    parity_original_historical_physical_k_eq_quotient434_four e m mp he.pos k hDet
  have hMPK : mp∈parityOriginalHistoricalKPrimeFibre434Four e m K k := by
    unfold parityOriginalHistoricalKPrimeFibre434Four
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hNe.symm,hmpMem⟩,hK⟩
  have hZCan : parityOriginalHistoricalCanonicalZ434Four e m mp n=z := by
    have hh : m*n-1=(4*e)*v := by rw [hMN]; ring_nf; omega
    unfold parityOriginalHistoricalCanonicalZ434Four
      parityOriginalHistoricalCanonicalV434Four
    rw [hh,Nat.mul_div_cancel_left v (by have := he.pos; omega)]
    exact hZ.symm
  have hEvent : (mp,n)∈parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
      d L band slot δ (Nat.ceil (6*U*V)) e m K
      (parityOriginalHistoricalFullNEnvelope434 V) k
      (parityOriginalHistoricalActualZDyadicScale434 z) := by
    unfold parityOriginalHistoricalUngatedActualKZPhysicalEventCarrier434Four
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hMPK,hJ⟩,
       ⟨hSource,by rw [hZCan]; exact hz,by rw [hZCan]⟩⟩
  exact ⟨n,hJ,hEvent,hZCan⟩
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 20000000
/-- FIXING the SOURCE u-capping mismatch: Parity(4.10) requires the
complete physical box u≤ ceil(6UV) for original cofactor K⊂[U,2U),
nonzero ηn on [V/2,3V]. If UV≤C·exp L for ANY fixed C≥1, the
same ORIGINAL shifted tau(u)^3 tau(u+2) moment exponent 256
remains unconditionally valid over this LARGER true source box.

  Σ_{0<u≤ ceil(6UV)} τ(u)^3τ(u+2) ≤ exp(L) L^256.

Proof: native uniform shifted-divisor moment ≤(Y+2)(1+log(Y+2))^255;
Y+2≤(6C+3)exp L, log(Y+2)≤log(6C+3)+L,
and the extra FIXED factor (6C+3)*2^255 is absorbed by one
more power of L eventually. The large-L threshold depends on C,
not the target Fourier precision, the physical cells or K0.

No change to signs, actual B509 residual, fine alpha, or n/u
finite SOURCE support; only a positive divisor moment is bounded.
This theorem is the mathematical prerequisite to using a SOURCE-
correct cap in the ungated positive Cauchy diagonal. -/
theorem parity_eventually_original_historical_box_shift_two_tau_cube_moment434_four
    (C : ℝ) (hC : 1≤C) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (U V : ℝ), 0≤U → 0≤V → U*V≤C*Real.exp L →
      (∑u∈Finset.Ioc 0 (Nat.ceil (6*U*V)),
        (u.divisors.card:ℝ)^3*((4*u+1).divisors.card:ℝ)) ≤
      Real.exp L*L^256 := by
  let B : ℝ := 24*C+5
  have hB : 0<B := by dsimp [B]; linarith
  let threshold : ℝ := B*((2:ℝ)^255)+B+2
  filter_upwards [eventually_ge_atTop threshold] with L hLarge
  have hL : 1≤L := by dsimp [threshold,B] at hLarge; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) 255]
  refine ⟨hL,?_⟩
  intro U V hU hV hUV
  let Y : ℕ := Nat.ceil (6*U*V)
  have hExp : 0<Real.exp L := Real.exp_pos _
  have hExpOne : (1:ℝ)≤Real.exp L := by
    have hh := Real.add_one_le_exp L
    linarith
  have hY : ((4*Y+1:ℕ):ℝ)≤B*Real.exp L := by
    have hNonneg : 0≤6*U*V := by positivity
    have hCeil : (Y:ℝ)<6*U*V+1 := Nat.ceil_lt_add_one hNonneg
    dsimp [B]
    push_cast
    nlinarith [hCeil,hUV,hExpOne]
  have hYPos : (0:ℝ)<((4*Y+1:ℕ):ℝ) := by exact_mod_cast (show 0<4*Y+1 by omega)
  have hYOne : (1:ℝ)≤((4*Y+1:ℕ):ℝ) := by exact_mod_cast (show 1≤4*Y+1 by omega)
  have hLog : Real.log ((4*Y+1:ℕ):ℝ)≤Real.log B+L := by
    have hh := Real.log_le_log hYPos hY
    rw [Real.log_mul hB.ne' (Real.exp_ne_zero L),Real.log_exp] at hh
    exact hh
  have hLogB : Real.log B≤B-1 := Real.log_le_sub_one_of_pos hB
  have hLBound : B≤L := by
    dsimp [threshold] at hLarge
    nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) 255]
  have hLogBound : 1+Real.log ((4*Y+1:ℕ):ℝ)≤2*L := by linarith
  have hBase : 0≤1+Real.log ((4*Y+1:ℕ):ℝ) := by
    have hh := Real.log_nonneg hYOne
    linarith
  have hCFull : B*((2:ℝ)^255)≤L := by
    dsimp [threshold] at hLarge
    linarith [hB]
  have hMoment := parity_original_shift_two_tau_cube_times_shift_tau_moment434_four Y
  change (∑u∈Finset.Ioc 0 Y,
      (u.divisors.card:ℝ)^3*((4*u+1).divisors.card:ℝ)) ≤
      Real.exp L*L^256
  calc
    _ ≤ ((4*Y+1:ℕ):ℝ)*(1+Real.log ((4*Y+1:ℕ):ℝ))^255 := hMoment
    _ ≤ (B*Real.exp L)*(2*L)^255 :=
      mul_le_mul hY (pow_le_pow_left₀ hBase hLogBound 255)
        (pow_nonneg (by positivity) _) (by positivity)
    _ = (B*(2:ℝ)^255)*(Real.exp L*L^255) := by rw [mul_pow]; ring
    _ ≤ L*(Real.exp L*L^255) :=
      mul_le_mul_of_nonneg_right hCFull (mul_nonneg hExp.le (pow_nonneg (by linarith : (0:ℝ)≤L) 255))
    _ = Real.exp L*L^256 := by ring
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
set_option maxHeartbeats 27000000
/-- Genuine Parity(4.10)--(4.11) original UNGATED B509/Cauchy
unweighted diagonal, enlarged to the mathematically COMPLETE
u≤Ybox=ceil(6UV) source after selected-Q e positive-square
extension. Original H0 reserved prime, W1, signed ε and α are
unchanged; no old artificial u≤floor(2exp L) restriction.

For ANY fixed Cbox≥1, for UV≤Cbox exp(L), the diagonal still has
the ORIGINAL unconditional exponent

  D_full_ungated(Ybox) ≤ Acoef² exp(L) L^(2*C_W1+256).

This follows from the newly proved SOURCE-correct extended shifted
τ(u)^3τ(u+2) moment at Ybox and genuine original all-e intrinsic
H0 pointwise norm. The threshold may depend on fixed Cbox, not
on U,V, the true e/m/n source, or the desired Fourier precision.
The signed low-frequency Parity4.17 saving remains OPEN. -/
theorem parity_eventually_original_historical_ungated_box_diagonal_polylog434_four
    (Cbox : ℝ) (hCbox : 1≤Cbox) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧
      ∀ (U V : ℝ), 0≤U → 0≤V → U*V≤Cbox*Real.exp L →
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → ℝ)
        (rho : ℝ) (K Eenv Nenv : Finset ℕ) (α : ℕ → ℂ)
        (signed : Bool) (Acoef : ℝ),
      0≤Acoef → (∀m∈K,‖α m‖≤Acoef) →
      parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
        (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho
        K Eenv Nenv α signed (Nat.ceil (6*U*V)) ≤
        Acoef^2*Real.exp L*
          L^(2*parityOriginalW1PolylogExponent434+256) := by
  filter_upwards [parity_eventually_original_historical_ungated_fixed_e_u_norm_le_tau434,
    parity_eventually_original_historical_box_shift_two_tau_cube_moment434_four Cbox hCbox]
    with L hPhys hMoment
  refine ⟨hMoment.1,?_⟩
  intro U V hU hV hUV band slot δ ξ rho K Eenv Nenv α signed Acoef hAcoef hα
  let Y := Nat.ceil (6*U*V)
  let C : ℝ := L^parityOriginalW1PolylogExponent434
  have hLp : 0<L := by linarith [hMoment.1]
  have hC : 0≤C := Real.rpow_nonneg hLp.le _
  have hFixed (e u : ℕ) (hu : 0<u) (he : 0<e) :
      ‖parityOriginalHistoricalUngatedFixedEU434
        (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho signed e u‖ ≤
        C*(u.divisors.card:ℝ) := by
    simpa only [parityOriginalHistoricalUngatedFixedEU434,C] using
      (hPhys.2 band slot δ ξ rho signed e u he hu)
  have hFinite := parity_original_historical_ungated_extended_diagonal_finite_tau_moment434_four
    (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho
    K Eenv Nenv α signed Y
    Acoef C hAcoef hC hα hFixed
  have hMomentBox := hMoment.2 U V hU hV hUV
  change parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
      (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho
      K Eenv Nenv α signed Y ≤
    Acoef^2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+256)
  calc
    _ ≤ Acoef^2*C^2*(∑u∈Finset.Ioc 0 Y,
      (u.divisors.card:ℝ)^3*((4*u+1).divisors.card:ℝ)) := hFinite
    _ ≤ Acoef^2*C^2*(Real.exp L*L^256) :=
      mul_le_mul_of_nonneg_left hMomentBox (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = Acoef^2*Real.exp L*L^(2*parityOriginalW1PolylogExponent434+256) := by
      have hPower : C^2*L^256 = L^(2*parityOriginalW1PolylogExponent434+256) := by
        dsimp [C]
        simp only [pow_two,←Real.rpow_add hLp]
        rw [←Real.rpow_natCast L 256]
        rw [←Real.rpow_add hLp]
        congr 1
        ring
      rw [←hPower]
      ring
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
set_option maxHeartbeats 27000000
/-- The TRUE corrected original full all-odd-e,n majorant
diagonal with η_e,L(e/E)η_n(n/V) and natural a_v(u/e)
over Ybox=ceil(6UV) has the SAME formerly established fixed
logarithmic loss +88:

 D_ungated_eta(Ybox) ≤ 2 Acoef² exp(L) L^(2CW1+344).

Unlike the previous rev64 proof at artificially capped Y0,
this now contains every physical pair under the true [U,2U),
η_n supported (V/2,3V) rectangle. Positive-square enlargement
from original selected-Q e remains legal. The original signed
Cauchy TypeII reduction with this new Y still needs a native
source-to-model input identity; not claimed automatically. -/
theorem parity_eventually_original_historical_ungated_box_weighted_diagonal_polylog434_four
    (Cbox : ℝ) (hCbox : 1≤Cbox) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧ 8≤L ∧
      ∀ (hLw : 8≤L) (U V E : ℝ),
      0≤U → 0≤V → U*V≤Cbox*Real.exp L →
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → ℝ)
        (rho : ℝ) (K : Finset ℕ) (α : ℕ → ℂ)
        (signed : Bool) (Acoef : ℝ),
      0≤Acoef → (∀m∈K,‖α m‖≤Acoef) →
      parityOriginalHistoricalUngatedWeightedExtendedDiagonal434Four
        (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho
        K (parityOriginalHistoricalFullOddEEnvelope434 E)
          (parityOriginalHistoricalFullNEnvelope434 V)
          α signed (Nat.ceil (6*U*V))
          (parityOriginalHistoricalDyadicEtaWeight434 L E V hLw) ≤
      2*Acoef^2*Real.exp L*
        L^(2*parityOriginalW1PolylogExponent434+344) := by
  filter_upwards [parity_eventually_original_historical_ungated_box_diagonal_polylog434_four Cbox hCbox,
    eventually_ge_atTop (8:ℝ)] with L hDiag hLw
  refine ⟨hDiag.1,hLw,?_⟩
  intro hL U V E hU hV hUV band slot δ ξ rho K α signed Acoef hA hα
  let Y := Nat.ceil (6*U*V)
  have hLp : 0<L := by linarith
  let D := parityOriginalHistoricalUngatedExtendedUnweightedDiagonal434Four
      (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho K
      (parityOriginalHistoricalFullOddEEnvelope434 E)
      (parityOriginalHistoricalFullNEnvelope434 V) α signed Y
  have hBound := parity_original_historical_ungated_extended_diagonal_weight_le434_four
      (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho K
      (parityOriginalHistoricalFullOddEEnvelope434 E)
      (parityOriginalHistoricalFullNEnvelope434 V) α signed Y
      (parityOriginalHistoricalDyadicEtaWeight434 L E V hL) (2*L^(88:ℝ))
      (by intro e he n hn; exact (parity_original_historical_dyadic_eta_weight_polylog434 L E V hL e n).2)
  have hD := hDiag.2 U V hU hV hUV band slot δ ξ rho K
    (parityOriginalHistoricalFullOddEEnvelope434 E)
    (parityOriginalHistoricalFullNEnvelope434 V)
    α signed Acoef hA hα
  have hC : 0≤2*L^(88:ℝ) := by positivity
  have hMultiply := mul_le_mul_of_nonneg_left hD hC
  have hPower : L^(88:ℝ)*L^(2*parityOriginalW1PolylogExponent434+256)=
      L^(2*parityOriginalW1PolylogExponent434+344) := by
    rw [←Real.rpow_add hLp]
    congr 1
    ring
  calc
    _ ≤ (2*L^(88:ℝ))*D := hBound
    _ ≤ (2*L^(88:ℝ)) * (Acoef^2*Real.exp L*
       L^(2*parityOriginalW1PolylogExponent434+256)) := hMultiply
    _ = 2*Acoef^2*Real.exp L*
       L^(2*parityOriginalW1PolylogExponent434+344) := by
         rw [←hPower]
         ring
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 26000000
/-- **SOURCE-CORRECTED ORIGINAL PARITY (4.10) PRECURSOR AT ITS
FULL PHYSICAL U-WINDOW**: the selected-Q e source is bounded by
its exact positive Cauchy mass times the original diagonal and
one true all-odd-e, all-n natural UNGATED B509 signed offdiagonal,

  |A_source(Ybox)|² ≤ (Σ selected-Q e,n |a_e β_n|²) ×
    [2 Acoef² exp L L^(2CW1+344) + ||OD_ungated(Ybox)||],

where Ybox=ceil(6UV), U V ≤ Cbox exp L for fixed Cbox≥1,
m∈[U,2U), n∈[V,2V] and η_n supports n<3V. This fixes the
artificial earlier cutoff Y0=floor(2exp L) without any loss of
logarithmic exponent in the genuine POSITIVE diagonal.

All selected-Q Pfree e source-to-natural a_v(u/e) identities,
actual B509 H0/fine alpha, signed epsilon, m prime roughness,
and the PRE-GRAM positive enlargement remain exact. No spectral
Parity(4.17) cancellation, hard signed subset comparison, final
TypeII4.2 or `Green64.green_64` is asserted. The identification
of the *original paper's B'* with this cap-complete Cauchy
input remains an explicit source-joining condition. -/
theorem parity_eventually_original_ungated_full_box_Cauchy_diag_offdiag434_four
    (Cbox : ℝ) (hCbox : 1≤Cbox) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧ 8≤L ∧
      ∀ (hLw : 8≤L) (U V E : ℝ),
      0<U → 0<V → U*V≤Cbox*Real.exp L → 0<E →
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → ℝ)
        (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (signed : Bool) (Acoef : ℝ),
      (∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
      (∀n∈J,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) →
      0≤Acoef → (∀m∈K,‖α m‖≤Acoef) →
      let Y : ℕ := Nat.ceil (6*U*V)
      let Efull := parityOriginalHistoricalFullOddEEnvelope434 E
      let Nfull := parityOriginalHistoricalFullNEnvelope434 V
      let w := parityOriginalHistoricalDyadicEtaWeight434 L E V hLw
      let OD := parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
        (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho
        K Efull Nfull α signed Y w
      ‖parityOriginalHistoricalCauchyAtDelta434Four
        (sourceOriginalLiteralDepth 20 L) L E band slot δ ξ rho
        K J α β signed Y‖^2 ≤
      (∑e∈parityOriginalHistoricalCauchyActiveESupport434
        (sourceOriginalLiteralDepth 20 L) L E band slot δ,
        ∑n∈J,‖parityOriginalHistoricalWindowAE434
          (sourceOriginalLiteralDepth 20 L) L E band slot δ ξ rho e*β n‖^2) *
        (2*Acoef^2*Real.exp L*
          L^(2*parityOriginalW1PolylogExponent434+344) +‖OD‖) := by
  filter_upwards [parity_eventually_original_real_410_ungated_full_odd_eta_Cauchy434_four,
    parity_eventually_original_historical_ungated_box_weighted_diagonal_polylog434_four
      Cbox hCbox] with L hCauchy hDiagonal
  refine ⟨hDiagonal.1,hDiagonal.2.1,?_⟩
  intro hLw U V E hU hV hUV hE band slot δ ξ rho K J α β signed Acoef
    hDyad hNRange hAcoef hα
  dsimp only
  let Y : ℕ := Nat.ceil (6*U*V)
  let d := sourceOriginalLiteralDepth 20 L
  let Efull := parityOriginalHistoricalFullOddEEnvelope434 E
  let Nfull := parityOriginalHistoricalFullNEnvelope434 V
  let w := parityOriginalHistoricalDyadicEtaWeight434 L E V hLw
  let OD := parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
    d L band slot δ ξ rho K Efull Nfull α signed Y w
  let Diag := parityOriginalHistoricalUngatedWeightedExtendedDiagonal434Four
    d L band slot δ ξ rho K Efull Nfull α signed Y w
  let Sq := parityOriginalHistoricalUngatedWeightedExtendedSquare434Four
    d L band slot δ ξ rho K Efull Nfull α signed Y w
  let Mass : ℝ := ∑e∈parityOriginalHistoricalCauchyActiveESupport434
    d L E band slot δ,
    ∑n∈J,‖parityOriginalHistoricalWindowAE434
      d L E band slot δ ξ rho e*β n‖^2
  let B : ℝ := 2*Acoef^2*Real.exp L*
      L^(2*parityOriginalW1PolylogExponent434+344)
  have hOld :
      ‖parityOriginalHistoricalCauchyAtDelta434Four d L E band slot δ ξ rho
        K J α β signed Y‖^2 ≤ Mass*Sq :=
    hCauchy.2 hLw band slot δ ξ E V rho K J α β signed Y
      hE hV hNRange
  have hGram : ((Sq:ℝ):ℂ) = ((Diag:ℝ):ℂ)+OD :=
    parity_original_historical_ungated_weighted_extended_square_diag_offdiag434_four
      d L band slot δ ξ rho K Efull Nfull α signed Y w
  have hDiag : Diag ≤ B :=
    hDiagonal.2.2 hLw U V E hU.le hV.le hUV band slot δ ξ rho K
      α signed Acoef hAcoef hα
  have hMass : 0≤Mass := by
    dsimp [Mass]
    apply Finset.sum_nonneg
    intro e he
    apply Finset.sum_nonneg
    intro n hn
    exact sq_nonneg _
  exact parity_original_physical_cauchy_gram_diagonal_and_offdiag_le434
    _ Mass Sq Diag B OD hMass hOld hGram hDiag
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 24000000
/-- Any true ORIGINAL h=-2 source u with u+2=m*n is ≤ m*n.
Therefore the finite physical singleton-u carrier has the SAME
set of terms for EVERY outer cutoff Y≥m*n, as for its canonical
mathematically unlimited cap m*n. This is an exact equality of
source finite sets (not a comparison of complex signed sums). -/
theorem parity_original_historical_fixed_mn_source_unchanged_above_product434_four
    (Y m n : ℕ) (hY : m*n≤Y) :
    parityOriginalHistoricalFixedMNUSupport434Four Y m n =
      parityOriginalHistoricalFixedMNUSupport434Four (m*n) m n := by
  ext u
  simp only [parityOriginalHistoricalFixedMNUSupport434Four,
    Finset.mem_filter,Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hu0,huY⟩,hm,hn,hmn,hodd⟩
    exact ⟨⟨hu0,by omega⟩,hm,hn,hmn,hodd⟩
  · rintro ⟨⟨hu0,hum⟩,hm,hn,hmn,hodd⟩
    exact ⟨⟨hu0,hum.trans hY⟩,hm,hn,hmn,hodd⟩
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 24000000
/-- Natural ORIGINAL Parity(4.7) a_v((mn−2)/e) physical Cauchy
coefficient with NO externally chosen sharp u≤Y cutoff.
Using Y=m*n only enumerates the unique positive arithmetic
u satisfying m*n=u+2. It is not an analytic window parameter.
This is valid for source odd or even e and keeps full B509 H0,
W1 and signed ε with exact inherited prime-power multiplicities. -/
def parityOriginalHistoricalUngatedCauchyPhysicalNoUCap434Four
    (d : ℕ) (L : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (e n m : ℕ) : ℂ :=
  parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
    d L band slot δ ξ rho signed (m*n) e n m
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 24000000
/-- On every TRUE physical post-Cauchy box m≤2U, n≤3V,
the natural B509 SOURCE coefficient at the large containing
Ybox equals literally the cap-FREE Parity(4.7) one. This is exact
for COMPLEX values; no signed subset positivity assumption,
no smooth majorant error, no restriction on e and no extra
factor |K|. -/
theorem parity_original_historical_ungated_Cauchy_physical_box_eq_no_u_cap434_four
    (d : ℕ) (L U V : ℝ) (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (signed : Bool) (e n m : ℕ)
    (hm : (m:ℝ)≤2*U) (hn : (n:ℝ)≤3*V) :
    parityOriginalHistoricalUngatedCauchyPhysicalAtENM434Four
      d L band slot δ ξ rho signed (Nat.ceil (6*U*V)) e n m =
    parityOriginalHistoricalUngatedCauchyPhysicalNoUCap434Four
      d L band slot δ ξ rho signed e n m := by
  rw [parity_original_historical_ungated_Cauchy_ENM_eq_fixed_EU434_four]
  unfold parityOriginalHistoricalUngatedCauchyPhysicalNoUCap434Four
  rw [parity_original_historical_ungated_Cauchy_ENM_eq_fixed_EU434_four]
  rw [parity_original_historical_fixed_mn_source_unchanged_above_product434_four
    (Nat.ceil (6*U*V)) m n
    (parity_original_historical_full_mn_box_product_cap434
      U V hU hV m n hm hn)]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 24000000
/-- CAP-FREE ORIGINAL Parity(4.7) selected-e input B' after its
smooth allocation/Fourier separation. There is NO artificial
u≤floor(2exp L) cutoff: each singleton u is exactly m*n−2.
The original selected-Q e outer coefficient and β_n are kept
unaltered, and the natural H0 a_v(u/e) is used inside.
This is the appropriate physical source formula for Parity(4.10).
Identification to the original pre-allocation bilinear remains
the independent earlier source-joining obligation. -/
def parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
    (d : ℕ) (L E : ℝ) (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool) : ℂ :=
  ∑e∈parityOriginalHistoricalCauchyActiveESupport434 d L E band slot δ,
    ∑n∈J,
      (parityOriginalHistoricalWindowAE434 d L E band slot δ ξ rho e*β n)*
      (∑m∈K,α m*parityOriginalHistoricalUngatedCauchyPhysicalNoUCap434Four
        d L band slot δ ξ rho signed e n m)
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 24000000
/-- The PRE-GRAM source Cauchy with the honest containing
Ybox=ceil(6UV) agrees EXACTLY with the CAP-FREE original
Parity(4.7) natural a_v((mn-2)/e) coefficient B' on every original
cofactor K and n-dyad J inside m≤2U,n≤3V, even with signed
ε and complex original allocation phases. No extra error term.
It is the missing SOURCE-model identification at the enlarged
Ybox, not a claim that prior Y0=2x is sufficient. -/
theorem parity_original_historical_ungated_selected_Cauchy_box_eq_no_u_cap434_four
    (d : ℕ) (L E U V : ℝ) (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool)
    (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V) :
    parityOriginalHistoricalUngatedCauchyAtDelta434Four
      d L E band slot δ ξ rho K J α β signed (Nat.ceil (6*U*V)) =
    parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
      d L E band slot δ ξ rho K J α β signed := by
  unfold parityOriginalHistoricalUngatedCauchyAtDelta434Four
    parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [parity_original_historical_ungated_Cauchy_physical_box_eq_no_u_cap434_four
    d L U V hU hV band slot δ ξ rho signed e n m (hK m hm) (hJ n hn)]
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
set_option autoImplicit false
set_option maxHeartbeats 24000000
/-- The earlier allocated-Q original historical Cauchy coefficient
is ALSO EXACTLY the new cap-free Parity(4.7) source if e on the
selected Q carrier is P-prime-free. This is proved before Gram
and before extending e to all odd rows. It is NOT a signed
subset comparison of B633 correlations. -/
theorem parity_original_historical_selected_Q_Cauchy_box_eq_no_u_cap434_four
    (d : ℕ) (L E U V : ℝ) (hL : 0<L) (hU : 0≤U) (hV : 0≤V)
    (band : Fin (d+1)) (slot : Fin 20)
    (δ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → Bool)
    (ξ : Fin (sourceOrderedLabels 20
      (sourceActualSortedScales 20 d L) band slot).length → ℝ)
    (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
    (signed : Bool)
    (hSelected : ∀e∈parityOriginalHistoricalCauchyActiveESupport434
      d L E band slot δ,0<e)
    (hC : parityOriginalOddCarrier434Four d L)
    (hK : ∀m∈K,(m:ℝ)≤2*U)
    (hJ : ∀n∈J,(n:ℝ)≤3*V) :
    parityOriginalHistoricalCauchyAtDelta434Four
      d L E band slot δ ξ rho K J α β signed (Nat.ceil (6*U*V)) =
    parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
      d L E band slot δ ξ rho K J α β signed := by
  calc
    _ = parityOriginalHistoricalUngatedCauchyAtDelta434Four
      d L E band slot δ ξ rho K J α β signed (Nat.ceil (6*U*V)) :=
        parity_original_historical_selected_Cauchy_eq_ungated434_four
          d L E hL band slot δ ξ rho K J α β signed
          (Nat.ceil (6*U*V)) hSelected hC
    _ = _ := parity_original_historical_ungated_selected_Cauchy_box_eq_no_u_cap434_four
      d L E U V hU hV band slot δ ξ rho K J α β signed hK hJ
end Green64Analytic.Parity
end
end

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 28000000
/-- FULL SOURCE-CORRECT ORIGINAL PARITY (4.7)--(4.13) CAUCHY
PRECURSOR FOR THE ACTUAL **CAP-FREE** NATURAL a_v((mn−2)/e)
POST-ALLOCATION B' COEFFICIENT, not for the earlier artificial
Y0=floor(2exp L) Cauchy input:

 ‖B'_no_u_cap‖² ≤ (Σ source selected-Q e,n |a_e β_n|²) ×
  [2 Acoef² exp L L^(2CW1+344) + ‖OD_full_ungated(Ybox)‖]

with Ybox=ceil(6UV), UV≤Cbox exp L fixed Cbox≥1,
K⊆[U,2U), J⊆[V,2V]. The equality from cap-free selected-Q
B' to source Ybox is PROVED pointwise before Cauchy, so the
full positive diagonal with Ybox is mathematically legitimate.
The original h=-2 B509 Q/P/H0 signed epsilon, all original
factorials, real original ψ/fine α, repeated prime factors and
a_e exterior selected-Q source are intact. No cancellation from
Parity(4.17) is assumed or claimed here. -/
theorem parity_eventually_original_capfree_Bprime_Cauchy_box_precursor434_four
    (Cbox : ℝ) (hCbox : 1≤Cbox) :
    ∀ᶠ L : ℝ in atTop, 1≤L ∧ 8≤L ∧
      ∀ (hLw : 8≤L) (U V E : ℝ),
      0<U → 0<V → U*V≤Cbox*Real.exp L → 0<E →
      ∀ (band : Fin (sourceOriginalLiteralDepth 20 L+1)) (slot : Fin 20)
        (δ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → Bool)
        (ξ : Fin (sourceOrderedLabels 20
          (sourceActualSortedScales 20 (sourceOriginalLiteralDepth 20 L) L)
          band slot).length → ℝ)
        (rho : ℝ) (K J : Finset ℕ) (α β : ℕ → ℂ)
        (signed : Bool) (Acoef : ℝ),
      (∀m∈K,U≤(m:ℝ) ∧ (m:ℝ)<2*U) →
      (∀n∈J,V≤(n:ℝ) ∧ (n:ℝ)≤2*V) →
      0≤Acoef → (∀m∈K,‖α m‖≤Acoef) →
      let Y : ℕ := Nat.ceil (6*U*V)
      let Efull := parityOriginalHistoricalFullOddEEnvelope434 E
      let Nfull := parityOriginalHistoricalFullNEnvelope434 V
      let w := parityOriginalHistoricalDyadicEtaWeight434 L E V hLw
      let OD := parityOriginalHistoricalUngatedWeightedExtendedOffdiag434Four
        (sourceOriginalLiteralDepth 20 L) L band slot δ ξ rho
        K Efull Nfull α signed Y w
      ‖parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
        (sourceOriginalLiteralDepth 20 L) L E band slot δ ξ rho
        K J α β signed‖^2 ≤
      (∑e∈parityOriginalHistoricalCauchyActiveESupport434
        (sourceOriginalLiteralDepth 20 L) L E band slot δ,
        ∑n∈J,‖parityOriginalHistoricalWindowAE434
          (sourceOriginalLiteralDepth 20 L) L E band slot δ ξ rho e*β n‖^2) *
        (2*Acoef^2*Real.exp L*
          L^(2*parityOriginalW1PolylogExponent434+344) +‖OD‖) := by
  filter_upwards [parity_eventually_original_ungated_full_box_Cauchy_diag_offdiag434_four
      Cbox hCbox,parity_eventually_original_cartesian_selected_e_odd_unit434,
      parity_eventually_odd_carrier434_four]
    with L hPrec hOdd hC
  refine ⟨hPrec.1,hPrec.2.1,?_⟩
  intro hLw U V E hU hV hUV hE band slot δ ξ rho K J α β signed Acoef
    hK hJ hA hα
  dsimp only
  let d := sourceOriginalLiteralDepth 20 L
  let Y : ℕ := Nat.ceil (6*U*V)
  have hSource :
      parityOriginalHistoricalCauchyAtDelta434Four
        d L E band slot δ ξ rho K J α β signed Y =
      parityOriginalHistoricalUngatedCauchyAtDeltaNoUCap434Four
        d L E band slot δ ξ rho K J α β signed := by
    refine parity_original_historical_selected_Q_Cauchy_box_eq_no_u_cap434_four
      d L E U V (by linarith [hPrec.1] : 0<L) hU.le hV.le
      band slot δ ξ rho K J α β signed ?_ hC ?_ ?_
    · intro e he
      exact ((hOdd.2 band slot δ e (Finset.mem_filter.mp he).1).1).pos
    · intro m hm
      exact (hK m hm).2.le
    · intro n hn
      linarith [(hJ n hn).2]
  have hBound := hPrec.2.2 hLw U V E hU hV hUV hE band slot δ ξ rho K J
    α β signed Acoef hK hJ hA hα
  dsimp only at hBound
  rw [hSource] at hBound
  exact hBound
end Green64Analytic.Parity
end
end
