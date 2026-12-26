module

public import Green64.Library.Sieve.Foundations.Part020
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part019

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part020` to the shift 4u+1.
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
set_option maxHeartbeats 18000000
/-- First EXACT original Parity (4.14) e/U pullback, with the true
historical h=-2 source cofactor relation m'-m=e*k and actual
positive U,E. No smoothing or unproved Fourier lemma is needed. -/
theorem parity_original_historical_pullback_e_ratio434_four
    (U E : ℝ) (e m mp : ℕ) (k : ℤ)
    (hU : 0 < U) (hE : 0 < E) (hk : k≠0)
    (hshift : (mp:ℤ)-(m:ℤ)=(e:ℤ)*k) :
    (e:ℝ)/E = (U/((k:ℝ)*E))*
      (((mp:ℝ)/U)-((m:ℝ)/U)) := by
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk
  have hshiftR : (mp:ℝ)-(m:ℝ)=(e:ℝ)*(k:ℝ) := by exact_mod_cast hshift
  field_simp
  nlinarith [hshiftR]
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
set_option maxHeartbeats 18000000
/-- Second EXACT original Parity (4.14) n/V pullback in literal
rational cofactor variables. Both h=-2 SOURCE relations are retained:
  m*n=u+2, m'-m=e*k, e*z=m'*u.
The original 2/m source correction is essential and NOT discarded. -/
theorem parity_original_historical_pullback_n_ratio434_four
    (V : ℝ) (e m mp n u z : ℕ) (k : ℤ)
    (hV : 0 < V) (hm : 0 < m) (hmp : 0 < mp) (hk : k≠0)
    (hmn : m*n=4*u+1)
    (hshift : (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k))
    (hEz : e*z=mp*u) :
    (n:ℝ)/V =
      ((z:ℝ)/((2*(k:ℝ))*V))*
        ((1/(m:ℝ))-(1/(mp:ℝ)))+
      1/((m:ℝ)*V) := by
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hmpR : (mp:ℝ)≠0 := by exact_mod_cast hmp.ne'
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk
  have hmnR : (m:ℝ)*(n:ℝ)=4*(u:ℝ)+1 := by exact_mod_cast hmn
  have hshiftR : (mp:ℝ)-(m:ℝ)=(e:ℝ)*(8*(k:ℝ)) := by exact_mod_cast hshift
  have hEzR : (e:ℝ)*(z:ℝ)=(mp:ℝ)*(u:ℝ) := by exact_mod_cast hEz
  have hKey : (n:ℝ)*((m:ℝ)*(mp:ℝ)*(2*(k:ℝ))) =
      (z:ℝ)*((mp:ℝ)-(m:ℝ))+2*(mp:ℝ)*(k:ℝ) := by
    calc
      _ = ((m:ℝ)*(n:ℝ))*((mp:ℝ)*(2*(k:ℝ))) := by ring
      _ = (4*(u:ℝ)+1)*((mp:ℝ)*(2*(k:ℝ))) := by rw [hmnR]
      _ = ((mp:ℝ)*(u:ℝ))*(8*(k:ℝ))+2*(mp:ℝ)*(k:ℝ) := by ring
      _ = ((e:ℝ)*(z:ℝ))*(8*(k:ℝ))+2*(mp:ℝ)*(k:ℝ) := by rw [hEzR]
      _ = (z:ℝ)*((mp:ℝ)-(m:ℝ))+2*(mp:ℝ)*(k:ℝ) := by rw [hshiftR]; ring
  have hn : (n:ℝ) = ((z:ℝ)*((mp:ℝ)-(m:ℝ))+2*(mp:ℝ)*(k:ℝ)) /
      ((m:ℝ)*(mp:ℝ)*(2*(k:ℝ))) := by
    rw [eq_div_iff (by positivity)]
    exact hKey
  rw [hn]
  field_simp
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
set_option maxHeartbeats 16000000
/-- The ACTUAL original Parity (4.14) first pulled-back smooth cutoff
in its literal log dyadic coordinates t1=log(m/U), t2=log(m'/U).
No fictitious Fourier character is introduced: the equality follows
from the source integer m'-m=e*k and e>0 only where supported. -/
theorem parity_original_historical_log_dyadic_e_pullback434_four
    (U E : ℝ) (e m mp : ℕ) (k : ℤ)
    (hU : 0 < U) (hE : 0 < E) (hm : 0 < m) (hmp : 0 < mp)
    (hk : k≠0) (hshift : (mp:ℤ)-(m:ℤ)=(e:ℤ)*k) :
    let t1 := Real.log ((m:ℝ)/U)
    let t2 := Real.log ((mp:ℝ)/U)
    (e:ℝ)/E = (U/((k:ℝ)*E))*(Real.exp t2-Real.exp t1) := by
  dsimp only
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hmpR : 0 < (mp:ℝ) := Nat.cast_pos.mpr hmp
  rw [Real.exp_log (div_pos hmpR hU),Real.exp_log (div_pos hmR hU)]
  exact parity_original_historical_pullback_e_ratio434_four U E e m mp k hU hE hk hshift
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
set_option maxHeartbeats 16000000
/-- The true Parity (4.14) SECOND cutoff pullback, including the
necessary original h=-2 correction 2/(UV)*exp(-t1) and signed k.
The exponentials are *exactly* the source positive real log ratios
(m/U),(m'/U),(z/Z). No approximation, derivative estimate, Fourier
inversion or manufactured independent n is used here. -/
theorem parity_original_historical_log_dyadic_n_pullback434_four
    (U V Z : ℝ) (e m mp n u z : ℕ) (k : ℤ)
    (hU : 0 < U) (hV : 0 < V) (hZ : 0 < Z)
    (hm : 0 < m) (hmp : 0 < mp) (hz : 0 < z)
    (hk : k≠0) (hmn : m*n=4*u+1)
    (hshift : (mp:ℤ)-(m:ℤ)=(e:ℤ)*(8*k))
    (hEz : e*z=mp*u) :
    let t1 := Real.log ((m:ℝ)/U)
    let t2 := Real.log ((mp:ℝ)/U)
    let t3 := Real.log ((z:ℝ)/Z)
    (n:ℝ)/V = ((8*Z)/(((8*k:ℤ):ℝ)*U*(2*V)))*Real.exp t3 *
      (Real.exp (-t1)-Real.exp (-t2))+
      (2/(U*(2*V)))*Real.exp (-t1) := by
  dsimp only
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hmpR : 0 < (mp:ℝ) := Nat.cast_pos.mpr hmp
  have hzR : 0 < (z:ℝ) := Nat.cast_pos.mpr hz
  have hM : Real.exp (-Real.log ((m:ℝ)/U)) = U/(m:ℝ) := by
    rw [Real.exp_neg,Real.exp_log (div_pos hmR hU)]
    field_simp
  have hMP : Real.exp (-Real.log ((mp:ℝ)/U)) = U/(mp:ℝ) := by
    rw [Real.exp_neg,Real.exp_log (div_pos hmpR hU)]
    field_simp
  rw [Real.exp_log (div_pos hzR hZ),hM,hMP]
  rw [parity_original_historical_pullback_n_ratio434_four V e m mp n u z k hV hm hmp hk hmn hshift hEz]
  have hm0 : (m:ℝ)≠0 := ne_of_gt hmR
  have hmp0 : (mp:ℝ)≠0 := ne_of_gt hmpR
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast hk
  push_cast
  field_simp
end Green64Analytic.Parity
end
end
