module

public import Green64.Library.Sieve.Foundations.Part026
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part025

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part026` to the shift 4u+1.
Generated copy: names carry the suffix `Four` (definitions) or `_four`
(theorems). -/

section
open Filter Real MeasureTheory
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Green64Analytic.Parity
open Green64Analytic.SourceBlockSieve Green64Analytic.ShiftTwoTerminal
open Green64Analytic.CorrelationSquare Green64Analytic.CorrelationD
set_option autoImplicit false
set_option maxHeartbeats 19000000
/-- Actual ORIGINAL binary z scale for a real physical (m',n)
Q/P source event, at fixed e,m. -/
def parityOriginalHistoricalPhysicalZScaleOfEvent434Four
    (e m : ℕ) (q : ℕ×ℕ) : ℕ :=
  parityOriginalHistoricalActualZDyadicScale434
    (parityOriginalHistoricalCanonicalZ434Four e m q.1 q.2)
end Green64Analytic.Parity
end
end
