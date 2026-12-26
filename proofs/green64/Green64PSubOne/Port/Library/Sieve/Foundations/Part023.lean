module

public import Green64.Library.Sieve.Foundations.Part023
public import Green64PSubOne.Port.Library.Sieve.Foundations.Part021

@[expose] public section

/-! Port of the shift-dependent declarations of `Green64.Library.Sieve.Foundations.Part023` to the shift 4u+1.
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
set_option maxHeartbeats 24000000
/-- The TRUE logarithmic physical point for one original h=-2
source event (m',n) on its canonical source Z-fibre, at fixed
selected e,m and common genuine source dyadic U,Z. -/
def parityOriginalHistoricalPhysicalFourierEventTriple434Four
    {ι : Type*} (U Z : ℝ) (e m : ℕ)
    (mp n : ι → ℕ) (i : ι) : EuclideanSpace ℝ (Fin 3) :=
  parityOriginalHistoricalRealLogTriple434 U Z m (mp i)
    (parityOriginalHistoricalCanonicalZ434Four e m (mp i) (n i))
end Green64Analytic.Parity
end
end
