/-
The original Picard scheme branch uses precisely the already-verified native
place, divisor, order, and Pic0 definitions. The following aliases change only
Lean name resolution. No new place or Picard-group carrier is introduced.
-/
module
public import LPS1988.OriginalProof.Section2.AlgebraicCurvePicard
public import LPS1988.OriginalProof.Section2.AlgebraicCurveStructure
public import LPS1988.OriginalProof.Section2.RationalFunctionPlaces
public import LPS1988.OriginalProof.Vendor.PicardScheme.P2M.Util
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.TypeStar
@[expose] public section
p2m_native_aliases

-- These are reflexivity checks of the actual carriers, not supplied assumptions.
example (K F : Type*) [Field K] [Field F] [Algebra K F] :
    AlgebraicCurve.Place K F =
      LPS1988.OriginalProof.Section2.AlgebraicCurve.Place K F := rfl
example (K F : Type*) [Field K] [Field F] [Algebra K F] :
    AlgebraicCurve.Pic0 K F =
      LPS1988.OriginalProof.Section2.AlgebraicCurve.Pic0 K F := rfl
