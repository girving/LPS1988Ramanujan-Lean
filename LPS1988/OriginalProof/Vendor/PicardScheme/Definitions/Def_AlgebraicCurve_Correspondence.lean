/-
Expose the native curve correspondence and restriction along field maps
under their original names, using the same places and degree-zero divisors.
-/
module
public import LPS1988.OriginalProof.Section2.AlgebraicCurveCorrespondence
public import LPS1988.OriginalProof.Vendor.PicardScheme.NativeCore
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

@[expose] public section
p2m_native_aliases
