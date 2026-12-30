/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicCurve_RROpens_exists_effective_sub_add_smul_single_mem_principal.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib.Tactic
public import LPS1988.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_DivisorClassGroup
public import LPS1988.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_Repartitions
public import LPS1988.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_AdelicIndex
public import LPS1988.OriginalProof.Vendor.PicardScheme.P2M.Util
public import LPS1988.OriginalProof.Section2.AlgebraicCurvePicard
public import LPS1988.OriginalProof.Section2.DivisorFunctionSpace
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Std.Internal.Order.Automation

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

namespace P2MW.S_AlgebraicCurve_RROpens_exists_effective_sub_add_smul_single_mem_principal

set_option autoImplicit false

universe u v

open AlgebraicCurve Module

theorem solution {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] (g : ℕ) (Kc : Divisor K F)
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g)
    (P : Place K F) (hP : P.deg = 1) (A : Divisor K F) (hA : Divisor.degree A = 0) :
    ∃ E : Divisor K F, (∀ v, 0 ≤ E v) ∧
      E - (A + (g : ℤ) • Finsupp.single P 1) ∈ Divisor.principal (K := K) (F := F) := by
  set D : Divisor K F := A + (g : ℤ) • Finsupp.single P 1 with hD

  have hdeg : Divisor.degree D = g := by
    rw [hD, map_add, map_zsmul, Divisor.degree_single, hA, hP]
    simp

  have hpos : 0 < finrank K (LSpace D) := by
    have h := hRR D
    rw [hdeg] at h
    have h0 : (0 : ℤ) ≤ (ell (Kc - D) : ℤ) := Int.natCast_nonneg _
    have h1 : (1 : ℤ) ≤ (ell D : ℤ) := by linarith
    have h2 : 1 ≤ ell D := by exact_mod_cast h1
    exact h2

  have hne : LSpace D ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨f, hfD, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hord : ∀ v : Place K F, -D v ≤ v.ord f := (mem_lSpace_iff_ord.mp hfD).resolve_left hf0

  obtain ⟨Df, hDf, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf0
  refine ⟨D + Df, fun v => ?_, ?_⟩
  · rw [Finsupp.add_apply, hDf v]
    linarith [hord v]
  · rw [add_sub_cancel_left]
    exact ⟨f, hf0, hDf⟩

