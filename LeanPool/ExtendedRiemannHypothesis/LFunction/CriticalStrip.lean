/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Rational
public import LeanPool.ExtendedRiemannHypothesis.LFunction.Uniqueness
import LeanPool.ExtendedRiemannHypothesis.LFunction.Orders
import LeanPool.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import LeanPool.ExtendedRiemannHypothesis.LFunction.Hecke
import LeanPool.ExtendedRiemannHypothesis.LFunction.Artin
import LeanPool.ExtendedRiemannHypothesis.Zeta.Trivial
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Thesis.LTheory
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Artin.AnalyticContinuation

/-!
# Corollary 1.2 from Theorem 1.1
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith

private theorem criticalStrips_of_criticalLine (h : CriticalLine) :
    HeckeCriticalStrip ∧ ArtinCriticalStrip := by
  let := classFieldTheory
  let := Thesis.assemblyStepLTheory.{0}
  let artinTheory := Artin.Euler.theory Thesis.assemblyStepLTheory classFieldTheory.toReciprocity
  have hH : HeckeNonvanishing := by
    refine heckeNonvanishing_of_trivial classFieldTheory artinTheory ?_
    intro F inst s hlo hhi hoff
    have hs : s ≠ 1 := by rintro rfl; exact lt_irrefl _ hhi
    obtain ⟨g, hg₁, hg₂, hg₃, hline⟩ := h F
    have hg : IsContinuation F g := ⟨hg₁, hg₂, hg₃⟩
    rw [← hg.meromorphicZeta_eq_L, Ne, meromorphicZeta_zero_iff hs]
    exact fun hz => hoff (hline s hlo hhi hz)
  exact ⟨heckeCriticalStrip_of_nonvanishing hH,
    artinCriticalStrip_of_nonvanishing artinTheory
      (artinNonvanishing_of_hecke classFieldTheory.toReciprocity artinTheory hH)⟩

public theorem heckeCriticalStrip_of_criticalLine (h : CriticalLine) : HeckeCriticalStrip :=
  (criticalStrips_of_criticalLine h).1

public theorem artinCriticalStrip_of_criticalLine (h : CriticalLine) : ArtinCriticalStrip :=
  (criticalStrips_of_criticalLine h).2

end OAI.NumberTheory.ExtendedRiemannHypothesis
