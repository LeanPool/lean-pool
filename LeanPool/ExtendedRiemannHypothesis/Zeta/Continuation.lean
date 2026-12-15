/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Zeta.Symmetry
import LeanPool.ExtendedRiemannHypothesis.Zeta.Trivial
import LeanPool.ExtendedRiemannHypothesis.Zeta.Reflection
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Thesis.LTheory

/-!
# Dedekind zeta continuation and reflection of strip zeros

Assembly of the trivial-character case from Hecke L-function theory.
-/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- For every number field, the entire pole-removed continuation
exists and its strip zeros are symmetric about the point `1/2`. -/
public theorem existsContinuation : ExistsContinuation := by
  let := Thesis.assemblyStepLTheory.{0}
  intro K _ _
  obtain ⟨g, hg⟩ := exists_of_trivialL K
  refine ⟨g, hg, ?_⟩
  intro s hs hs' hz
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs'
  have h1' : 1 - s ≠ 1 := by simpa using h0
  rw [← meromorphicZeta_zero_iff h1, hg.meromorphicZeta_eq_L] at hz
  rw [← meromorphicZeta_zero_iff h1', hg.meromorphicZeta_eq_L]
  simpa only [inv_one] using hecke_reflect (1 : Hecke K) hs hs' hz

end OAI.NumberTheory.ExtendedRiemannHypothesis
