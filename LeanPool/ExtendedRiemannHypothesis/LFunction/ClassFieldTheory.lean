/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.CFT.Spec
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Thesis.LTheory
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.CFT.Reciprocity
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.CFT.Existence
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.CFT.Lower
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Cyclo.Auxiliary
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Prime.Chebotarev

/-!
# Class field theory input

We use the Hecke/Galois character correspondence for subfields of
ℂ, including compatibility at finite primes. We combine the existence
and reciprocity theorems with the bounds on norm indices.
-/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT

/-- Reciprocity and existence for Hecke and Galois characters. -/
public theorem OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory : CFT.Full := by
  let reciprocity := Reciprocity.assemblyStep
  let existence := Existence.assemblyStep reciprocity WeakExistence.assemblyStep
  exact CFT.Full.assemblyStep reciprocity existence
