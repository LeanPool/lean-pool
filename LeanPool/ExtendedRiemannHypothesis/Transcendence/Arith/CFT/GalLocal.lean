/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Local.Pointed
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.CFT.Char

/-!
# Finite places and Galois characters
Shared definitions with Gross. Frobenius existence and independence results elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT.Char

open scoped Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K) (v : FinPlace K)

open Classical in
/-- Unramified at v. -/
def IsUnramified : Prop :=
  inertiaGroup v ≤ χ.ker

open Classical in
/-- Split (locally trivial) at v. -/
def Split : Prop :=
  decompGroup v ≤ χ.ker

open Classical in
/-- Value on arithmetic Frobenius if unramified, else zero. -/
def atPrime : qbar :=
  if χ.IsUnramified v then χ (arithFrob v) else 0

open Classical in
@[simp] theorem atPrime_ne_zero_iff : χ.atPrime v ≠ 0 ↔ χ.IsUnramified v := by
  simp [atPrime]

variable {χ v}

open Classical in
theorem Split.isUnramified (h : χ.Split v) : χ.IsUnramified v :=
  (inertiaAt_le_decompAt K _).trans h

open Classical in
theorem Split.atPrime_eq_one (h : χ.Split v) : χ.atPrime v = 1 := by
  rw [atPrime, ite_eq_left h.isUnramified]
  exact h (arithFrobAt_mem_decompAt K _)

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
