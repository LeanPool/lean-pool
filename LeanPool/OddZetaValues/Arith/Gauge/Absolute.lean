/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Adelic.Defs
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Gauge.Defs

/-!
# Gauges over algebraic extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

instance : System (Emb K) K where
  abv := Emb.abv
  IsArch v := v.base = none
  nonarch := Emb.isNonarchimedean
  mean := Emb.mean K
  light := Emb.light

@[simp] theorem abv_emb (v : Emb K) : abv v = v.abv := rfl

@[simp] theorem isArch_emb (v : Emb K) : IsArch v ↔ v.base = none := Iff.rfl

@[simp] theorem arch_emb (v : Emb K) (c : ℝ) : arch v c = v.arch c := by
  simp [arch, Emb.arch]

theorem mean_emb (f : Emb K → ℝ) : mean f = Emb.mean K f := rfl

theorem light_emb (f : Emb K → ℝ) : Light f ↔ Emb.light f := Iff.rfl

end OAI.NumberTheory.Transcendence.Arith.Gauge
