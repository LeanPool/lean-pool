/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Basic

/-!
# Singleton convention

Adapted from TensorPrice/Labels, colocation and empty sites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice

open scoped Classical in
lemma res_lone {K S : Type} [Field K] [Subsingleton S]
    {x : Obj K S} (hx : x ≠ 0) (y : Obj K S) :
    x.Res y := by
  obtain ⟨r,rfl⟩ := y.exists_rep
  rcases isEmpty_or_nonempty S with _ | ⟨⟨a⟩⟩
  · by_cases hz : r.obj = 0
    · rw [hz]; exact .zero x
    obtain ⟨i,_⟩ := r.exists_ne hz
    exact .pure hx ((r.lay.pure_const (r.val i)).congr (fun _ =>
      congrArg r.val (r.lay.separate (by simp))))
  · have h : r.lay.At a r.val :=
      fun _ _ e => congrArg r.val (r.lay.separate (fun b => Subsingleton.elim a b ▸ e))
    exact .pure hx h.pure

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
