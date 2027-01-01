/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.ArcFrame

/-! # Scripts and verses of books -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Arc

open NSA Growth ScaleSeq EC Igneous

open Pattern Square
variable {E : Env} {A I : Obj.{0}}

/-- The scripts: internal maps from `A` to arc inks over `I`. -/
abbrev Script (E : Env) (A I : Obj.{0}) := A ⟶ᵢ ArcInk E I

/-- The book of verses: the utterance of `x` along the script `c` at each index. -/
@[internal] def verses (x : Book E I) (c : Script E A I) : Book E A :=
  opack fun i => utter x (c i)

/-- The derivative family. -/
@[internal] def skim {m : ℕˢ} (x : Book E I) (c : Script E A I)
    (s : IPred I) (p : Tab I m) (i : I) : Book E A :=
  opack fun j => delta x s p i (c j)

lemma verses_apply (x : Book E I) (c : Script E A I) (j) :
    verses x c j = utter x (c j) := by standardize; rfl

lemma skim_apply {m} (x : Book E I) (c : Script E A I)
    (s) (p : Tab I m) (i j) :
    skim x c s p i j = delta x s p i (c j) := by standardize; rfl

lemma cheap_verses {x : Book E I} {c : Script E A I}
    (sx : CheapBook x) (sc : ∀ j, SoftInk (c j)) (si : alto.Small I) :
    CheapBook (verses x c) :=
  fun j => by rw [verses_apply]; exact soft_utter si sx (sc j)

lemma dyed_verses [HFinite I] (x : Book E I) (c : Script E A I)
    {m} (p : Tab I m) (j) :
    Dyed (tileColor E) (verses (mix x IPred.emptyP p) c j) := by
  rw [verses_apply]
  exact dyed_utter _ (fun i => by rw [mix_apply,ite_eq_right (by simp)]; exact dyed_tick _ _)

end OAI.NumberTheory.RankCircuits.Harp.Arc
