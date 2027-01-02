/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Harvest
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WAPI
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Carrying tags along maps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Desk

open Spectrum
open scoped NumberField

variable {S : Scene} {K α β : Type} [Field K] [NumberField K] {P : Setup K S}
  {x : Desk P α} {y : Desk P β}

section
variable [IsGalois ℚ K] {f : α → 𝓞 K} {g : β → 𝓞 K}

lemma Tag.carry {b : Band} (h : x.Tag b f) (hc : x.Carries f y g) : y.Tag b g :=
  fun v F j hj => World.TagRules.carries_tag (hc v) (F.slab_cell j)
    ⟨j.a, j.b, subset_rfl⟩ (h v F j hj)

lemma Tagged.carry {e : Entry K} (h : x.Tagged e f) (hc : x.Carries f y g) : y.Tagged e g :=
  fun v F j hj => World.TagRules.carries_tag (hc v) (F.slab_cell j)
    ⟨j.a, j.b, subset_rfl⟩ (h v F j hj)

end

lemma SubTagged.carry {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {ι : L →+* K} {e : Entry L} {f : α → 𝓞 L} {g : β → 𝓞 L}
    (h : x.SubTagged ι e f) (hc : x.Carries f y g) : y.SubTagged ι e g :=
  fun v F j hj => World.TagRules.carries_tag (hc v) (F.slab_cell j)
    ⟨j.a, j.b, subset_rfl⟩ (h v F j hj)

end OAI.NumberTheory.RankCircuits.DeskTheory.Desk
