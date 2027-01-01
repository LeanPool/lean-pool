/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Current
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Cue

/-! # Product entropy of labels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

namespace Production
variable (P : Production) {R S : P.Shape} (x : P.Ore R) (y : P.Ore S)

lemma prod_ent {A : Type} (f : R.Label → S.Label → A) :
    (P.floor (x.prod y)).ent (fun a =>
      f (fun i => (P.call (x.prod y) a i).1) (fun i => (P.call (x.prod y) a i).2)) =
      ((P.floor x).prod (P.floor y)).ent (fun a => f (P.call x a.1) (P.call y a.2)) := by
  -- Reindex as in Gate/Cash/Direct, Cast.raw_prod.
  let e : (P.floor (x.prod y)).Ω ≃ (P.floor x).Ω × (P.floor y).Ω :=
    Equiv.sumPiEquivProdPi
      (fun i => ((P.floor (x.prod y)).desk i).1)
  have : Flow.Laws P.script.P.flow := DeskTheory.Proof.Kit.flow_laws P.script.kit
  exact Flow.Laws.reindex (P.floor (x.prod y)) ((P.floor x).prod (P.floor y))
    (.refl _) e (by intro i; cases i <;> rfl) (by intro i; cases i <;> intro <;> rfl)
    none 0 (.exact 1 (fun a => f (P.call x a.1) (P.call y a.2)))

end Production
end OAI.NumberTheory.EllipticRank.Casting
