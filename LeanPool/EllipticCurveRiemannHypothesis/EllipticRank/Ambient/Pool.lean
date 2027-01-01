/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Souvenirs
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Request

/-! # Pool and paint of the high view -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA HX ScaleSeq Growth
open FQ Flux Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape

namespace Playhouse
variable (z : Playhouse)

instance regime : Regime (z.input .high) where
  high := le_rfl
  discount := (z.coin .high).1.ge
  lip_bound := by rw [(z.coin .high).2]; trop
  roll := by
    rw [EjN,← z.bits]
    pstd
    rw [Nat.card_eq_fintype_card]
    exact Inv.Roll.card_dyadic _
  age := by
    change _ ≼ logHorizonCore
    trop [Slack_horizon_gap (i := 680000000) (by decide)]

instance rollSmall : (z.input .high).G.Small (z.input .high).Ω :=
  .of_mod (fin := by pstd; exact inferInstance) (by rw [Regime.roll]; trop)

/-- The pool on the high input whose book is the eligible set, with richness and smallness taken
from `P` and `z.rollSmall`. -/
abbrev pool : Pool (z.input .high) where
  book := ℙᵖ(P.eligible)
  rich := by pstd; exact P.rich
  small := z.rollSmall

/-- The paint of the pool at the mask `k`, with source and trap the pair wire of the high showing
and output the product of two picks at `0`. -/
def paint (k : (z.showing .high).U) :
    z.pool.Paint (@Knobs.prod (z.input .high).knobs (z.rawWire .high) (z.rawWire .high)) where
  src := (z.showing .high).pairWire
  batch := (z.showing .high).note ((z.showing .high).mask k)
  trap := (z.showing .high).pairWire
  out := ((z.showing .high).pick 0).prod ((z.showing .high).pick 0)
  lock := 0
  fine := (z.showing .high).fine_note _
  allowed := by pstd; intro; exact ⟨_,rfl⟩

@[legal] theorem legal_paint : Legal z.paint := by
  unfold paint; legal

theorem read_paint (k) :
    (z.paint k).read (z.fuel .high).toMill = z.pins .high k := by
  let t := z.traceMask .high k
  have e : t.ker (0 : (z.input .high).knobs.Arr _ (z.showing .high).pairWire) = t := by
    ext; simp
  exact congrArg (fun m => m.image (((z.showing .high).pick 0).prod ((z.showing .high).pick 0))) e

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
