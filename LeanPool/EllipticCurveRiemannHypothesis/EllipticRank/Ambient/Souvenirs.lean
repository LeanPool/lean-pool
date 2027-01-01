/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Showpiece
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Hall

/-! # Trace masks, pins and ears -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA HX Growth ScaleSeq
open scoped OAI.NumberTheory.EllipticRank.FQ

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

/-- Shared mask selectors. -/
structure Souvenirs (z : Playhouse) where
  /-- The embedding of `★(ℝ)` into the carrier `U` of the high-view showing. -/
  cube : ★(ℝ) ⟶ᵢ (z.showing .high).U
  /-- The embedding taking a quote and a high-view raw cart to an element of the showing's `U`. -/
  cart : Quotes ⟶ᵢ (z.raw .high).Cart ⟶ᵢ (z.showing .high).U
  /-- The arrow of high-view input knobs from the showing's pair wire to the quota wires and solo
  wire. -/
  out : (z.input .high).knobs.Arr (z.showing .high).pairWire
    (Knobs.prod (Knobs.pi fun _ : Quota => z.wire .high .solo) (z.wire .high .solo))
  /-- The embedding taking a stamp, a real and a high-view raw branch to the showing's `U`. -/
  card : ★(Stamp) ⟶ᵢ ★(ℝ) ⟶ᵢ (z.raw .high).branch ⟶ᵢ (z.showing .high).U

namespace Playhouse

variable (z : Playhouse) (v : View)

/-- The inscription, by the fuel mill, of the mask `k` of the showing at the view `v`. -/
abbrev traceMask (k : (z.showing v).U) :=
  (z.showing v).inscription (z.fuel v).toMill ((z.showing v).mask k)

/-- The zone of the product of two raw wires obtained as the image of `z.traceMask v k` under the
product of two picks at `0`. -/
abbrev pins (k : (z.showing v).U) :
    (z.gauge v).C.Zone (Knobs.prod (z.rawWire v) (z.rawWire v)) :=
  (z.traceMask v k).image (((z.showing v).pick 0).prod ((z.showing v).pick 0))

/-- The zone of the raw wire obtained as the image of `z.pins v k` under the first projection. -/
abbrev pin (k : (z.showing v).U) : (z.gauge v).C.Zone (z.rawWire v) :=
  (z.pins v k).image (Knobs.fst ..)

/-- The arrow from the big wire to the raw wire evaluating the coordinate `j` of the chorus. -/
abbrev ear (j : Chorus) :
    (z.input v).knobs.Arr (z.wire v .big) (z.rawWire v) :=
  @Knobs.eval (z.input v).knobs Chorus (fun _ => z.rawWire v) j

@[legal] theorem legal_traceMask : Legal (z.traceMask v) := by unfold traceMask; legal
@[legal] theorem legal_pins : Legal (z.pins v) := by unfold pins; legal
@[legal] theorem legal_pin : Legal (z.pin v) := by unfold pin; legal
@[legal] theorem legal_ear : Legal (z.ear v) := by unfold ear; legal

end Playhouse

namespace Showpiece
variable {z : Playhouse} (b : Showpiece z)

/-- Realize a graph by one mask (solo); compatible projection from chorus. -/
structure Imprint (z : Playhouse) (v : View) (k : (z.showing v).U)
    (graph : ∀ r, (z.gauge v).C.Zone (Knobs.prod (z.wire v r) (z.wire v r))) : Prop where
  sharp : (z.showing v).Sharp k
  solo : graph .solo = z.pins v k
  ear (j) : (graph .big).image ((z.ear v j).prod (z.ear v j)) ≤ graph .solo

/-- Common mask selectors signing the sections, evaluation graphs,
branch actions, and (high solo) cart mask. -/
structure Signed (t : Souvenirs z) : Prop where
  sharp v {x} : (z.raw v).Width x → (z.showing v).Sharp (t.cube x)
  solo v {x} : (z.raw v).Width x →
    (b.plates v .solo).v x = z.pin v (t.cube x)
  chorus v {x} : (z.raw v).Width x →
    (b.plates v .big).v x = Zone.pi (fun _ : Chorus => (b.plates v .solo).v x)
  ev v {s x} : ((z.raw v).Live s ∨ (z.raw v).Extra s) → (z.raw v).Width x →
    Imprint z v (t.card s x 1) (fun r => ((b.plates v r).ev s x).graph.zone)
  br v {s A} : (z.raw v).Live s → (z.raw v).CheapB A →
    Imprint z v (t.card s s.mu A) (fun r => ((b.plates v r).br s A).graph.zone)
  mask {c f} : (z.raw .high).Client c → (z.raw .high).Filled c f →
    ((b.plates .high .solo).maskCols c.s c.x c.y f ⊥).zone =
      (z.traceMask .high (t.cart c f)).image t.out

end Showpiece
end OAI.NumberTheory.EllipticRank.Casting
