/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Cable
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Souvenirs
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.HX.ZoneImage

/-! # Splices of voices into pairs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape FQ.Input.many

namespace Run
variable (z : Run)

/-- The arrow from the socket to the pair wire given by the pocket of the voice `i`. -/
@[internal] def splice (i : z.Voices) : z.Via z.Sock z.view.pairWire :=
  ℙᶠ(F.pocket i)

/-- The arrow from the string to the raw wire given by the ear of the voice `i`. -/
@[internal] def spliceEar (i : z.Voices) : z.Via z.String z.view.rawWire :=
  ℙᶠ(F.ear i)

/-- The arrow from the pair wire to the product of two raw wires given by `(z.view.pick 0).prod
(z.view.pick 0)`. -/
abbrev slotPin : z.Via z.view.pairWire (Knobs.prod z.view.rawWire z.view.rawWire) :=
  (z.view.pick 0).prod (z.view.pick 0)

theorem splice_cable (k i) :
    (z.cable k).image (z.splice i) = z.traceMask z.v k :=
  z.press.proj_ingot (y := z.view.note (z.view.mask k)) (z.lot_fine k) _ (by
    gstd; exact F.projects_pocket k i)

lemma spliceEar_both (i) :
    ((z.spliceEar i).prod (z.spliceEar i)).comp z.both = z.slotPin.comp (z.splice i) := by
  gstd
  apply LinearMap.ext; intro a; apply Prod.ext
  · exact F.spool_ear (.inl 0) i a
  · exact F.spool_ear (.inr 0) i a

lemma spliceEar_pull (i) :
    (z.spliceEar i).comp z.pull =
      ((Knobs.fst ..).comp z.slotPin).comp (z.splice i) := by
  gstd
  apply LinearMap.ext; intro a
  exact F.spool_ear (.inl 0) i a

theorem splice_pins (k i) :
    ((z.cable k).image z.both).image ((z.spliceEar i).prod (z.spliceEar i)) = z.pins z.v k := by
  rw [← Zone.image_comp, spliceEar_both, Zone.image_comp, splice_cable]

theorem splice_pin (k i) :
    ((z.cable k).image z.pull).image (z.spliceEar i) = z.pin z.v k := by
  rw [← Zone.image_comp, spliceEar_pull, Zone.image_comp, splice_cable, Zone.image_comp]

end Run

namespace Playhouse
variable (z : Playhouse) (v : View)

/-- The run `⟨z, v, r⟩` of the playhouse `z` at the view `v` and rack `r`. -/
abbrev gala (r : Rack) : Run := ⟨z,v,r⟩

-- Solo String is already the solo wire.
/-- The voice of the solo run of `z.gala v .solo`, given by the unique element of `Unit`. -/
@[internal] def viola : (z.gala v .solo).Voices := ★(())

lemma spliceEar_solo : (z.gala v .solo).spliceEar (z.viola v) = Knobs.id _ := by
  pstd; apply LinearMap.ext; intro; rfl

/-- The arrow from the pair wire of the showing to the socket of the solo run, given by the identity
on `Unit`-indexed coordinates. -/
@[internal] def resonate :
    (z.gala v .solo).Via (z.showing v).pairWire (z.gala v .solo).Sock :=
  ℙᵖ(LinearMap.pi fun _ : Unit => LinearMap.id)

theorem resonate_trace (k) :
    (z.traceMask v k).image (z.resonate v) = (z.gala v .solo).cable k := by
  have e : (z.resonate v).comp ((z.gala v .solo).splice (z.viola v)) = Knobs.id _ := by
    pstd; apply LinearMap.ext; intro; rfl
  rw [← (z.gala v .solo).splice_cable k (z.viola v), ← Zone.image_comp, e, Zone.image_id]

theorem solo_pins (k) :
    ((z.gala v .solo).cable k).image (z.gala v .solo).both = z.pins v k := by
  have h := (z.gala v .solo).splice_pins k (z.viola v)
  have e :
      ((z.gala v .solo).spliceEar (z.viola v)).prod ((z.gala v .solo).spliceEar (z.viola v)) =
        Knobs.id _ := by
    pstd; apply LinearMap.ext; intro; rfl
  rwa [e, Zone.image_id] at h

theorem solo_pin (k) :
    ((z.gala v .solo).cable k).image (z.gala v .solo).pull = z.pin v k := by
  have h := (z.gala v .solo).splice_pin k (z.viola v)
  rwa [spliceEar_solo, Zone.image_id] at h

lemma spliceEar_big (j : Chorus) :
    ∃ i, (z.gala v .big).spliceEar i = z.ear v j := by
  unfold Run.spliceEar Playhouse.ear Run.Voices
  dsimp +instances only [Run.String, Playhouse.wire, HX.Knobs.eval, HX.Knobs.pi]
  std_named [pu := (z.input v).packs (fun _ : Chorus => z.rawWire v)]
  rcases pu with ⟨_,rfl⟩
  refine ⟨j,?_⟩
  apply LinearMap.ext; intro; simp; rfl

theorem big_pins (k j) :
    (((z.gala v .big).cable k).image (z.gala v .big).both).image
      ((z.ear v j).prod (z.ear v j)) = z.pins v k := by
  obtain ⟨i,e⟩ := z.spliceEar_big v j; rw [← e]; exact Run.splice_pins ..

theorem big_pin (k j) :
    (((z.gala v .big).cable k).image (z.gala v .big).pull).image (z.ear v j) =
      z.pin v k := by
  obtain ⟨i,e⟩ := z.spliceEar_big v j; rw [← e]; exact Run.splice_pin ..

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
