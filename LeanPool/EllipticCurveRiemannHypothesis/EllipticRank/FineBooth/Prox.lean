/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FineBooth.Drive
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Glaze.Chain
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Sound
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rocket.Track
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rocket.Receiver
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Hearth.Mean
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Power.Play

/-! # Instruments and costs -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA hiding Solo
open Growth ScaleSeq Arena Harp Hearth Tally Dynamo

variable {z : Archive}

/-- The instrument of the archive receiving `drive z (noteMat i)` for each note `i`. -/
def player (z : Archive) : Instrument z.E (V z) :=
  Instrument.receive (by trop) (fun i => drive z (noteMat i))

theorem player_note (i : Note z.E) (x) :
    (player z).note i x = (drive z (noteMat i) x).owe x (-S.res (offset i)) :=
  Instrument.receive_note ..

theorem paid_note (i : Note z.E) : Paid z (noteMat i) :=
  ⟨full_note i,by trop [price_note i]⟩

/-- The loss of the player on the dense lift of the score of the tag `d`. -/
def cost (z : Archive) (d : Tag) :=
  (player z).loss ((d.score z.E).dense.lift (by trop))

@[legal] theorem legal_cost : Legal (cost z) := by unfold cost Score.dense; legal

@[rich] theorem rich_prox {I : NSA.Obj.{3}} {d : I → Tag} {w : I → Weights}
    {x : I → Pin → (V z).Pt}
    (h : Petit d) (k : Petit w) (r : ∀ p, Richly (fun i => x i p)) :
    Richly (fun i => (cost z (d i)).prox (w i) (x i)) := by
  unfold cost Score.dense
  exact Power.rich_prox (by rich) (by rich) k r

theorem shift_prox (s : Shift z) (d w X) :
    s.act ((cost z d).prox w X) = (cost z d).prox w (fun i => s.act (X i)) := by
  apply Loss.commute
  intro y
  unfold cost
  apply Instrument.loss_congr
  intro i _
  rw [player_note,player_note,← shift_drive (paid_note i)]
  exact s.act.owe ..

variable [z.Ukulele]

theorem tracks_cost {x : (V z).Pt} (p : x.Fits topS) (d) :
    Tracks (cost z d x) (z.harp.cost d (down x)) := by
  apply Instrument.tracks_loss
  intro i _
  rw [player_note,z.harp_note_apply,z.sound_note,← drive_down (paid_note i) p]
  exact down.owe (((drive z _).embeds.fits_iff _).mpr p) p
    (by rtrop [offset_size i, (by trop : topS ≤ S)])

theorem down_prox (d w X) (h : ∀ i, (X i).Fits topS) :
    down ((cost z d).prox w X) = (z.harp.cost d).prox w (fun i => down (X i)) := by
  have t {x : (V z).Pt} (p : x.Fits topS) :=
    Tracks.plus (by trop) (tracks_cost p d) (down.track_fid w h p)
  symm
  apply Loss.prox_eq
  generalize Loss.prox (z.harp.cost _) _ _ = y
  obtain ⟨x,p,e⟩ := z.Z.drop_onto (h := S) (by trop) y
  rw [← e]
  exact Tracks.mono_cmp (by trop) (t ((cost z d).fits_prox (by trop) w h))
    (t p) ((cost z d).prox_le w X x)

end Film
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
