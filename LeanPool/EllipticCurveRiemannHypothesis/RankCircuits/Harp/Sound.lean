/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
/- Changed for OAI.NumberTheory.EllipticRank (owe-letter realization). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Drive
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Soft
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Instrument

/-! # Vivid lines and the harp instrument -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous

namespace Harp

variable {E : EC.Env}

/-- A line `u` is vivid when it is both soft and ringing. -/
structure Vivid (u : Line E) : Prop where
  soft : Soft u
  ring : Ringing u

namespace Vivid

variable {u v : Line E}

theorem mul (a : Vivid u) (b : Vivid v) : Vivid (u*v) :=
  ⟨a.soft.mul b.soft,a.ring.mul b.ring⟩

theorem inv (a : Vivid u) : Vivid u⁻¹ := ⟨a.soft.inv,a.ring.inv⟩

theorem div (a : Vivid u) (b : Vivid v) : Vivid (u/v) :=
  ⟨a.soft.div b.soft,a.ring.div b.ring⟩

theorem one : Vivid (1 : Line E) := ⟨soft_one,ringing_one⟩

theorem hum (x : Stroke E) : Vivid (hum x) := ⟨soft_hum _,ringing_hum _⟩

theorem audition (a : Vivid u) : NF.Audition (play u) :=
  ⟨a.ring.full,a.soft.price⟩

theorem pow (a : Vivid u) {n : ℕˢ} (hn : heightS.Mod n) : Vivid (u^n) :=
  ⟨a.soft.pow hn,a.ring.pow _⟩

theorem tilt (r : Rod E) : Vivid (tiltLine r) := ⟨soft_tilt _,ringing_tilt _⟩

theorem note (i : Note E) : Vivid (noteLine i) := ⟨soft_note _,ringing_note _⟩

end Vivid

theorem Blue.vivid {t : Pick E} (h : Blue t) (r : Rod E) :
    Vivid (probeLine r t) := ⟨h.soft _,ringing_probe _ _⟩

theorem audition_note (i : Note E) : NF.Audition (noteMat i) :=
  (Vivid.note i).audition.awaken

end Harp

namespace Archive

open Harp Arena

variable (z : Archive) [z.Ukulele]

/-- The automorphism of `z.Z` obtained by applying `z.driveActor` to the play of the line `u`. -/
def sound (u : Line z.E) : z.Z.Aut := z.driveActor (play u)

@[legal] theorem legal_sound : Legal z.sound := by unfold sound; legal

@[simp] theorem sound_one : z.sound 1 = 1 := by simp [sound,play_one]

theorem sound_mul {u v} (a : Vivid u) (b : Vivid v) :
    z.sound (u*v) = z.sound u * z.sound v := by
  simp only [sound,play_mul,z.driveActor_mul a.audition b.audition]

theorem sound_comm {u v} (a : Vivid u) (b : Vivid v) :
    Commute (z.sound u) (z.sound v) := by
  unfold Commute SemiconjBy
  rw [← z.sound_mul a b,← z.sound_mul b a,
    show u*v = v*u by standardize; exact mul_comm ..]

theorem sound_inv {u} (a : Vivid u) : z.sound u⁻¹ = (z.sound u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← z.sound_mul a.inv a,a.ring.inv_mul,sound_one])

theorem sound_note (i) : z.sound (noteLine i) = z.driveAux (noteMat i) := rfl

/-- The instrument on `z.Z` whose note at `i` is the loss `owe` of the sound of `noteLine i` with
penalty `-topS.res (offset i)`. -/
def harp : Instrument z.E z.Z where
  note i := Loss.owe (z.sound (noteLine i)) (-topS.res (offset i))
  jingle i := (z.sound (noteLine i), -topS.res' (offset i) (by trop))
  jingleL := by legal
  jingles _ := rfl
  legal_note := by
    change Legal (fun i =>
      Loss.owe (z.sound (noteLine i)) (-topS.res' (offset i) (by trop)))
    legal

theorem harp_note (i) :
    z.harp.note i = Loss.owe (z.sound (noteLine i)) (-topS.res (offset i)) := rfl

theorem harp_note_apply (i X) :
    z.harp.note i X = (z.sound (noteLine i) X).owe X (-topS.res (offset i)) := by
  rw [harp_note,Loss.owe_apply,min_eq_left (by rtrop)]

end Archive
end OAI.NumberTheory.RankCircuits
