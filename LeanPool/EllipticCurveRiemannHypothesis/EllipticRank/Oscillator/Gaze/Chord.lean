/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Gaze.Cast
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Gaze.Pitch
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Wind.Wind

/-! # Tones and notes of packet marks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

variable (E : EC.Env) {A : Arena topS} {V : A.Obj}
/-- The cyclic group `ZMod` of order `masterN E`. -/
abbrev Tone := HZMod (masterN E)

/-- The mark of a packet at marker `j`. -/
@[internal] def note (j : Marker) : Packet E ⟶ᵢ Tone E :=
  opack fun p => marks p j

theorem note_val (j : Marker) (p : Packet E) :
    note E j p = marks p j :=
  opack_apply (by legal) p

theorem tone_log : hlog (masterN E) ≤ Q 600 := by rw [master_cast]; trop

theorem tone_info : info (Tone E) ≤ Q 600 := by
  rw [Tone,info_zmod]; exact tone_log E

theorem note_uniform (j : Marker) : hUniform (note E j) := by
  standardize; exact Uniform.fst.comp (uniform_coordinate j)

variable {E}

open Drift

/-- Word version, with clock smoothing through time t. -/
@[internal] def bow (x : Packet E ⟶ᵢ Tone E) (t : ℕˢ) (z : ℝˢ) : Keys E :=
  opack fun i => salt x (markSD (z + packet t i * mesh))

theorem bow_val (x : Packet E ⟶ᵢ Tone E) (t z i) :
    bow x t z i = salt x (markSD (z + packet t i * mesh)) := by standardize; rfl

theorem bow_end (x : Packet E ⟶ᵢ Tone E) (z i) :
    bow x endTime z i = salt x (markSD (z+stamp i)) := by rw [bow_val,packet_final]

theorem playable_bow {x : Packet E ⟶ᵢ Tone E} (h : Briefly x) {t z}
    (a : Briefly t) (b : Briefly z) : Playable (bow x t z) := by
  apply playable; intro j hj; rw [bow_val]
  exact salt_tuneful (by brief) (tone_log E) h (by brief [terse_tick hj])

theorem hears_bow (x : Packet E ⟶ᵢ Tone E) (t z) :
    Hears tickDepth (bow x t z) x := by
  intro _ _; rw [bow_val]; exact salt_keyed ..

theorem terse_bow_time {t} (h : t ≤ endTime) : Terse t :=
  terse_small_nat (by
    have : (t:ℝˢ) ≤ Qbits 820 := by exact_mod_cast (h.trans tick_rounds_bound)
    trop)

namespace Console

variable (c : Console E V)

/-- Unsmoothed channel curve (sampler at every parameter). -/
def stringAt (x : Packet E ⟶ᵢ Tone E) (z : ℝˢ) :=
  c.leaf (salt x (markSD z))

variable [Oven V]

@[legal] theorem legal_stringAt : Legal c.stringAt := by unfold stringAt; legal

omit [Oven V] in
theorem wind_bow (x : Packet E ⟶ᵢ Tone E) (t z) :
    wind (c.stringAt x) t z = c.rise (bow x t z) := by
  simp only [wind,stringAt,rise,word,bow_val]

end Console
end OAI.NumberTheory.RankCircuits.Ramp
