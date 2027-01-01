/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Chant
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Fee.Tilt

/-! # Check powers and tilt leashes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open ScaleSeq Square NSA Growth Igneous Harp Arena Dynamo

namespace Harp

/-- Box radius limit for tilt enforcement. -/
@[trop_unfold] abbrev rail : topS.R := topS.res (Q 1080)

/-- Dyadic index, saturating at the last check. -/
@[internal] def notch (i : ℕˢ) : Check :=
  ★[n := tiltEnd]((⟨min i n,by omega⟩ : Fin (n+1)))

theorem power_notch {i} (hi : i ≤ tiltEnd) : checkPower (notch i) = 2 ^ i := by
  standardize with hi; dsimp; rw [min_eq_left hi]

theorem power_notch_step {i} (hi : i < tiltEnd) :
    checkPower (notch (i+1)) = checkPower (notch i) + checkPower (notch i) := by
  rw [power_notch hi.le,power_notch (by standardize with hi; omega)]
  standardize; rw [pow_succ]; simp; omega

theorem power_notch_zero : checkPower (notch 0) = 1 := by
  rw [power_notch (by standardize; omega)]; standardize; simp

theorem mod_checkPower (i) : heightS.Mod (checkPower i) := by trop [checkPower_bound i]

theorem mod_tiltEnd : topS.Mod tiltEnd := by
  have : (tiltEnd:ℝˢ) ≤ tiltLen := by standardize; simp
  trop

/-- The click at check `i`: the top-scale residue of `checkPower i / tiltBudget`. -/
def clickAt (i : Check) := topS.res (checkPower i / tiltBudget)

theorem mod_clickAt (i : Check) : topS.Mod (checkPower i / tiltBudget) := by
  trop [checkPower_bound i]

@[legal] theorem legal_clickAt : Legal clickAt := by
  change Legal (fun i => topS.res' _ (mod_clickAt i)); legal

theorem clickAt_nonneg (i) : 0 ≤ clickAt i := by
  unfold clickAt; rtrop [checkPower_bound i]

theorem clickAt_step {i} (hi : i < tiltEnd) :
    clickAt (notch (i+1)) = clickAt (notch i) + clickAt (notch i) := by
  have m := mod_clickAt (notch i)
  rw [clickAt,power_notch_step hi,clickAt,← Scale.res_add m m, ← add_div]
  congr 2; standardize; simp

theorem clickAt_end : 2*rail ≤ clickAt (notch tiltEnd) := by
  have : (checkPower (notch tiltEnd):ℝˢ) = 2 ^ tiltEnd := by
    rw [power_notch le_rfl]; standardize; simp
  unfold clickAt; rtrop [tiltEnd_bounds]

end Harp

namespace Archive
open Tally

variable (z : Archive) [z.Ukulele] (s : Rod z.E)

/-- Sum of tilt checks (unscaled). -/
def leash := Loss.rsum (fun i => z.harp.note (tiltNote s i))

@[legal] theorem legal_leash : Legal z.leash := by unfold leash; legal

theorem mute_leash : Loss.Mute z.sounds (z.leash s) :=
  Loss.Mute.rsum fun _ => z.mute_note _

theorem part_leash (i) : Loss.Part z.sounds (z.harp.note (tiltNote s i)) (z.leash s) :=
  Loss.part_rsum (fun _ => z.mute_note _) (by legal) i

theorem leash_apply (X) :
    z.leash s X = Scale.sum (fun i => z.harp.note (tiltNote s i) X) :=
  Loss.rsum_apply (by legal) X

theorem note_tilt_toll (i) :
    z.harp.note (tiltNote s i) =
      Loss.toll (z.sound (tiltLine s ^ checkPower i)) (clickAt i) := by
  rw [harp_note,noteLine_tilt,offset_tilt]; rfl

theorem note_tilt_noise (i X) :
    z.harp.note (tiltNote s i) X =
      z.noise (tiltLine s ^ checkPower i) X (X.shift (clickAt i)) := by
  rw [note_tilt_toll,Loss.toll_apply (clickAt_nonneg i),
    z.noise_sound ((Vivid.tilt s).pow (mod_checkPower i)), Pt.owe_shift_right,zero_sub]

/-- A point `X` passes the tilt when its leash at `s` is zero. -/
def TiltPass (X : z.Z.Pt) := z.leash s X = 0

theorem leash_zero_iff (X) : z.leash s X = 0 ↔ z.TiltPass s X := Iff.rfl

/-- Exact enforcement at a proximum. -/
theorem tilt_enforce {L c} (part : Loss.Part z.sounds (c • z.leash s) L)
    (big : 4 * rail ≤ c) (w) {F : Pin → z.Z.Pt} (box : ∀ p, (F p).box rail) :
    z.TiltPass s (L.prox w F) := by
  rw [TiltPass,leash_apply]
  focus_sum
  intro i
  obtain ⟨k,le,rfl⟩ : ∃ k ≤ tiltEnd, i = notch k := by
    standardize
    have le : i.val ≤ _ := Nat.le_of_lt_succ i.isLt
    exact ⟨_, le, Fin.ext (by dsimp; rw [min_eq_left le])⟩
  rw [note_tilt_toll]
  refine Loss.enforce (S := z.sounds)
    (fun i => z.sound (tiltLine s ^ checkPower (notch i))) (by legal)
    (fun i => clickAt (notch i)) (by legal)
    w box (by rtrop) (by rtrop) big mod_tiltEnd clickAt_end
    (fun _ _ => clickAt_nonneg _) ?_ ?_ ?_ le
  · intro i hi
    refine ⟨?_,clickAt_step hi⟩
    have v := (Vivid.tilt s).pow (mod_checkPower (notch i))
    dsimp only
    rw [power_notch_step hi,← z.sound_mul v v]
    congr 1; standardize; exact pow_add ..
  · intro i _ j hj
    exact z.sounds_comm _ hj _ (z.mem_sounds ((Vivid.tilt s).pow (mod_checkPower _)))
  · intro i _
    dsimp only
    rw [← note_tilt_toll]
    exact ((z.part_leash _ _).smul c).trans part

end Archive
end OAI.NumberTheory.RankCircuits
