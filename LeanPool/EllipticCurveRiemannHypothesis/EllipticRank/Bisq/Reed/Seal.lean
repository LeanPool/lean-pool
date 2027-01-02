/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Bisq.Reed.Cast
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Leaf.Descent

/-! # Buds, the final row and ink lumping -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits

namespace Needle.Cast

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {n : Needle z} (p : n.Cast)

private theorem paired {G : Scale} {a b : Pipe → G.R}
    (h : ∀ j, a j + a (twin j) ≤ b (rot j) + b (rot (twin j)))
    (l : Legal a := by legal) (m : Legal b := by legal) :
    ravg a ≤ ravg b := by
  suffices ravg a + (ravg fun j => a (twin j)) ≤
      (ravg fun j => b (rot j)) + (ravg fun j => b (rot (twin j))) by
    rw [ravg_reindex twin (by legal) twin_bij l,
      ravg_reindex rot (by legal) rot_bij m,
      ravg_reindex (fun j => rot (twin j)) (by legal) (rot_bij.comp twin_bij) m] at this
    linarith only [this]
  focus_sum; exact h

variable (c : Coat z.E) (f : z.rawDeck.End)

/-- Average self-leakage against the map f, at one stage of the ensemble. -/
def flux (r) := ravg fun j => (p.blob c r j).selfLeak f

@[legal] theorem legal_flux : Legal (p.flux c f) := by unfold flux; legal

theorem fee (u : Chip z.E) (s : z.pins f) (X : z.rawDeck.Flag) :
    (X + (n.dot u).val.val).selfLeak f ≤ X.selfLeak f := by
  have e : (n.dot u).val.val.selfLeak f = 0 :=
    ((n.dot u).val.box.integral.free f).mpr (fun t => (n.dot u).property t f s)
  exact (Flag.leak_add_add ..).trans (add_le_of_nonpos_right e.le)

theorem feed (i) (s : z.pins f) :
    p.flux c f (jobRow i full) ≤ p.flux c f (row (hval i) 0) := by
  unfold flux
  focus_sum
  intro
  rw [rise]; exact fee _ _ s _

theorem fork (i k) (l : k < full) :
    p.flux c f (jobRow i k) ≤ p.flux c f (jobRow i (k+1)) := by
  unfold flux
  refine paired ?_
  intro j
  obtain ⟨left,right,h⟩ := twins j
  rw [p.step c i k l,p.step c i k l,left,right]
  have e := (p.band c (jobRow i (k+1)) (below j)).low.integral.halve_loss
    (p.band c (jobRow i (k+1)) (above j)).low.integral f
  rcases h with ⟨a,b,r,t⟩|⟨a,b,r,t⟩ <;> rw [a,b,r,t]
  · exact e
  · linarith only [e]

theorem clean (s : z.pins f) (r) : p.flux c f r ≤ 0 := by
  have gg : gS ≤ z.main.G := by trop
  refine rankDescent (p:=fun _ => True) (r:=fun u => (height u : ℝˢ)) (by legal)
    (by legal) (fun u _ => by trop [height_short u]) (p.legal_flux c f) ?_ r trivial
  intro u _ bad
  rcases classify u with b | ⟨i,rfl|⟨k,l,rfl⟩⟩
  · refine False.elim (bad.not_ge ?_)
    unfold flux; focus_sum
    intro j
    rw [(p.band c u j).blank b]
    apply le_of_eq
    apply Flag.leak_eq_zero
    intro t
    rw [Flag.cut_zero]; split
    · exact le_top
    · simp
  · exact ⟨_, trivial, lower_step gg (before i), p.feed c f i s⟩
  · exact ⟨_, trivial, lower_step gg (ascend i k l), p.fork c f i k l⟩

theorem clean_pipe (s : z.pins f) (r j) :
    (p.blob c r j).selfLeak f = 0 := by
  apply le_antisymm _ (Flag.leak_nonneg ..)
  by_contra! h
  apply (p.clean c f s r).not_gt
  rw [← ravg_const (I:=Pipe) (0:z.main.G.R)]
  have := Bench.pipe_small z
  exact ravg_lt (by legal) (by legal) (fun _ => Flag.leak_nonneg ..) ⟨j,h⟩

/-- The pebble built from the dust of the band for row `r` and pipe `j`. -/
def bud (r : StageRow) (j : Pipe) : Pebble z :=
  ⟨(p.band c r j).dust, fun t f s =>
    ((p.band c r j).low.integral.free f).mp (p.clean_pipe c f s r j) t⟩

@[legal] theorem legal_bud : Legal p.bud := by unfold bud; legal

/-- The row with first index `breaths` and second index `0`. -/
@[internal] def last := row breaths 0
/-- The pipe `socket 0`, with index zero. -/
@[internal] def lip := socket 0

/-- The blob of the coat part of `v` at row `last` and pipe `lip`, plus the value of `n.dot` on its
chip part. -/
def lump (v : Ink z.E) :=
  p.blob (ifst v) last lip + (n.dot (isnd v)).val.val

@[legal] theorem legal_lump : Legal p.lump := by unfold lump; legal

theorem lump_band (v) : Banded (count last + 1) (p.lump v) :=
  (p.band _ last lip).add (count_le _) (n.box_dot _)

theorem lump_clean (v) (s : z.pins f) : (p.lump v).selfLeak f = 0 :=
  le_antisymm ((fee f _ s _).trans (p.clean_pipe _ f s ..).le) (Flag.leak_nonneg ..)

/-- The local performance of a single ink letter. Add a chip to a coat
played at the distinguished output. -/
def fleck (v : Ink z.E) : Pebble z :=
  ⟨(p.lump_band v).dust, fun t f s =>
    ((p.lump_band v).low.integral.free f).mp (p.lump_clean f v s) t⟩

@[legal] theorem legal_fleck : Legal p.fleck := by unfold fleck; legal

end Needle.Cast
end OAI.NumberTheory.RankCircuits.Bisque
