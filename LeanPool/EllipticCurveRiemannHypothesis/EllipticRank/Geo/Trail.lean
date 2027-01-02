/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Parallel

/-! # Tails and tosses of a step -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

open scoped Classical in
/-- The difference `f.r.I - f.r.good`. -/
def tailWidth := f.r.I - f.r.good

open scoped Classical in
/-- Palette tail (within source state seat). -/
def tail := ribbon f.s f.a f.r.good f.tailWidth

open scoped Classical in
theorem no_tail (x : Slot p) (hx : Seat (scene f.s) x) (h : ¬ f.tail x) : Seat f.head x := by
  have lt : f.a.read x.tape < f.r.I :=
    f.source.lt ((show x.node.s = f.s from hx.2) ▸ x.node.on)
  refine ⟨hx.1,hx.2,show f.a.read x.tape < f.r.good from ?_⟩
  by_contra! ge
  exact h ⟨hx,ge,by unfold tailWidth; omega⟩

variable {j : Hue} (ne : f.i ≠ j)

open scoped Classical in
include ne in
theorem sidewaysFit (k : ℕ) {u w : ℕ} (fit : u + w ≤ f.r.I) :
    FitsBand (f.s.push j k) f.a u w := by
  unfold a
  rw [←push_block f.s k ne]
  refine ⟨_,_,expose0 ((push_pending k ne).mpr f.active),?_⟩
  rw [f.s.push_off j k f.i ne]
  exact fit

open scoped Classical in
/-- Pack the tail many times, changing only this digit. Family compatible
with moves along hue j. -/
def toss (ne : f.i ≠ j) (i : Fin p.pack) (k : ℕ) : Switch p :=
  ferry (f.sidewaysFit ne k (u:=f.r.good) (w:=f.tailWidth) (by
    unfold tailWidth; have := f.r.good_fit; omega))
    (f.sidewaysFit ne k ((band_fit _ i).trans f.r.pack))

open scoped Classical in
theorem toss_src (i) : (f.toss ne i 0).src = f.tail := by
  change ribbon (f.s.push j 0) f.a f.r.good f.tailWidth = _
  rw [Board.push_zero]; rfl

open scoped Classical in
theorem toss_dst (i) (x) (h : (f.toss ne i 0).dst x) : Seat (scene f.s) x := by
  simpa only [Board.push_zero] using h.1

open scoped Classical in
theorem toss_unique (i i') (x) (h : (f.toss ne i 0).dst x) (g : (f.toss ne i' 0).dst x) :
    i = i' := Fin.ext ((band_part h.2).symm.trans (band_part g.2))

open scoped Classical in
private theorem parallel' {g : Step p} {a : Block} {u v w : ℕ} {s t : Board p}
    (co : a.Compat g.a) (es : g.s = s) (et : g.t = t)
    (h₁ : FitsBand s a u w) (h₂ : FitsBand s a v w)
    (h₃ : FitsBand t a u w) (h₄ : FitsBand t a v w)
    (r : Recipe p) :
    p.stock.pre (r.table g) (ferry h₁ h₂).op =
      p.stock.post (ferry h₃ h₄).op (r.table g) := by
  subst s t
  exact Recipe.parallel co ..

open scoped Classical in
/-- Hence intertwining across each such step. -/
theorem toss_natural (i k) (g : Step p) (es : g.s = f.s.push j k) (ej : g.i = j)
    (r : Recipe p) :
    p.stock.pre (r.table g) (f.toss ne i k).op =
      p.stock.post (f.toss ne i (k+1)).op (r.table g) := by
  subst j
  have co : f.a.Compat g.a := by
    have e : block g.s f.i = f.a := (congrArg (block · f.i) es).trans (push_block f.s k ne)
    rw [←e]
    exact compat (es ▸ (push_pending k ne).mpr f.active) g.active ne
  have et : g.t = f.s.push g.i (k+1) := by rw [t,es,Board.push_add]
  unfold toss
  apply parallel' co es et

end Step
end OAI.NumberTheory.EllipticRank.Geo
