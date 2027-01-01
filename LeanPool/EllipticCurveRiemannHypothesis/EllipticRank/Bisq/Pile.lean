/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Bisq.Dust

/-! # Crosses and paved dust -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally

variable {z : Archive}

example : Testable (Span z.E) := inferInstance
example : Nonempty (Span z.E) := inferInstance
example : HFinite (Span z.E) := inferInstance

/-- Pinned integer-grid flags. -/
abbrev Pebble (z : Archive) [z.Paver] :=
  {x : Dust z // ∀ t, z.Pinned (x.val.cut t)}

/-- Array of pebbles, the input for paving and playback. -/
abbrev Pile (z : Archive) [z.Paver] :=
  {x : Span z.E → Pebble z // Legal x}

namespace Pile

variable [z.Paver]

section
variable (x y : Pile z)

/-- Input family. -/
def grain (i : Span z.E) : Dust z := (x.val i).val

@[legal] theorem legal_grain : Legal (@grain z _) := by unfold grain; legal

theorem rows (t) : z.Pavable (fun i => (x.grain i).val.cut t) :=
  ⟨by legal, fun i => (x.val i).property t⟩

/-- The paving at the level `t` of the rows of `x`, namely `z.pave _ (x.rows t)`. -/
def cross (t : ℝˢ) := z.pave _ (x.rows t)

@[legal] theorem legal_cross : Legal (@cross z _) := by unfold cross; legal

end

variable [z.Ukulele] [z.PaverOK] (x y : Pile z)

theorem leak (t u) : (x.cross t).leak (y.cross u) = ravg fun i =>
    ((x.grain i).val.cut t).leak ((y.grain i).val.cut u) :=
  PaverOK.pave_leak ..

theorem mono {t u} (h : ∀ i, (x.grain i).val.cut t ≤ (y.grain i).val.cut u) :
    x.cross t ≤ y.cross u := by
  rw [← Sub.leak_eq_zero,leak]
  simp_rw [fun i => Sub.leak_eq_zero.mpr (h i)]
  rw [ravg_const]

theorem flat {t} {u} (h : ∀ i, (x.grain i).val.cut t = u) :
    x.cross t = u := by
  have a (f) (e : f = fun _ => u) (p : z.Pavable f) : z.pave f p = u := by
    subst f; exact PaverOK.pave_const ..
  exact a _ (funext h) _

theorem agrees (t) : x.cross (hceil t) = x.cross t :=
  le_antisymm (x.mono x (fun i => ((x.grain i).box.integral t).le))
    (x.mono x (fun i => ((x.grain i).box.integral t).ge))

theorem cuts : Flag.StepCuts (fun n => x.cross n) (-jumbo) jumbo where
  anti := fun _ _ h => x.mono x (fun i => Flag.antitone _ (by exact_mod_cast h))
  full := x.flat (fun i => (x.grain i).box.within.low le_rfl)
  empty t h := x.flat (fun i => (x.grain i).box.within.high (by exact_mod_cast h))

/-- The dust formed from the cuts of `x` as a flag and its box bound. -/
def paved : Dust z :=
  ⟨x.cuts.flag easy (mneg z) (mbig z) (by legal), x.cuts.zOn ..⟩

@[legal] theorem legal_paved : Legal (paved (z := z)) := by unfold paved; legal

theorem cut (t) : x.paved.val.cut t = x.cross t := x.agrees t

theorem box {r} (h : ∀ i, (x.grain i).Box r) : x.paved.Box r := by
  refine ⟨x.paved.box.integral, ⟨?_,?_⟩⟩
  · intro t a; rw [cut]; exact x.flat (fun i => (h i).within.low a)
  · intro t a; rw [cut]; exact x.flat (fun i => (h i).within.high a)

/-- Project the paved dust. -/
def plant : z.Z.Pt := x.paved.valPt

@[legal] theorem legal_plant : Legal (plant (z := z)) := by unfold plant; legal

theorem plant_box (i) (m : i ≤ 1240000) (b : ∀ a, (x.grain a).Box (steps i)) :
    x.plant.box (topS.res (Q i)) := x.paved.val_box i m (x.box b)

theorem plant_flat {d : Dust z} (e : ∀ i, x.grain i = d) :
    x.plant = d.valPt := by
  unfold plant; congr 1
  refine Subtype.ext (HX.Obj.Flag.ext fun t => ?_)
  rw [cut]; exact x.flat (fun i => by rw [e])

theorem blank (e : ∀ i, x.grain i = Dust.null z) : x.plant = 0 := by
  rw [x.plant_flat e,Dust.valPt_null]

end Pile
end OAI.NumberTheory.RankCircuits.Bisque
