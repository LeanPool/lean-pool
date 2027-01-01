/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Alarm
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Template

/-! # Width and penalty of slips -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

/-- A candidate delivery in the actual power. -/
abbrev Slip (p : Job m) (t : Template m.C) (I : NSA.Obj.{0}) [z.G.Small I] :=
  Σ s : (p.V.pow I).Sector, t.N → s.obj.Sub

namespace Slip
variable {t : Template m.C} (x : p.Slip t I)

theorem browsable : Browsable (p.Slip t I) :=
  ((Browsable.sector _).prod (Browsable.cuts (p.V.pow I) t.N)).via
    (fun a => ⟨a.1,fun i => a.1.down (a.2 i)⟩)
    (fun x l => ⟨⟨x.1,fun i => x.1.up (x.2 i)⟩,by legal,by simp⟩)

/-- The dimension of the object of the slip `x`. -/
def width := x.1.obj.dim
/-- Price gain excess over `6*target` times width. -/
def pay (j : p.tests) :=
  (p.deck I).price j x.1.hi - (p.deck I).price j x.1.lo - 6 * p.target j * x.width
/-- Lifted signal. -/
def signal (i) := x.1.up (t.emit x.2 i)
/-- Maximum security cost of ends and signals (legal slip). -/
def warn :=
  alarm (max ((p.deck I).security x.1.lo) ((p.deck I).security x.1.hi))
    (fun i => (p.deck I).security (x.signal i))
/-- The penalty of the test `t` on the second component of `x`. -/
def pen := t.penalty x.2

@[legal] theorem legal_width : Legal (width (p:=p) (t:=t) (I:=I)) := by unfold width; legal

@[legal] theorem legal_pay : Legal (pay (p:=p) (t:=t) (I:=I)) := by unfold pay; legal

@[legal] theorem legal_signal : Legal (signal (p:=p) (t:=t) (I:=I)) := by unfold signal; legal

@[legal] theorem legal_warn : Legal (warn (p:=p) (t:=t) (I:=I)) := by unfold warn; legal

@[legal] theorem legal_pen : Legal (pen (p:=p) (t:=t) (I:=I)) := by unfold pen; legal

theorem warn_le (l : Legal x) {e} :
    x.warn ≤ e ↔ ((p.deck I).security x.1.lo ≤ e ∧ (p.deck I).security x.1.hi ≤ e) ∧
      ∀ i, (p.deck I).security (x.signal i) ≤ e := by
  rw [warn, alarm_le, max_le_iff]

end Slip
end Job
end OAI.NumberTheory.EllipticRank.Flux
