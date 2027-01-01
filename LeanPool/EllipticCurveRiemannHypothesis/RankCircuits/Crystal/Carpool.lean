/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Passenger
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Carpool relation on points -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX

variable (z : Archive)

variable {s : Slot}

/-- Raw witness, no costs or affordability imposed. -/
def Carpool (x : (z.stageView s).Pt) (y : (z.Pool s).Pt) :=
  ∃ X, (z.stageView s).Projects X x ∧
    (z.Pool s).Projects ((z.main.poolLow s hiSlot).map X) y

namespace Carpool
variable {z} {x : (z.stageView s).Pt} {y : (z.Pool s).Pt}

lemma shift (h : z.Carpool x y) (a) :
    z.Carpool (x.shift a) (y.shift a) := by
  obtain ⟨X,r,t⟩ := h
  have e : gS.Tiny (a.val - a.val) := by rtrop
  refine ⟨_,r.shift e ((z.stageView s).up_val a), ?_⟩
  rw [CutMap.map_shift]
  exact t.shift e _

lemma drive (h : z.Carpool x y) (l : Low s) {a : (z.main.X s).Aut} {w : z.main.Cabs}
    (e : ∀ p, z.Stop s p → z.main.Tether s p a w) :
    z.Carpool ((z.stageView s).act a x) (z.poolDrive s w y) := by
  obtain ⟨X,r,t⟩ := h
  refine ⟨_,r.act _, ?_⟩
  rw [z.main.poolLow_tether (z.stop_unram l) e]
  exact t.act _

lemma act (h : z.Carpool x y) (l : Low s) {A} (g : Varnish z.E A) :
    z.Carpool (z.stageOp s A x) (z.poolAct s A y) :=
  h.drive l fun _ hp => z.stop_tether l hp (z.main.hits_low hp) g

end Carpool
end OAI.NumberTheory.RankCircuits.Archive
