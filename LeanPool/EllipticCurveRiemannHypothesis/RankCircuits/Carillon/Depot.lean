/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Hearth.Play

/-! # Depot spans, returns and costs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Harp.Instrument
open Tally NSA Igneous Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

/-- A nearby reference with zero costs on allowed tags. -/
def Depot (D : Instrument E V) (S : V.Pt) : Prop :=
  ∃ R : V.Pt, (S.d R).val ≤ Q 455 ∧ ∀ d : Tag, d.OK → D.cost d R = 0

namespace Depot
variable [A.BoxCompact]
variable {D : Instrument E V} {S Y Z : V.Pt} {p q : Permit} {d : Tag}

theorem span (h : D.Depot S) (a : D.Trail p S Y) (b : D.Trail q S Z) :
    (Y.d Z).val ≤ Q 456 := by
  obtain ⟨R,_,e⟩ := h
  have y := a.d_to (fun d t => e d t.ok)
  have z := b.d_to (fun d t => e d t.ok)
  rtrop [Pt.d_triangle Y R Z, Pt.d_comm Z R]

theorem back (h : D.Depot S) (a : D.Trail p S Y) :
    (Y.d S).val ≤ Q 456 :=
  h.span a (.self D p S)

theorem cost (h : D.Depot S) (y : D.Fired p S d Y) :
    (D.cost d Y).val ≤ Q 456 := by
  obtain ⟨R,_,e⟩ := h
  obtain ⟨w,X,t⟩ := y
  have b := t.gap R
  rw [e _ t.ok] at b
  have f : fid w X R ≤ (S.d R)^2 := by
    unfold fid; focus_sum; intro i
    rw [Pt.d_comm R (X i)]
    cash [(t.input i).d_to (fun d g => e d g.ok)]
  rtrop

end Depot
end Harp.Instrument
end OAI.NumberTheory.RankCircuits
