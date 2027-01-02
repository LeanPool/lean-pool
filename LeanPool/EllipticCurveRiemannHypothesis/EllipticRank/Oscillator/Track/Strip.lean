/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Leaf.Piece
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Gaze.Aim
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Track.Realizer

/-! # Front, rear and uniform rails -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

open Leaf.Ice

/-- Leaf-dependent shape. -/
abbrev Rail := ℕˢ ⟶ᵢ Shape

/-- Channel key reading leads. -/
@[internal] def front (F : Rail) : Keys E :=
  opack fun n => boil fun p => Ice.cost (F n) n (marks p)

/-- Channel key reading auxiliaries. -/
@[internal] def rear (F : Rail) : Keys E :=
  opack fun n => boil fun p => Ice.cost (F n) n (spare p)

/-- Constant rail. -/
@[internal] def uni (H : Shape) : Rail := ★(fun _ => H)

theorem front_val (F : Rail) (n) :
    front (E:=E) F n = boil fun p => Ice.cost (F n) n (marks p) := by standardize; rfl

theorem rear_val (F : Rail) (n) :
    rear (E:=E) F n = boil fun p => Ice.cost (F n) n (spare p) := by standardize; rfl

theorem uni_val (H : Shape) (n) : uni H n = H := by standardize; rfl

theorem front_uni (H : Shape) :
    front (E:=E) (uni H) = intentKeys H 1 := by standardize; rfl

theorem front_ok {F : Rail} (b : Briefly F) : Cheap (front (E:=E) F) :=
  ⟨by brief, fun _ => by rw [rate,front_val,boil_out]; trop [info_marks_mod E]⟩

theorem rear_ok {F : Rail} (b : Briefly F) : Cheap (rear (E:=E) F) :=
  ⟨by brief, fun _ => by rw [rate,rear_val,boil_out]; trop [info_marks_mod E]⟩

theorem front_zone {s : Ports} (h : ∀ j, lead j ∈ s) (F) :
    Uses s (front (E:=E) F) := by
  intro n
  rw [front_val]
  refine boil_keyed _ (by legal) (fun p q e => ?_)
  have m := (listens s).mp e
  have a : marks p = marks q := by
    standardize with m h; exact funext fun j => m _ (h j)
  rw [a]

theorem rear_zone {s : Ports} (h : ∀ j, aux j ∈ s) (F) :
    Uses s (rear (E:=E) F) := by
  intro n
  rw [rear_val]
  refine boil_keyed _ (by legal) (fun p q e => ?_)
  have m := (listens s).mp e
  have a : spare p = spare q := by
    standardize with m h; exact funext fun j => m _ (h j)
  rw [a]

end OAI.NumberTheory.RankCircuits.Ramp.Track
