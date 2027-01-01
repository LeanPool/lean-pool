/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Dye.Bit
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Lane
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.API
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Dyeing a matrix by Galois sign -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq

open Igneous

open scoped Classical in
/-- The internal branch sending each Galois element to `P` if its sign bit is set and to the
identity otherwise. -/
@[internal] def dye (z : Archive) (P : z.main.mat) : z.main.branch :=
  ★[j := z.job, I := (1 : z.main.mat)](fun σ => if Sign.bit j σ then P else I)

namespace Dye

variable {z : Archive} {P : z.main.mat}

open scoped Classical in
/-- Conditions that a matrix `P` is OK on the main station and has zero height. -/
structure Ok (z : Archive) (P : z.main.mat) : Prop where
  ok : z.main.OK P
  ht : z.main.ht P = 0

open scoped Classical in
theorem one (z : Archive) : dye z 1 = 1 := by standardize; funext; simp

open scoped Classical in
theorem mul (z : Archive) (P Q) : dye z P * dye z Q = dye z (P*Q) := by
  let h := z.main.finite
  standardize with h
  funext σ
  classical
  simp
  split <;> simp

namespace Ok
variable (h : Ok z P)
include h

open scoped Classical in
theorem branch : z.main.OkB (dye z P) := by
  have a := h.ok
  have b := z.main.ok_one
  standardize with a b
  intro
  dsimp only
  split <;> assumption

open scoped Classical in
theorem branch_ht : z.main.htB (dye z P) = 0 := by
  have hn : (z.main.n : ℝˢ) ≠ 0 := by trop
  have a := h.ht
  have b := z.main.ht_one
  standardize with hn a b
  rw [div_eq_zero_iff] at a b
  simp [apply_ite rowHt, a.resolve_right hn, b.resolve_right hn]

open scoped Classical in
theorem cheap : z.main.CheapB (dye z P) := by
  trop only [z.main.priceB_le h.branch, h.branch_ht]

open scoped Classical in
theorem route (k : SQ.Setup z.main) (s) :
    z.main.Route s k.coat k.coat (dye z P) := by
  refine k.route_coat h.branch (z.main.flies_coherent (h.branch.okLocal _) ?_ le_rfl le_rfl s)
  standardize
  intro v g σ hi
  simp [Sign.mul, Sign.inertia _ v g hi]

open scoped Classical in
theorem flies {p} (hp : ¬ z.k.Ram p) (s) (m) :
    z.main.FliesB s p m m (dye z P) :=
  z.main.flies_coherent (h.branch.okLocal _) (z.main.coherent_unram hp _) le_rfl le_rfl s

open scoped Classical in
theorem bill (k : SQ.Setup z.main) {s} (hs : Slot.Mod z.main.u s) :
    (k.body s 0).Budget z.main.u (k.body s 0) (z.main.br s (dye z P)) (6*z.main.tax s) :=
  k.slot_br hs (by trop) (by trop) k.ready_coat k.ready_coat h.branch
    (by trop only [h.branch_ht]) (h.route k s)

end Ok
end Dye
end OAI.NumberTheory.RankCircuits.Collision
