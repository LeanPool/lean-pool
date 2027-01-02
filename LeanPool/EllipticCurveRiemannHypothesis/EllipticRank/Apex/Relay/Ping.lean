/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Radar.Surface
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Crossing

/-! # Typed wires and calls -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

open ANG hiding tap
namespace Ping

variable {f : A.Wire → E.Ω → ZMod 2}

open scoped Classical in
/-- The predicate that each wire `f i` is typed by the sector `A.color i`. -/
def Typed (f : A.Wire → E.Ω → ZMod 2) := ∀ i, ANG.Typed (A.color i) (f i)

open scoped Classical in
/-- Input tuple. -/
def wire (f : A.Wire → E.Ω → ZMod 2) (u : E.Ω) := fun i => f i u

open scoped Classical in
/-- The sum over left and right wires `x`, `y` joined by an edge at `z` of the projection to `A.sz
z` of `f (.inl x) * f (.inr y)`. -/
def sum (f : A.Wire → E.Ω → ZMod 2) (z : A.Z) :=
  ∑ᶠ x, ∑ᶠ y, if A.edge x y z
    then proj (A.sz z) (f (.inl x) * f (.inr y))
    else 0

open scoped Classical in
/-- Binary output tuple. -/
def gate (f : A.Wire → E.Ω → ZMod 2) (u : E.Ω) := fun z => sum f z u

variable [Fintype A.X] [Fintype A.Y]

open scoped Classical in
/-- Raw (no projection) output associated with a probe. -/
def call (B : Beacon A E.a) (f : A.Wire → E.Ω → ZMod 2) (j) :=
  chord (B.joins j) f

open scoped Classical in
lemma Typed.color (h : Typed f) (j) : Colorful (call B f j) :=
  .sum fun _ _ => (h _).color.mul (h _).color

open scoped Classical in
lemma held {R : Realm E} {p} (h : R.Holds (wire f) p) (j) : R.Holds (call B f j) p :=
  .sum fun pair _ => (h.map (· pair.1)).mul (h.map (· pair.2))

open scoped Classical in
/-- The raw bit for a probe projects to the relevant output wires. -/
lemma agrees (g : B.Good) (h : Typed f) (j) (z) (eq : B.G.gz z = B.point j) :
    Agree (proj (A.sz z) (call B f j)) (sum f z) := by
  refine (proj_sum _ (fun pair _ => (h pair.1).color.mul (h pair.2).color)).trans (.of_eq ?_)
  rw [pairs, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Beacon.joins,g.edge,Grouping.mark,Sum.map_inl,Sum.map_inr,
    Grouping.parses, reduceIte, Finset.sum_const_zero,add_zero,zero_add]
  simp only [sum, finsum_eq_sum_of_fintype, g.groups _ _ z,eq]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr

end Ping
end OAI.NumberTheory.EllipticRank.Apex
