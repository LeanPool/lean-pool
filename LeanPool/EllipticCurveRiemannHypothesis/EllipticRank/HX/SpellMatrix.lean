/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.LawShortcuts
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.HX.ActZ
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.HX.Spell

/-! # Spells for sums, matrices and scalars -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Spell

variable {X Y : C.Obj}

/-- The spell of a difference of maps. -/
def sub {f g : X ⟶ₕ Y} (p : Spell f) (q : Spell g) : Spell (f-g) :=
  (p.add q.neg).move (sub_eq_add_neg _ _).symm

variable [G.Small I] [G.Small J] {A : I → C.Obj} {B : J → C.Obj}

/-- The spell of an internal sum of maps. -/
def sum {f : I → (X ⟶ₕ Y)} (p : ∀ i, Spell (f i)) (hp : Legal p := by legal) :
    Spell (Hom.sum f) :=
  (codiag _ _).comp (pi p)

/-- The spell of the map out of a product obtained by summing `f i` composed with projections. -/
def copi {f : ∀ i, A i ⟶ₕ X} (p : ∀ i, Spell (f i))
    (hA : Legal A := by legal) (hf : Legal f := by legal) (hp : Legal p := by legal) :
    Spell (Hom.copi f) :=
  sum (fun i => (p i).comp (.eval ..))

@[legal] theorem legal_sub : Legal (@sub G kx C) := by unfold sub; legal

@[legal] theorem legal_sum : Legal (@sum G kx C) := by unfold sum; legal

@[legal] theorem legal_copi : Legal (@copi G kx C) := by unfold copi; legal

/-- The spell of the block matrix map with entries `f j i`. -/
def matrix {f : ∀ j i, A i ⟶ₕ B j} (p : ∀ j i, Spell (f j i))
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hf : Legal f := by legal) (hp : Legal p := by legal) :
    Spell (Hom.matrix f) :=
  pi (fun j => copi (p j))

/-- The spell of the sum of `n` copies of the identity. -/
def copies (X : C.Obj) (n : ℕˢ) [G.Small (HFin n)] : Spell (Hom.copies X n) :=
  sum (fun _ => .id X)

/-- The spell of multiplication by the integer `a`, as a difference of copies. -/
def scalar (X : C.Obj) (a : G.Integer) : Spell (Hom.scalar X a) :=
  (copies X a.pos).sub (copies X (Scale.Integer.pos (-a)))

@[legal] theorem legal_matrix : Legal (@matrix G kx C) := by unfold matrix; legal

@[legal] theorem legal_copies : Legal (@copies G kx C) := by unfold copies; legal

@[legal] theorem legal_scalar : Legal (@scalar G kx C) := by unfold scalar; legal

/-- An integer matrix action, however generic the ambient wires, admits a spelling. -/
def actZ {D : Scale} (h : D ≤ G) (X : C.Obj) [D.Small I] [D.Small J]
    (F : D.MatZ I J) : Spell (Hom.actZ h X F) :=
  matrix (fun i j => scalar X ((F i j).widen h))

@[legal] theorem legal_actZ {D : Scale} :
    Legal (fun I J i j => @actZ G kx C I J i j D) := by unfold actZ; legal

end Spell
end OAI.NumberTheory.RankCircuits.HX
