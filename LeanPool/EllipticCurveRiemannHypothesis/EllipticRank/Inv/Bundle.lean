/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Block

/-! # Bundles of keys realizing shapes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {g : Grid} {α β K I : Shape g}

/-- A lot of keys, presented on one shape.
`coords` unpacks a signal into the constituent signals by invertible wiring. -/
structure Bundle (C : Catalog g) (α : Shape g) where
  /-- The list of slots carrying catalog keys that make up the bundle. -/
  l : SlotList C.Key
  /-- The isomorphism from the shape `α` to the shape of the key list, unpacking a signal into its
  constituents. -/
  coords : α.Iso (l.bundle C)

variable {C : Catalog g} {ι : Type} [Fintype ι]

/-- The bundle of a slot list of keys, with identity coordinates. -/
@[implicit_reducible] def SlotList.wrap (C : Catalog g) (l : SlotList C.Key) : Bundle C
    (l.bundle C) :=
  ⟨l, .refl _ _⟩

namespace Bundle

theorem vol (x : Bundle C α) :
    α.vol = ∑ j, (C.shape (x.l.slot j)).vol := by
  rw [Shape.vol_eq_of_iso x.coords, SlotList.vol_bundle]

/-- The catalog slot list of the keys of a bundle. -/
@[implicit_reducible] def slots (x : Bundle C α) : SlotList C.Slot := x.l.map .key

/-- A context where queries directly use the full label on shape α. -/
@[implicit_reducible] def ctx (x : Bundle C α) : Ctx C.Sym where
  toSlotList := x.slots
  Ω := α.Label
  symbols := (Equiv.arrowCongr (.refl _) x.coords.toEquiv).trans (x.l.lot C).symbols

@[simp] theorem sym (x : Bundle C α) (j : x.l.I) (u : α.Label) (r) :
    x.ctx.sym j u r = x.coords (u r) j := rfl

/-- Change of view to another shape via wiring. -/
@[implicit_reducible] def turn (x : Bundle C α) (e : α.Iso β) : Bundle C β :=
  ⟨x.l, e.symm.trans x.coords⟩

@[simp] theorem turn_coords (x : Bundle C α) (e : α.Iso β) (v : β.Sig) :
    (x.turn e).coords v = x.coords (e.symm v) := rfl

/-- The bundle consisting of the single key `k`. -/
@[implicit_reducible] def single (C : Catalog g) (k : C.Key) : Bundle C (C.shape k) where
  l := .single k
  coords := {
    toFun u _ := u, invFun v := v ()
    left_inv _ := rfl, right_inv _ := rfl
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

@[simp] theorem single_coords (C : Catalog g) (k : C.Key) (u) (j) :
    (single C k).coords u j = u := rfl

/-- The product of two bundles. -/
@[implicit_reducible] def prod (x : Bundle C α) (y : Bundle C β) : Bundle C (α.prod β) where
  l := x.l.prod y.l
  coords := (x.coords.prodCongr y.coords).trans <|
    LinearEquiv.symm (LinearEquiv.sumPiEquivProdPi g.𝕜 _ _
      (fun j => (C.shape ((x.l.prod y.l).slot j)).Sig))

@[simp] theorem prod_coords_inl (x : Bundle C α) (y : Bundle C β) (u) (j) :
    (x.prod y).coords u (.inl j) = x.coords u.1 j := rfl

@[simp] theorem prod_coords_inr (x : Bundle C α) (y : Bundle C β) (u) (j) :
    (x.prod y).coords u (.inr j) = y.coords u.2 j := rfl

variable {γ : ι → Shape g}

/-- The product of a family of bundles. -/
@[implicit_reducible] def pi (z : ∀ i, Bundle C (γ i)) : Bundle C (Shape.pi γ) where
  l := SlotList.pi fun i => (z i).l
  coords := (LinearEquiv.piCongrRight fun i => (z i).coords).trans
    (LinearEquiv.piCurry g.𝕜 (fun i j => (C.shape ((z i).l.slot j)).Sig)).symm

@[simp] theorem pi_coords (z : ∀ i, Bundle C (γ i)) (u) (s) :
    (pi z).coords u s = (z s.1).coords (u s.1) s.2 := rfl

/-- The empty bundle on the empty shape. -/
@[implicit_reducible] def nil (C : Catalog g) : Bundle C (Shape.empty g) where
  l := .nil _
  coords := {
    toFun _ := fun x => Empty.elim x
    invFun _ := fun x => Empty.elim x
    left_inv _ := funext fun x => Empty.elim x
    right_inv _ := funext fun x => Empty.elim x
    map_add' _ _ := funext fun x => Empty.elim x
    map_smul' _ _ := funext fun x => Empty.elim x }

/-- An exact read from a bundle. -/
@[implicit_reducible] def read (x : Bundle C α) (d : ℝ) {Λ : Type} (f : α.Label → Λ) {P : Ports} :
    Block C.Sym P := ⟨x.ctx, 0, Test.exact d f⟩

/-- Read the image projection; whole bundle starts at s. -/
@[implicit_reducible] def proj (x : Bundle C (K.prod I)) (s d : ℝ) {P : Ports} : Block C.Sym P :=
  ⟨x.ctx, fun _ => s, Test.exact d (fun u r => (u r).2)⟩

end Bundle

namespace Db

variable {S : Clock}

/-- Entropy (block price: cold, starts 0, exact read at depth 1) of full label. -/
def full (p : Db C.Sym S) (x : Bundle C α) : ℝ := p.ent x.ctx id

/-- Entropy of label difference. Two separate copies even if `x = y`! -/
def diff (p : Db C.Sym S) (x y : Bundle C α) : ℝ :=
  p.ent (x.prod y).ctx (fun u r => (u r).1 - (u r).2)

/-- The cost under `p` of the block given by the difference of the two components of `x`. -/
def proj (p : Db C.Sym S) (x : Bundle C (K.prod I)) : ℝ :=
  p.cost none (x.proj 0 1)

/-- Weighted rebate for a split. -/
def rebate (p : Db C.Sym S) (B : ℝ) (x : Bundle C (K.prod I)) : ℝ :=
  ∑ v : S.V, S.wt v * (p.cost none (x.proj 0 B) - p.cost (some v) (x.proj 0 B))

/-- Mixed entropy with kernel. -/
def minusK (p : Db C.Sym S) (x : Bundle C (K.prod I)) (k : Bundle C K) : ℝ :=
  p.ent (x.prod k).ctx (fun u r => (u r).1 - ((u r).2,0))

/-- Mixed entropy with image. -/
def minusI (p : Db C.Sym S) (i : Bundle C I) (x : Bundle C (K.prod I)) : ℝ :=
  p.ent (i.prod x).ctx (fun u r => (u r).1 - (u r).2.2)

end Db

end OAI.NumberTheory.EllipticRank.Gems
