/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Acoustics.Tape
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Production
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Ore

/-! # Panels of a production -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems

namespace Production

/-- The shape `Gems.Shape z.frame.g`. -/
abbrev Shape (z : Production) := Gems.Shape z.frame.g
/-- The raw object `z.Raw z.shard` of the production. -/
abbrev Rim (z : Production) := z.Raw z.shard
/-- The pair object `z.Duo z.shard` of the production. -/
abbrev Satchel (z : Production) := z.Duo z.shard
/-- The bundle type `Bundle z.frame.C`. -/
abbrev Ore (z : Production) := Bundle z.frame.C

/-- A raw string displayed as one rim per voice. -/
structure Panel (z : Production) (S : z.Shape) where
  /-- The finite index type of the voices, one rim signal for each. -/
  T : Type
  [finite : Finite T]
  /-- The linear equivalence between the signals of `S` and families of rim signals indexed by `T`.
  -/
  read : S.Sig ≃ₗ[z.frame.g.𝕜] (T → z.Rim.Sig)

attribute [instance] Panel.finite

/-- The panel on `z.Rim` with index type `Unit` and the trivial linear equivalence. -/
abbrev soloPanel (z : Production) : z.Panel z.Rim where
  T := Unit
  read := {
    toFun := fun a _ => a
    invFun := fun f => f ()
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The panel on the product shape of copies of `z.Rim` indexed by the finite type `T`, with the
identity equivalence. -/
abbrev piPanel (z : Production) (T : Type) [Finite T] :
    z.Panel (Gems.Shape.pi (fun _ : T => z.Rim)) where
  T := T
  read := LinearEquiv.refl _ _

namespace Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)

/-- The line. A family of songs. -/
abbrev Line := p.T → z.Song z.shard

/-- The `i`-th coordinate homomorphism of the panel, the projection composed with the reading
equivalence. -/
def ear (i : p.T) : S.Hom z.Rim :=
  (LinearMap.proj i).comp p.read.toLinearMap

lemma ext {a b} (h : ∀ i, p.ear i a = p.ear i b) : a = b :=
  p.read.injective (funext h)

/-- The additive map from `p.Line` to `S.Label` applying `z.record` coordinatewise through the
reading equivalence. -/
def record : p.Line →+ S.Label where
  toFun s i := p.read.symm (fun j => z.record (s j) i)
  map_zero' := by funext; apply p.read.injective; simp; rfl
  map_add' _ _ := by funext; apply p.read.injective; simp; rfl

@[simp] lemma record_ear (j s i) :
    p.ear j (p.record s i) = z.record (s j) i :=
  congrFun (p.read.apply_symm_apply _) j

/-- The element of `p.Line` obtained by replaying each coordinate of the label `a`. -/
def replay (a : S.Label) : p.Line :=
  fun j => z.replay (fun i => p.ear j (a i))

@[simp] lemma record_replay (a) : p.record (p.replay a) = a := by
  funext; apply p.ext; simp [replay]

/-- The endomorphism of `S` obtained by applying the strut `z.strut z.shard m` in each coordinate of
the panel. -/
def strut (m : z.Beam) : S.Hom S :=
  p.read.symm.toLinearMap.comp
    (LinearMap.pi fun j => (z.strut z.shard m).comp (p.ear j))

@[simp] lemma strut_ear (m i a) :
    p.ear i (p.strut m a) = z.strut z.shard m (p.ear i a) :=
  congrFun (p.read.apply_symm_apply _) i

/-- Sock shape. One satchel per panel voice. -/
abbrev Sock : z.Shape := Gems.Shape.pi fun _ : p.T => z.Satchel

/-- Pocket at a voice. -/
abbrev pocket (j : p.T) : p.Sock.Hom z.Satchel := LinearMap.proj j

/-- Spool out a line. -/
def spool (a : z.Path) : p.Sock.Hom S :=
  p.read.symm.toLinearMap.comp (LinearMap.pi fun j => (z.channel a).comp (p.pocket j))

lemma spool_ear (a j u) :
    p.ear j (p.spool a u) = z.channel a (p.pocket j u) :=
  congrFun (p.read.apply_symm_apply _) j

lemma spool_ext {c d} (h : ∀ a, p.spool a c = p.spool a d) : c = d := by
  funext j
  apply z.channel_ext
  intro a
  have e := congrArg (p.ear j) (h a)
  rw [spool_ear, spool_ear] at e
  exact e

/-- The signal in `p.Sock.Sig` obtained from `u` by taking the left and right components through
`z.pack`. -/
def rewind (u : z.Path → S.Sig) : p.Sock.Sig := fun j =>
  ((z.pack _).symm (fun a => p.ear j (u (.inl a))),
   (z.pack _).symm (fun a => p.ear j (u (.inr a))))

lemma spool_rewind (a u) : p.spool a (p.rewind u) = u a := by
  apply p.ext
  intro j
  rw [spool_ear]
  cases a <;> rfl

/-- The linear equivalence between `p.Sock.Sig` and functions `z.Path → S.Sig`, with forward map
`p.spool` and inverse `p.rewind`. -/
def tape : p.Sock.Sig ≃ₗ[z.frame.g.𝕜] (z.Path → S.Sig) where
  toFun v a := p.spool a v
  invFun := p.rewind
  left_inv _ := p.spool_ext (fun a => p.spool_rewind a _)
  right_inv _ := funext (fun a => p.spool_rewind a _)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

lemma replay_spool (a) (b : p.Sock.Label) (j) :
    p.replay (fun i => p.spool a (b i)) j =
      z.album (fun i => p.pocket j (b i)) a :=
  congrArg z.replay (funext fun _ => p.spool_ear ..)

end Panel
end Production
end OAI.NumberTheory.EllipticRank.Casting
