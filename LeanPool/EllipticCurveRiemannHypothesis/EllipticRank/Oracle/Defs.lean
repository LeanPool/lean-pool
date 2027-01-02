/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oracle.Fallback

/-!
# The reward interface

A low-scale reward family comes with a single neighborhood in which _all_ of the
leaves (of all its menus) are guarded. This stronger condition enables
the optimization principle. At higher scales require constant readers
(constant in the world parameter) instead of the guard.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-- The type of observers satisfying `Ready`. -/
abbrev Eye := Observer Ready

/-- The fixed master oracle. -/
def master : Eye := has.choose

theorem spec : Spec master := has.choose_spec

/-- Some neighborhood of the master. -/
structure Site where
  /-- The predicate on eyes defining the neighborhood, which holds eventually around the master. -/
  contains : Eye → Prop
  often : master.around.Eventually contains

instance : Membership Eye Site := ⟨Site.contains⟩

/-- The site containing every observer. -/
def Site.all : Site := ⟨fun _ => True, Filter.Eventually.of_forall (fun _ => trivial)⟩

/-- The intersection of two sites. -/
def Site.inter (S T : Site) : Site :=
  ⟨fun t => t ∈ S ∧ t ∈ T, S.often.and T.often⟩

/-- Allowed score window (at low scales), asymmetric to allow large
penalties. -/
@[trop_unfold] def Guarded (x : ℝˢ) :=
  Thin x ∧ 1 ≺ₐ[max x 0] precision

/-- A read is safe for a site at scale `G`: guarded at low scales, and constant across worlds
otherwise. -/
structure Safe (S : Site) (G : Scale) (f : Read) : Prop where
  guard : Low G → ∀ t ∈ S, Guarded (t.eval f)
  const : (¬Low G) → ∀ w, master.eval f = f w

/-- Menu attaining x up to residue. Very negative leaves allowed, to
accommodate large penalties. -/
structure Offers (S : Site) {G : Scale} (m : Menu) (x : G.R) : Prop where
  safe : ∀ f ∈ m, Safe S G f
  le : ∀ f ∈ m, master.eval f ≤ₐ[G.v] x.val
  attain : ∃ f ∈ m, master.eval f =ₐ[G.v] x.val

variable {S T : Site} {G : Scale} {m : Menu} {x : G.R}

theorem Offers.shrink (o : Offers S m x) (ss : ∀ t ∈ T, t ∈ S) : Offers T m x where
  safe f h :=
    let g := o.safe f h
    ⟨fun l t ht => g.guard l t (ss t ht),g.const⟩
  le := o.le
  attain := o.attain

theorem Offers.left (o : Offers S m x) (T : Site) : Offers (S.inter T) m x :=
  o.shrink fun _ h => h.1

theorem Offers.right (o : Offers T m x) (S : Site) : Offers (S.inter T) m x :=
  o.shrink fun _ h => h.2

end Oracle

/-- A family of scores presented by internal menus of affine reads at the
master oracle. We will be able to maximize these! -/
def Reward {I : Obj} {G : Scale} (f : I → G.R) :=
  ∃ S : Oracle.Site, ∃ m : I ⟶ᵢ Oracle.Menu, ∀ i, Oracle.Offers S (m i) (f i)

/-- Has an internal family of representatives. -/
def Global {I : Obj} {G : Scale} (f : I → G.R) :=
  ∃ r : I ⟶ᵢ ℝˢ, ∀ i, r i =ₐ[G.v] (f i).val

end OAI.NumberTheory.RankCircuits.NSA
