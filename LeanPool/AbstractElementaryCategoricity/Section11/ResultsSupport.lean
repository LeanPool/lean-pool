/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.EmptiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section11.GeometricSystem
public import LeanPool.AbstractElementaryCategoricity.Section11.LargestActiveLabel
public import LeanPool.AbstractElementaryCategoricity.Section11.JointFreshness
public import LeanPool.AbstractElementaryCategoricity.Section11.Repiece
public import LeanPool.AbstractElementaryCategoricity.Section11.PointedSystem
public import LeanPool.AbstractElementaryCategoricity.Section5.Results
public import LeanPool.AbstractElementaryCategoricity.Section6.Results

/-! # Results support -/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A scheme object read as a geometric system, vertex by vertex. -/
structure SchemeFace {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
    {n : ℕ} {L : Set (Finset (Fin n))} (G : GeometricSystem K n L) where
  /-- Identify the vertices of the scheme shape with the finite cube faces. -/
  vertex : S.Vertex ≃ Finset (Fin n)
  /-- The carrier equivalence matching the scheme model at a vertex with its geometric face. -/
  carrier : ∀ v, ((W.asSystem hμ X).obj v).carrier ≃ (G.vertex (vertex v)).carrier

/-- **Proposition 11.7** ("with its actual system isomorphisms and its arrows from Definition
11.1"): the scheme's own presentation of an object `X` as a pointed geometric system. -/
structure GLFace {K : AbstractElementaryClass.{u}} (D : MinimalData K) {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
    (n : ℕ) (L : Set (Finset (Fin n))) where
  /-- The geometric system representing the scheme object. -/
  G : GeometricSystem K n L
  /-- The pointed structure on that representing system. -/
  PG : G.IsPointed D
  /-- The correspondence between the scheme diagram and the pointed geometric presentation. -/
  F : SchemeFace W hμ X G

/-- The scheme occurrence of a geometric coordinate. -/
def SchemeFace.toOccurrence {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L}
    (F : SchemeFace W hμ X G) (c : Coordinate G) :
    Occurrence K S (W.asSystem hμ X) :=
  ⟨F.vertex.symm c.label,
    (F.carrier (F.vertex.symm c.label)).symm
      (castCarrier (F.vertex.apply_symm_apply c.label).symm c.val)⟩

/-- The scheme arrow and the geometric arrow are the same map of vertices. -/
def SchemeFacesAgree {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {n : ℕ} {L : Set (Finset (Fin n))}
    {Gx Gy : GeometricSystem K n L} (f : GeometricArrow K Gx Gy)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (Fx : SchemeFace W hμ X Gx) (Fy : SchemeFace W hν Y Gy) : Prop :=
  ∀ v, ∃ h : Fx.vertex v = Fy.vertex v, ∀ x,
    Fy.carrier v (sf.onVertex v x) =
      castCarrier h (f.onVertex (Fx.vertex v) (Fx.carrier v x))

/-- The scheme arrow and an arrow of `G_L` in the sense of Definition 11.1 (aec.tex 4338, a
`PointedSystemMap`: the witnessing partitions are not named) are the same map of vertices. -/
def SchemeFacesAgreeP {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {Gx Gy : GeometricSystem K n L} {PX : Gx.IsPointed D}
    {PY : Gy.IsPointed D} (f : PointedSystemMap PX PY)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (Fx : SchemeFace W hμ X Gx) (Fy : SchemeFace W hν Y Gy) : Prop :=
  ∀ v, ∃ h : Fx.vertex v = Fy.vertex v, ∀ x,
    Fy.carrier v (sf.onVertex v x) =
      castCarrier h (f.onVertex (Fx.vertex v) (Fx.carrier v x))


end
end AEC
