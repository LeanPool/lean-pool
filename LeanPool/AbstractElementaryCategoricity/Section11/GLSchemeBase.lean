/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.GLShape

/-!
# The scheme `G_L` of Proposition 11.7, before Claim 11.10

`GLSchemeBase` is the output of Proposition 11.7 read as data: the scheme's own faces present its
objects as pointed geometric systems uniform at their level, every such system is isomorphic to
the face of an object, and the permitted arrows are the arrows of Definition 11.1. `GLSchemeData`
(Claim1111.lean) extends it by Claim 11.10 at its levels. Claim 11.10's positive-axis case is
proved on `GLSchemeBase`, so it does not presuppose itself.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The scheme `G_L` of Proposition 11.7** (aec.tex 4482: "Refine the levels using Proposition
11.7. All the one-dimensional calculus and dominated-hull results are then available for G_L.").
Its objects are read as pointed geometric systems uniform at their level by the scheme's own
faces, its arrows are the arrows of Definition 11.1 (aec.tex 4338, `PointedSystemMap`;
Proposition 11.7, aec.tex 4426: "with its actual system isomorphisms and its arrows from
Definition 11.1"; the fields are those of `proposition_11_7`), and every pointed system uniform
at an eligible level is isomorphic to the face of an object (4332; 4428 "every object at an input
level is isomorphic to its presentation"). -/
structure GLSchemeBase {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) where
  /-- The pointed geometric diagram and its vertex identifications for each eligible scheme
  object. -/
  face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L
  uniform : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), (face μ hμ X).G.UniformAt μ
  /-- Every pointed system uniform at an eligible level is isomorphic to the face of an object:
  aec.tex 4332 "The resulting scheme is denoted G_L"; 4428 "every object at an input level is
  isomorphic to its presentation". The isomorphism is pointed, bijective at every vertex, and
  carries the chosen pieces onto the chosen pieces (it has an inverse arrow,
  `GeometricArrow.exists_inverse`). Objects form a `Type u` coding the text's classes `C_µ`
  (Definition 5.2), while the systems form a proper class, so literal equality is not asked. -/
  realize : ∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L) (PG : G.IsPointed D),
    G.UniformAt μ →
    ∃ (X : W.Object μ hμ) (φ : GeometricArrow K G (face μ hμ X).G),
      φ.IsPointed PG (face μ hμ X).PG ∧ (∀ t, Function.Bijective (φ.onVertex t)) ∧
      ∀ s (hs : s ∈ L), φ.onVertex s '' G.piece s hs = (face μ hμ X).G.piece s hs
  /-- Permitted arrows are the arrows of Definition 11.1 (aec.tex 4338, partitions not named). -/
  permitted_iff : ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ)
    (Y : W.Object ν hν) (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
    W.permitted (X := X) (Y := Y) sf ↔
      ∃ f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG,
        SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F
  /-- Every arrow of Definition 11.1 between objects is a scheme arrow. -/
  arrow_exists : ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ)
    (Y : W.Object ν hν) (f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG),
    ∃ sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y),
      SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F

namespace GLSchemeBase
variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The pointed geometric system of an object. -/
abbrev G (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X : W.Object μ hμ) : GeometricSystem K n L := (Gb.face μ hμ X).G
/-- Its face. -/
abbrev F (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X : W.Object μ hμ) : SchemeFace W hμ X (Gb.G X) := (Gb.face μ hμ X).F
/-- Its pointing. -/
abbrev P (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X : W.Object μ hμ) : (Gb.G X).IsPointed D := (Gb.face μ hμ X).PG

end GLSchemeBase

end
end AEC
