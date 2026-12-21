/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.GeometricSystem
public import LeanPool.AbstractElementaryCategoricity.Section11.JointFreshness
public import LeanPool.AbstractElementaryCategoricity.Section10.ProductAxioms
public import LeanPool.AbstractElementaryCategoricity.Section10.PointedModel
public import LeanPool.AbstractElementaryCategoricity.Section10.FixedDiagram

/-! # Pointed system -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Definition 11.1, pointed form.** A geometric system *of the minimal type `D`*: every
vertex is a pointed model (a strong copy of `M₀` with diagram `Δ`, compatible along the
inclusions), `P(X_t)` is the point set of `D`, independence is the finite independence of
Definition 10.3, the pieces are pairwise disjoint in the top and their union is independent there
(a partition of a basis). Uniformity (`|H_s| = μ`) is the separate predicate
`GeometricSystem.UniformAt`.

The bare `GeometricSystem` leaves `indep`, `inP` and the pieces unconstrained, which made
Proposition 11.6 degenerate and Claims 11.10, 11.13 and Theorem 11.9 false
(`AEC.Audit.claim_11_10_arbitrary_false`, `claim_11_13_false`, `theorem_11_9_arbitrary_false`).

INTERPRETATION (Dec 15), the fixed diagram: aec.tex 4017 "models with a distinguished strong copy
of M₀ whose enumeration has diagram ∆"; 4015 "Fix the stabilized diagram ∆ of this entire
enumeration". The field `root_diagram` (`MinimalData.HasDiagram`, `Section10/FixedDiagram.lean`)
carries it. The older field `copy_delta` is the legacy invariant `MinimalData.Delta`, constructed as
`True` in Proposition 10.2; it is kept only for the Section 10 `PointedModel` interface and carries
no content for the minimal data of Proposition 10.2. -/
structure GeometricSystem.IsPointed {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) where
  /-- The compatible distinguished embedding of the minimal base in each face. -/
  copy : ∀ t, Language.Embedding K.τ D.M0.carrier (X.vertex t).carrier
  copy_strong : ∀ t, K.Strong (copy t)
  copy_delta : ∀ t, D.Delta (X.vertex t) (copy t)
  copy_comm : ∀ {s t : Finset (Fin n)} (h : s ⊆ t), (X.le h).comp (copy s) = copy t
  inP_eq : ∀ t, X.inP t = {x | InPointSet D (X.vertex t) (copy t) x}
  indep_eq : ∀ t (S : Set (X.vertex t).carrier), X.indep t S ↔ pointIndep D (X.vertex t) (copy t) S
  piece_disjoint : ∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t →
    Disjoint (X.le (Finset.subset_univ s) '' X.piece s hs)
      (X.le (Finset.subset_univ t) '' X.piece t ht)
  piece_indep : ∀ F : Set (X.vertex Finset.univ).carrier, F.Finite →
    F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ X.piece s hs ∧ X.le (Finset.subset_univ s) z = y} →
    pointIndep D (X.vertex Finset.univ) (copy Finset.univ) F
  /-- The enumeration of the distinguished copy of M₀ has the fixed diagram ∆ (aec.tex 4017
  "models with a distinguished strong copy of M₀ whose enumeration has diagram ∆"; 4268 "a
  family (X_t : t ⊆ A) of pointed models"). Stated at the root; every vertex receives the root
  strongly over the copy, so every vertex has ∆ (`GeometricSystem.IsPointed.diagram`). -/
  root_diagram : D.HasDiagram (X.vertex ∅) (copy ∅)

/-- Every vertex of a pointed system has the fixed diagram ∆: the root carries it, and the
inclusion of the root is strong over the copies. -/
theorem GeometricSystem.IsPointed.diagram {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (t : Finset (Fin n)) : D.HasDiagram (X.vertex t) (PX.copy t) :=
  PX.root_diagram.of_strong_eq (X.le (Finset.empty_subset t)) (X.inK ∅) (X.inK t)
    (X.le_strong _) (PX.copy_comm _)

/-- A geometric system is uniform at level `μ` (Definition 11.1): its level is `μ` and every
active piece has rank `μ`. Section 14 systems carry a cardinal assignment instead. -/
def GeometricSystem.UniformAt {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (μ : Cardinal.{u}) : Prop :=
  X.level = μ ∧ ∀ s (hs : s ∈ L), X.pieceRank s hs = μ

/-- An arrow of pointed geometric systems preserves the copies of `M₀` pointwise. -/
def GeometricArrow.IsPointed {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (f : GeometricArrow K X Y) : Prop :=
  ∀ t, (f.onVertex t).comp (PX.copy t) = PY.copy t


/-- `R` is a witnessing partition of `X` (Definition 11.1): the pieces are disjoint in the top,
their union is independent there, and every `P(X_t)` is the closure of the pieces below `t`.
aec.tex 4332: "The basis partition witnesses the definition; it is not named in the system
structure." -/
def GeometricSystem.IsWitnessingPartition {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) : Prop :=
  (∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t →
    Disjoint (X.le (Finset.subset_univ s) '' R s hs) (X.le (Finset.subset_univ t) '' R t ht)) ∧
  (∀ F : Set (X.vertex Finset.univ).carrier, F.Finite →
    F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ R s hs ∧ X.le (Finset.subset_univ s) z = y} →
    X.indep Finset.univ F) ∧
  ∀ t, X.inP t = PointClosureOf (X.indep t)
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ R s hs ∧ X.le hst z = y}

/-- The named pieces of a pointed system are a witnessing partition. -/
theorem GeometricSystem.IsPointed.piece_witnessing {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L}
    (PX : X.IsPointed D) : X.IsWitnessingPartition X.piece :=
  ⟨PX.piece_disjoint, fun F hF hsub => (PX.indep_eq _ F).mpr (PX.piece_indep F hF hsub),
    X.span⟩

/-- **An arrow of `G_L` as in the paper** (aec.tex 4338): "An arrow X → Y is a commuting family
of pointed strong embeddings for which a witnessing partition for X extends to a witnessing
partition for Y." The partitions are not the named pieces (aec.tex 4332). `GeometricArrow`
additionally carries the named pieces into the named pieces; it is the arrow used once pieces
have been chosen ("Choose pieces of X, extend them to pieces of Y", Theorem 11.9(2)). Types
over a base are computed with these maps. -/
structure PointedSystemMap {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) where
  /-- The component language embedding of the pointed map at each vertex. -/
  onVertex : ∀ t, Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier
  onVertex_strong : ∀ t, K.Strong (onVertex t)
  comm : ∀ {s t : Finset (Fin n)} (h : s ⊆ t),
    (onVertex t).comp (X.le h) = (Y.le h).comp (onVertex s)
  pointed : ∀ t, (onVertex t).comp (PX.copy t) = PY.copy t
  extends_witness : ∃ (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier),
    X.IsWitnessingPartition R ∧ Y.IsWitnessingPartition Q ∧
      ∀ s (hs : s ∈ L), onVertex s '' R s hs ⊆ Q s hs

/-- `G_L` is categorical at `μ`: any two pointed systems uniform at `μ` are isomorphic in `G_L`,
by an arrow of `G_L` (`PointedSystemMap`, Definition 11.1, aec.tex 4338) that is bijective at every
vertex.

aec.tex 447 "The class is categorical in κ if it has a model of cardinality κ and all its models of
that cardinality are isomorphic"; Theorem 11.9(1), 4471 "an isomorphism e_∅ : X_∅ ≃ Y_∅ and
arbitrary bijections between the chosen nonroot pieces of X and Y extend to a system isomorphism
X ≃ Y. In particular G_L is categorical at these levels"; Prop 11.7, 4426 "with its actual system
isomorphisms and its arrows from Definition 11.1".

**Interpretation, not a repair of the English proof (Dec 8).** The isomorphism is an isomorphism of
`G_L`, whose objects do not name a basis partition (4332 "The basis partition witnesses the
definition; it is not named in the system structure"). The former version asked for a
piece-preserving `GeometricArrow`, i.e. an isomorphism carrying the chosen pieces of `X` into the
chosen pieces of `Y`; Theorem 11.9(1) does not give that, since the prescribed root isomorphism is
arbitrary and the proof replaces the target root basis instead (4480 "If an auxiliary root basis
has been chosen, replace the target root basis by its image under the prescribed root isomorphism;
Lemma 11.4 permits that replacement"). The inverse of a vertex-bijective arrow is again an arrow
(Lemma 11.4: the image of a witnessing partition is one), so this is the paper's isomorphism. -/
def GLCategoricalAt {K : AbstractElementaryClass.{u}} (D : MinimalData K) (n : ℕ)
    (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt μ → Y.UniformAt μ →
    ∃ f : PointedSystemMap PX PY, ∀ t, Function.Bijective (f.onVertex t)

/-- Same type of finite labeled tuples over `X` in the scheme `G_L` at level `μ`: a pair of
arrows of `G_L` (`PointedSystemMap`, partitions not named, aec.tex 4338) into a common pointed
system *uniform at `μ`* identifies them and commutes with the inclusions of `X`. aec.tex 4486:
"Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or
type identification over that base already fixes the point."

**Interpretation, not a repair (Dec 8).** The common system is an object of `G_L` at the level:
Claim 11.10's "have the same type over X" (4484) is a type of the scheme `G_L` (4332 "At uniform
level µ we require |H_s| = µ for every s ∈ L. The resulting scheme is denoted G_L"; 4482 "Refine
the levels using Proposition 11.7"; the proof works "at level µ", 4494 "Build a tree of extensions
of X at level µ"). The former version allowed an arbitrary pointed system, which is not an
object of the scheme, so the type could not be read in `G_L` (`infra_11_11_type_bridge`). -/
def SamePointedGeometricType {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (μ : Cardinal.{u}) {n : ℕ} {L : Set (Finset (Fin n))}
    {k : ℕ} {X Y0 Y1 : GeometricSystem K n L} (P0 : Y0.IsPointed D) (P1 : Y1.IsPointed D)
    (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1) (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
    (b1 : ∀ i, (Y1.vertex (labs i)).carrier) : Prop :=
  ∃ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D), Z.UniformAt μ ∧ ∃
    (g0 : PointedSystemMap P0 PZ) (g1 : PointedSystemMap P1 PZ),
    (∀ t, (g0.onVertex t).comp (f0.onVertex t) = (g1.onVertex t).comp (f1.onVertex t)) ∧
    ∀ i, g0.onVertex (labs i) (b0 i) = g1.onVertex (labs i) (b1 i)

end
end AEC
