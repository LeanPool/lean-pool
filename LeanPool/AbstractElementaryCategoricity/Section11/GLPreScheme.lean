/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.GLShape
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115

/-!
# The geometric pre-scheme for Proposition 11.7

This is the object/arrow part of the working scheme, before constructing its template and
diagrams. The underlying system and permitted arrows are derived from the geometric faces,
not independent data that could describe a different scheme.
-/

@[expose] public section

namespace AEC
section

universe u
open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- Read the vertex models and face inclusions of a geometric system as a diagram. -/
def GeometricSystem.asSystem (G : GeometricSystem K n L) : SystemObject K (glShape n) where
  obj v := G.vertex v.down
  inK v := G.inK v.down
  edge h := G.le h
  edge_strong h := G.le_strong h

/-- Read the component embeddings of a pointed map as a system arrow. -/
def PointedSystemMap.toSystemArrow {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (f : PointedSystemMap PX PY) :
    SystemArrow K (glShape n) X.asSystem Y.asSystem where
  onVertex v := f.onVertex v.down
  onVertex_strong v := f.onVertex_strong v.down
  comm h := f.comm h

/-- Small representatives for pointed uniform systems, with Lemma 11.5's structural laws. -/
structure GLPreScheme (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) where
  /-- The cardinals supporting pointed geometric systems in the preliminary scheme. -/
  eligible : Set Cardinal.{u}
  eligible_unbounded : ∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ eligible
  eligible_infinite : ∀ μ ∈ eligible, ℵ₀ ≤ μ
  /-- The type of preliminary scheme objects at an eligible cardinal. -/
  Object : ∀ μ, μ ∈ eligible → Type u
  /-- The geometric system associated with a preliminary scheme object. -/
  face : ∀ {μ} (hμ : μ ∈ eligible), Object μ hμ → GeometricSystem K n L
  /-- The distinguished pointed structure on the associated geometric system. -/
  point : ∀ {μ} (hμ : μ ∈ eligible) (X : Object μ hμ), (face hμ X).IsPointed D
  nonempty : ∀ μ (hμ : μ ∈ eligible), Nonempty (Object μ hμ)
  uniform : ∀ {μ} (hμ : μ ∈ eligible) (X : Object μ hμ), (face hμ X).UniformAt μ
  vertex_card : ∀ {μ} (hμ : μ ∈ eligible) (X : Object μ hμ) t,
    Model.card ((face hμ X).vertex t) = μ
  realize : ∀ μ (hμ : μ ∈ eligible) (G : GeometricSystem K n L) (PG : G.IsPointed D),
    G.UniformAt μ →
    ∃ (X : Object μ hμ) (φ : GeometricArrow K G (face hμ X)),
      φ.IsPointed PG (point hμ X) ∧ (∀ t, Function.Bijective (φ.onVertex t)) ∧
      ∀ s (hs : s ∈ L), φ.onVertex s '' G.piece s hs = (face hμ X).piece s hs
  composition : ∀ μ ∈ eligible, Lemma115Comp D n L μ
  coherence : ∀ μ ∈ eligible, Lemma115Coherence D n L μ

namespace GLPreScheme

variable (P : GLPreScheme D n L)

/-- Read a preliminary scheme object's geometric diagram as a system of models. -/
abbrev asSystem {μ} (hμ : μ ∈ P.eligible) (X : P.Object μ hμ) : SystemObject K (glShape n) :=
  (P.face hμ X).asSystem

/-- The system arrows that arise from permitted comparisons of the pointed geometric systems. -/
def permitted {μ ν} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible}
    (X : P.Object μ hμ) (Y : P.Object ν hν)
    (sf : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hν Y)) : Prop :=
  ∃ f : PointedSystemMap (P.point hμ X) (P.point hν Y), f.toSystemArrow = sf

/-- Whether a system arrow is an isomorphism respecting the geometric and pointed data. -/
def IsStructIso {μ} {hμ : μ ∈ P.eligible} (X Y : P.Object μ hμ)
    (sf : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)) : Prop :=
  P.permitted X Y sf ∧ ∀ v, Function.Bijective (sf.onVertex v)

theorem permitted_iff {μ ν} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible}
    (X : P.Object μ hμ) (Y : P.Object ν hν)
    (sf : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hν Y)) :
    P.permitted X Y sf ↔
      ∃ f : PointedSystemMap (P.point hμ X) (P.point hν Y),
        ∀ t, f.onVertex t = sf.onVertex ⟨t⟩ := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, fun _ => rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, SystemArrow.ext fun v => hf v.down⟩

theorem arrow_exists {μ ν} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible}
    {X : P.Object μ hμ} {Y : P.Object ν hν}
    (f : PointedSystemMap (P.point hμ X) (P.point hν Y)) :
    ∃ sf : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hν Y),
      P.permitted X Y sf ∧ ∀ t, sf.onVertex ⟨t⟩ = f.onVertex t :=
  ⟨f.toSystemArrow, ⟨f, rfl⟩, fun _ => rfl⟩

theorem permitted_refl {μ} {hμ : μ ∈ P.eligible} (X : P.Object μ hμ) :
    P.permitted X X (SystemArrow.refl (P.asSystem hμ X)) := by
  let G := P.face hμ X
  let f : PointedSystemMap (P.point hμ X) (P.point hμ X) :=
    { onVertex := fun t => Language.Embedding.refl K.τ (G.vertex t).carrier
      onVertex_strong := fun t => K.strong_refl _ (G.inK t)
      comm := fun _ => by ext; rfl
      pointed := fun _ => by ext; rfl
      extends_witness := ⟨G.piece, G.piece, (P.point hμ X).piece_witnessing,
        (P.point hμ X).piece_witnessing, fun _ _ => by
          rintro _ ⟨x, hx, rfl⟩; exact hx⟩ }
  exact ⟨f, SystemArrow.ext fun _ => rfl⟩


theorem comp {μ ν ρ} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible}
    {hρ : ρ ∈ P.eligible} {X : P.Object μ hμ} {Y : P.Object ν hν} {Z : P.Object ρ hρ}
    (f : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hν Y))
    (g : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hρ Z))
    (hf : P.permitted X Y f) (hg : P.permitted Y Z g) :
    P.permitted X Z (SystemArrow.comp f g) := by
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨g', rfl⟩ := hg
  obtain ⟨h, hh⟩ := P.composition μ hμ _ _ _ _ _ _ (P.uniform hμ X) f' g'
  exact ⟨h, SystemArrow.ext fun v => hh v.down⟩

theorem coherent {μ ν ρ} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible}
    {hρ : ρ ∈ P.eligible} {X : P.Object μ hμ} {Y : P.Object ν hν} {Z : P.Object ρ hρ}
    (xy : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hν Y))
    (xz : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hρ Z))
    (yz : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hρ Z))
    (hxz : P.permitted X Z xz) (hyz : P.permitted Y Z yz)
    (hcomp : ∀ v, (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v) :
    P.permitted X Y xy := by
  obtain ⟨f, rfl⟩ := hxz
  obtain ⟨g, rfl⟩ := hyz
  have hpoint t : (xy.onVertex ⟨t⟩).comp ((P.point hμ X).copy t) =
      (P.point hν Y).copy t := by
    ext m
    apply (g.onVertex t).injective
    have hc := DFunLike.congr_fun (hcomp ⟨t⟩) ((P.point hμ X).copy t m)
    exact hc.trans ((DFunLike.congr_fun (f.pointed t) m).trans
      (DFunLike.congr_fun (g.pointed t) m).symm)
  obtain ⟨i, hi⟩ := P.coherence μ hμ _ _ _ _ _ _ (P.uniform hμ X) f g
    (fun t => xy.onVertex ⟨t⟩) (fun h => xy.comm h) hpoint (fun t => hcomp ⟨t⟩)
  exact ⟨i, SystemArrow.ext fun v => hi v.down⟩

end GLPreScheme
end
end AEC
