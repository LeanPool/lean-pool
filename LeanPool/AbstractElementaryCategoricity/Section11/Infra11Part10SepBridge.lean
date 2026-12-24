/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:606-610
- step: a same-level amalgam in the working scheme `G_L` identifying the fresh tuples is a common
  type in `G_L` (the converse reading of "different types" in the bounded-testing step).
- excerpt: aec.tex 4488 "suppose two finite jointly fresh tuples b^0, b^1 have different types over
  X. Bounded testing gives a bounded tuple f from X such that D(f, b^0) ≠ D(f, b^1)."; 4338
  Definition 11.1 (arrows of `G_L`); 4426 Proposition 11.7 "with its actual system isomorphisms and
  its arrows from Definition 11.1".
- note: interpretation, not a repair (Dec 8): permitted arrows of the scheme are the arrows of
  Definition 11.1 (`GLSchemeBase.permitted_iff`); objects of the scheme at `μ` are uniform at `μ`
  (`GLSchemeBase.uniform`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- A cast of the vertex index is invisible in the total space of coordinates. -/
theorem sepb_sigma_cast {n : ℕ} {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L}
    {a b : Finset (Fin n)} (p : a = b) (z : (Y.vertex a).carrier) :
    (⟨b, castCarrier p z⟩ : Σ s, (Y.vertex s).carrier) = ⟨a, z⟩ := by
  subst p
  rfl

/-- A vertexwise map commutes with a cast of the vertex index, in the total space. -/
theorem sepb_sigma_cast_map {n : ℕ} {L : Set (Finset (Fin n))} {Y Z : GeometricSystem K n L}
    (φ : ∀ t, (Y.vertex t).carrier → (Z.vertex t).carrier)
    {a b : Finset (Fin n)} (p : a = b) (z : (Y.vertex a).carrier) :
    (⟨b, φ b (castCarrier p z)⟩ : Σ s, (Z.vertex s).carrier) = ⟨a, φ a z⟩ := by
  subst p
  rfl

/-- Reading a scheme arrow through faces that agree with a vertexwise map `φ`. -/
theorem sepb_read {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {hν : ν ∈ W.eligible} {Y : W.Object μ hμ} {Z : W.Object ν hν} {n : ℕ}
    {L : Set (Finset (Fin n))} {Gy Gz : GeometricSystem K n L}
    (FY : SchemeFace W hμ Y Gy) (FZ : SchemeFace W hν Z Gz)
    (sf : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hν Z))
    (φ : ∀ t, (Gy.vertex t).carrier → (Gz.vertex t).carrier)
    (hag : ∀ v, ∃ h : FY.vertex v = FZ.vertex v, ∀ x,
      FZ.carrier v (sf.onVertex v x) = castCarrier h (φ (FY.vertex v) (FY.carrier v x)))
    (w : S.Vertex) (y : ((W.asSystem hμ Y).obj w).carrier) :
    (⟨FZ.vertex w, FZ.carrier w (sf.onVertex w y)⟩ : Σ s, (Gz.vertex s).carrier) =
      ⟨FY.vertex w, φ _ (FY.carrier w y)⟩ := by
  obtain ⟨h, E⟩ := hag w
  rw [E]
  exact sepb_sigma_cast h _

/-- An amalgam at level `μ` in the working scheme `G_L` of two scheme arrows `X → Y0`, `X → Y1`
(read through their faces as the geometric arrows `g0`, `g1`) which identifies the two fresh
tuples is a common pointed geometric type at `μ` (`SamePointedGeometricType`). -/
theorem infra_11_10_sep_bridge {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} (X Y0 Y1 top : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
    (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
    (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1))
    (hag0 : SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0))
    (hag1 : SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1))
    (t0 : SystemArrow K S (W.asSystem hμ Y0) (W.asSystem hμ top))
    (t1 : SystemArrow K S (W.asSystem hμ Y1) (W.asSystem hμ top))
    (ht0 : W.permitted (X := Y0) (Y := top) t0) (ht1 : W.permitted (X := Y1) (Y := top) t1)
    (hcomm : ∀ v, (t0.onVertex v).comp (sf0.onVertex v) = (t1.onVertex v).comp (sf1.onVertex v))
    {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier)
    (hid : ∀ i, t0.mapOcc (freshOcc Gb Y0 labs hlabs b0 i) =
      t1.mapOcc (freshOcc Gb Y1 labs hlabs b1 i)) :
    SamePointedGeometricType D μ (Gb.P Y0) (Gb.P Y1) g0 g1 labs b0 b1 := by
  classical
  obtain ⟨h0, hh0⟩ := (Gb.permitted_iff μ μ hμ hμ Y0 top t0).1 ht0
  obtain ⟨h1, hh1⟩ := (Gb.permitted_iff μ μ hμ hμ Y1 top t1).1 ht1
  let readTop : Occurrence K S (W.asSystem hμ top) → Σ s, ((Gb.G top).vertex s).carrier :=
    fun o => ⟨(Gb.F top).vertex o.1, (Gb.F top).carrier o.1 o.2⟩
  refine ⟨Gb.G top, Gb.P top, Gb.uniform μ hμ top, h0, h1, fun t => ?_, fun i => ?_⟩
  · ext x
    obtain ⟨w, rfl⟩ := (Gb.F X).vertex.surjective t
    obtain ⟨x', rfl⟩ := ((Gb.F X).carrier w).surjective x
    have side : ∀ {Y : W.Object μ hμ}
        (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (g : GeometricArrow K (Gb.G X) (Gb.G Y)) (hag : SchemeFacesAgree g sf (Gb.F X) (Gb.F Y))
        (tt : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ top))
        (hh : PointedSystemMap (Gb.P Y) (Gb.P top))
        (hht : SchemeFacesAgreeP hh tt (Gb.F Y) (Gb.F top)),
        readTop (tt.mapOcc (sf.mapOcc ⟨w, x'⟩)) =
          ⟨(Gb.F X).vertex w, hh.onVertex _ (g.onVertex _ ((Gb.F X).carrier w x'))⟩ := by
      intro Y sf g hag tt hh hht
      refine (sepb_read (Gb.F Y) (Gb.F top) tt (fun t => hh.onVertex t) hht w
        (sf.onVertex w x')).trans ?_
      obtain ⟨h, E⟩ := hag w
      rw [E]
      exact sepb_sigma_cast_map (fun t => hh.onVertex t) h _
    have e := ((side sf0 g0 hag0 t0 h0 hh0).symm.trans
      (congrArg readTop (?_ : t0.mapOcc (sf0.mapOcc ⟨w, x'⟩) =
        t1.mapOcc (sf1.mapOcc ⟨w, x'⟩)))).trans (side sf1 g1 hag1 t1 h1 hh1)
    · exact eq_of_heq (Sigma.mk.inj e).2
    · change (⟨w, (t0.onVertex w).comp (sf0.onVertex w) x'⟩ : Occurrence K S _) =
        ⟨w, (t1.onVertex w).comp (sf1.onVertex w) x'⟩
      rw [hcomm w]
  · have fresh : ∀ {Y : W.Object μ hμ} (b : ∀ i, ((Gb.G Y).vertex (labs i)).carrier)
        (tt : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ top))
        (hh : PointedSystemMap (Gb.P Y) (Gb.P top))
        (hht : SchemeFacesAgreeP hh tt (Gb.F Y) (Gb.F top)),
        readTop (tt.mapOcc (freshOcc Gb Y labs hlabs b ⟨i⟩)) = ⟨labs i, hh.onVertex _ (b i)⟩ := by
      intro Y b tt hh hht
      refine (sepb_read (Gb.F Y) (Gb.F top) tt (fun t => hh.onVertex t) hht
        ((Gb.F Y).vertex.symm (labs i))
        (((Gb.F Y).carrier ((Gb.F Y).vertex.symm (labs i))).symm
          (castCarrier ((Gb.F Y).vertex.apply_symm_apply (labs i)).symm (b i)))).trans ?_
      rw [Equiv.apply_symm_apply ((Gb.F Y).carrier _)]
      exact sepb_sigma_cast_map (fun t => hh.onVertex t) _ _
    have e := ((fresh b0 t0 h0 hh0).symm.trans (congrArg readTop (hid ⟨i⟩))).trans
      (fresh b1 t1 h1 hh1)
    exact eq_of_heq (Sigma.mk.inj e).2

end
end AEC
