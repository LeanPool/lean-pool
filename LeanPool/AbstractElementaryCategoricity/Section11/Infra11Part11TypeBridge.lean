/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111

/-!
- result: Claim 11.11 (Free lifts preserve freshness), inside Theorem 11.9's proof
- step: a type identification of pointed geometric systems over the base is a Galois-type
  identification in the scheme `G_L`.
- excerpt: aec.tex 4486 "Types in the pointed scheme over a whole pointed base are the underlying
  K-types: an amalgam or type identification over that base already fixes the point." The arrows
  of `G_L` are the pointed geometric arrows (Proposition 11.7, 4426 "with its actual system
  isomorphisms and its arrows from Definition 11.1").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Two transports along vertex-label equalities, through two composable vertex maps. -/
theorem infra_11_11_bridge_cast {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Gx Gy0 Gy1 Gz : GeometricSystem K n L}
    (g0 : ∀ t, (Gx.vertex t).carrier → (Gy0.vertex t).carrier)
    (g1 : ∀ t, (Gx.vertex t).carrier → (Gy1.vertex t).carrier)
    (h0 : ∀ t, (Gy0.vertex t).carrier → (Gz.vertex t).carrier)
    (h1 : ∀ t, (Gy1.vertex t).carrier → (Gz.vertex t).carrier)
    (hc : ∀ t y, h0 t (g0 t y) = h1 t (g1 t y)) {a b0 b1 c : Finset (Fin n)}
    (e0 : a = b0) (e0' : b0 = c) (e1 : a = b1) (e1' : b1 = c) (y : (Gx.vertex a).carrier) :
    castCarrier e0' (h0 b0 (castCarrier e0 (g0 a y))) =
      castCarrier e1' (h1 b1 (castCarrier e1 (g1 a y))) := by
  subst e0 e0' e1
  exact hc a y

/-- A scheme arrow agreeing with a vertex map `φ` of the faces carries the scheme occurrence of a
coordinate to the scheme occurrence of its image. -/
theorem infra_11_11_occ_map {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {Y : W.Object μ hμ} {Z : W.Object ν hν} {n : ℕ} {L : Set (Finset (Fin n))}
    {GY GZ : GeometricSystem K n L} (FY : SchemeFace W hμ Y GY) (FZ : SchemeFace W hν Z GZ)
    (sf : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hν Z))
    (φ : ∀ t, (GY.vertex t).carrier → (GZ.vertex t).carrier)
    (hag : ∀ v, ∃ h : FY.vertex v = FZ.vertex v, ∀ x,
      FZ.carrier v (sf.onVertex v x) = castCarrier h (φ (FY.vertex v) (FY.carrier v x)))
    (c : Coordinate GY) :
    (⟨(FY.toOccurrence c).1, sf.onVertex (FY.toOccurrence c).1 (FY.toOccurrence c).2⟩ :
      Occurrence K S (W.asSystem hν Z)) = FZ.toOccurrence ⟨c.label, c.active, φ c.label c.val⟩ := by
  obtain ⟨l, hl, val⟩ := c
  obtain ⟨w, rfl⟩ : ∃ w, FY.vertex w = l := ⟨FY.vertex.symm l, FY.vertex.apply_symm_apply l⟩
  obtain ⟨h, hx⟩ := hag w
  have e1 : FY.vertex.symm (FY.vertex w) = w := FY.vertex.symm_apply_apply w
  have e2 : FZ.vertex.symm (FY.vertex w) = w := by rw [h]; exact FZ.vertex.symm_apply_apply w
  have key : ∀ (w1 w2 : S.Vertex) (p1 : FY.vertex w = FY.vertex w1)
      (p2 : FY.vertex w = FZ.vertex w2), w1 = w → w2 = w →
      HEq (sf.onVertex w1 ((FY.carrier w1).symm (castCarrier p1 val)))
        ((FZ.carrier w2).symm (castCarrier p2 (φ (FY.vertex w) val))) := by
    intro w1 w2 p1 p2 h1 h2
    subst h1 h2
    apply heq_of_eq
    apply (FZ.carrier _).injective
    rw [Equiv.apply_symm_apply, hx, Equiv.apply_symm_apply]
    rfl
  exact Sigma.ext (e1.trans e2.symm) (key _ _ _ _ e1 e2)

/-- Claim 11.10's pointed type identification, read in the scheme `G_L`. -/
theorem infra_11_11_type_bridge (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gd.G X) (Gd.G Y0)) (g1 : GeometricArrow K (Gd.G X) (Gd.G Y1))
    (_hp0 : g0.IsPointed (Gd.P X) (Gd.P Y0)) (_hp1 : g1.IsPointed (Gd.P X) (Gd.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gd.F X) (Gd.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gd.F X) (Gd.F Y1))
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gd.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gd.G Y1).vertex (labs i)).carrier)
    (h : SamePointedGeometricType D μ (Gd.P Y0) (Gd.P Y1) g0 g1 labs b0 b1)
    {ι : Type u} (ix : ι → Fin k) :
    SameGaloisType
      (asTuple sf0 hf0 (fun j : ι =>
        (Gd.F Y0).toOccurrence (⟨labs (ix j), hlabs (ix j), b0 (ix j)⟩ : Coordinate (Gd.G Y0))))
      (asTuple sf1 hf1 (fun j : ι =>
        (Gd.F Y1).toOccurrence (⟨labs (ix j), hlabs (ix j), b1 (ix j)⟩ : Coordinate (Gd.G Y1))))
      (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨Z, PZ, hZu, h0Z, h1Z, hcommZ, hbZ⟩ := h
  -- the common system is isomorphic to the face of an object of `G_L` (aec.tex 4332; 4428 "every
  -- object at an input level is isomorphic to its presentation"), its maps are scheme arrows (4338)
  obtain ⟨Zw, φ, hφp, hφb, hφo⟩ := Gd.realize μ hμ Z PZ hZu
  obtain ⟨h0, hh0⟩ := PointedSystemMap.exists_comp_iso h0Z φ hφp hφb hφo
  obtain ⟨h1, hh1⟩ := PointedSystemMap.exists_comp_iso h1Z φ hφp hφb hφo
  have hcomm : ∀ t, (h0.onVertex t).comp (g0.onVertex t) =
    (h1.onVertex t).comp (g1.onVertex t) := by
    intro t
    rw [hh0, hh1, Language.Embedding.comp_assoc, Language.Embedding.comp_assoc, hcommZ t]
  have hb : ∀ i, h0.onVertex (labs i) (b0 i) = h1.onVertex (labs i) (b1 i) := by
    intro i
    rw [hh0, hh1, Language.Embedding.comp_apply, Language.Embedding.comp_apply, hbZ i]
  obtain ⟨sf0', hag0⟩ := Gd.arrow_exists μ μ hμ hμ Y0 Zw h0
  obtain ⟨sf1', hag1⟩ := Gd.arrow_exists μ μ hμ hμ Y1 Zw h1
  refine ⟨μ, hμ, Zw, sf0', sf1', (Gd.permitted_iff μ μ hμ hμ Y0 Zw sf0').2 ⟨h0, hag0⟩,
    (Gd.permitted_iff μ μ hμ hμ Y1 Zw sf1').2 ⟨h1, hag1⟩, fun v => ?_, fun j => ?_⟩
  · ext x
    apply ((Gd.F Zw).carrier v).injective
    obtain ⟨e0', hx0'⟩ := hag0 v
    obtain ⟨e1', hx1'⟩ := hag1 v
    obtain ⟨e0, hx0⟩ := hface0 v
    obtain ⟨e1, hx1⟩ := hface1 v
    change (Gd.F Zw).carrier v (sf0'.onVertex v (sf0.onVertex v x)) =
      (Gd.F Zw).carrier v (sf1'.onVertex v (sf1.onVertex v x))
    rw [hx0', hx1', hx0, hx1]
    exact infra_11_11_bridge_cast (fun t => g0.onVertex t) (fun t => g1.onVertex t)
      (fun t => h0.onVertex t) (fun t => h1.onVertex t)
      (fun t y => DFunLike.congr_fun (hcomm t) y) e0 e0' e1 e1' _
  · refine (infra_11_11_occ_map (Gd.F Y0) (Gd.F Zw) sf0' (fun t => h0.onVertex t) hag0 _).trans
      (Eq.trans ?_ (infra_11_11_occ_map (Gd.F Y1) (Gd.F Zw) sf1' (fun t => h1.onVertex t)
        hag1 _).symm)
    exact congrArg (fun y => (Gd.F Zw).toOccurrence
      (⟨labs (ix j), hlabs (ix j), y⟩ : Coordinate (Gd.G Zw))) (hb (ix j))

end
end AEC
