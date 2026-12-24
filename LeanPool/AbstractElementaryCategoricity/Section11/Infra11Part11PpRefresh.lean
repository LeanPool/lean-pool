/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledRich

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:518-520
- step: a list fresh for some extension of the pieces (Definition 11.8) becomes fresh against the
  named pieces after re-presenting its host with that extension.
- excerpt: aec.tex 4608 "A list of coordinates in an extension Y of X, with individual active
  labels, is jointly fresh over X if it is a sublist of the complementary pieces for some such
  extension of the pieces of X."; aec.tex 4332 "The basis partition witnesses the definition; it is
  not named in the system structure."; aec.tex 4462 "The assertion just proved puts each new
  coordinate in a complementary piece over the preceding system."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_pp_lift` after the INTERPRETATION of `FreeLiftFresh` (its conclusion is now
  `JointlyFreshSome`, Definition 11.8 as stated). Route: re-piece the host by the witnessing
  partition Q (`GeometricSystem.repiece`, `IsPointed.repiece`), realize it (`Gd.realize`), the
  scheme arrow by `Gd.arrow_exists`; the complementary pieces are carried by the realizing vertex
  bijections.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Re-present the host of a list fresh for some extension of the pieces, so that the list is
fresh against the named pieces of the new host (aec.tex 4608, 4332). -/
theorem infra_11_11_pp_refresh (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ} {L : Set (Finset (Fin n))}
    {D : MinimalData K} (Gd : GLSchemeData W D n L) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible)
    (V Y0 : W.Object μ hμ) (sk : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ Y0))
    (geo : GeometricArrow K (Gd.G V) (Gd.G Y0)) (hpt : geo.IsPointed (Gd.P V) (Gd.P Y0))
    (hface : SchemeFacesAgree geo sk (Gd.F V) (Gd.F Y0)) {ι : Type u}
    (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
    (val : ∀ i, ((Gd.G Y0).vertex (label i)).carrier)
    (hfr : JointlyFreshSome geo label active val) :
    ∃ (Y1 : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ Y0) (W.asSystem hμ Y1))
      (_hk : W.permitted (X := Y0) (Y := Y1) k) (geo1 : GeometricArrow K (Gd.G V) (Gd.G Y1))
      (φ : ∀ t, ((Gd.G Y0).vertex t).carrier → ((Gd.G Y1).vertex t).carrier),
      geo1.IsPointed (Gd.P V) (Gd.P Y1) ∧
      SchemeFacesAgree geo1 (SystemArrow.comp sk k) (Gd.F V) (Gd.F Y1) ∧
      (∀ v, ∃ h : (Gd.F Y0).vertex v = (Gd.F Y1).vertex v, ∀ x,
        (Gd.F Y1).carrier v (k.onVertex v x) =
          castCarrier h (φ ((Gd.F Y0).vertex v) ((Gd.F Y0).carrier v x))) ∧
      JointlyFreshIndexed geo1 label active (fun i => φ (label i) (val i)) := by
  classical
  obtain ⟨⟨Q, hQ, extra, hdisj, hunion, hmem⟩, hinj⟩ := hfr
  have hsubQ : ∀ s (hs : s ∈ L), geo.onVertex s '' (Gd.G V).piece s hs ⊆ Q s hs := by
    intro s hs
    rw [← hunion s hs]
    exact Set.subset_union_left
  -- the host re-pieced by Q: a pointed system uniform at μ
  let G' := (Gd.G Y0).repiece Q
  let PG' : G'.IsPointed D := (Gd.P Y0).repiece Q hQ
  have hvert : ∀ t, #((Gd.G Y0).vertex t).carrier = μ := fun t => by
    have h1 := Cardinal.mk_congr ((Gd.F Y0).carrier ((Gd.F Y0).vertex.symm t))
    rw [(Gd.F Y0).vertex.apply_symm_apply t] at h1
    rw [← h1]
    exact W.vertex_card hμ Y0 _
  have hpiece : ∀ s (hs : s ∈ L), #((Gd.G V).piece s hs) = μ :=
    fun s hs => ((Gd.G V).piece_card s hs).trans ((Gd.uniform μ hμ V).2 s hs)
  have hG' : G'.UniformAt μ := by
    refine ⟨(Gd.uniform μ hμ Y0).1, fun s hs => ?_⟩
    change #(Q s hs) = μ
    refine le_antisymm ((Cardinal.mk_set_le _).trans (hvert s).le) ?_
    calc μ = #((Gd.G V).piece s hs) := (hpiece s hs).symm
      _ = #(geo.onVertex s '' (Gd.G V).piece s hs) :=
          (Cardinal.mk_image_eq (geo.onVertex s).injective).symm
      _ ≤ #(Q s hs) := Cardinal.mk_le_mk_of_subset (hsubQ s hs)
  -- an object presenting it, and the scheme arrow Y0 → Y1
  obtain ⟨Y1, φ, hφp, -, hφo⟩ := Gd.realize μ hμ G' PG' hG'
  let ψ : PointedSystemMap (Gd.P Y0) (Gd.P Y1) :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      pointed := hφp
      extends_witness := ⟨Q, (Gd.G Y1).piece, hQ, (Gd.P Y1).piece_witnessing,
        fun s hs => (hφo s hs).le⟩ }
  obtain ⟨k, hagk⟩ := Gd.arrow_exists μ μ hμ hμ Y0 Y1 ψ
  have hk : W.permitted (X := Y0) (Y := Y1) k :=
    (Gd.permitted_iff μ μ hμ hμ Y0 Y1 k).2 ⟨ψ, hagk⟩
  let gN : GeometricArrow K (Gd.G V) G' :=
    { onVertex := geo.onVertex
      onVertex_strong := geo.onVertex_strong
      comm := geo.comm
      extends_piece := hsubQ
      indep_image := geo.indep_image }
  obtain ⟨geo1, hgeo1⟩ := GeometricArrow.exists_comp K (Gd.G V) G' (Gd.G Y1) gN φ
  have himg : ∀ s (hs : s ∈ L), geo1.onVertex s '' (Gd.G V).piece s hs =
      φ.onVertex s '' (geo.onVertex s '' (Gd.G V).piece s hs) := by
    intro s hs
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨geo.onVertex s x, ⟨x, hx, rfl⟩, by rw [hgeo1]; rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [hgeo1]; rfl⟩
  have sig : ∀ {s t : Finset (Fin n)} (x : ((Gd.G Y0).vertex s).carrier)
      (y : ((Gd.G Y0).vertex t).carrier),
      (⟨s, φ.onVertex s x⟩ : Σ r, ((Gd.G Y1).vertex r).carrier) = ⟨t, φ.onVertex t y⟩ →
      (⟨s, x⟩ : Σ r, ((Gd.G Y0).vertex r).carrier) = ⟨t, y⟩ := by
    intro s t x y h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [(φ.onVertex s).injective (eq_of_heq h2)]
  refine ⟨Y1, k, hk, geo1, fun t => φ.onVertex t, fun t => ?_, fun v => ?_, hagk,
    ⟨⟨fun s hs => φ.onVertex s '' extra s hs, fun s hs => ?_, fun s hs => ?_,
      fun i => ⟨val i, hmem i, rfl⟩⟩, fun i j hij => hinj (sig _ _ hij)⟩⟩
  · rw [hgeo1, Language.Embedding.comp_assoc]
    exact (congrArg (fun e => (φ.onVertex t).comp e) (hpt t)).trans (hφp t)
  · obtain ⟨h1', e1'⟩ := hface v
    obtain ⟨h2', e2'⟩ := hagk v
    refine ⟨h1'.trans h2', fun x => ?_⟩
    have key : ∀ {a b c : Finset (Fin n)} (h1 : a = b) (h2 : b = c)
        (y : ((Gd.G V).vertex a).carrier),
        castCarrier h2 (φ.onVertex b (castCarrier h1 (geo.onVertex a y))) =
          castCarrier (h1.trans h2) ((φ.onVertex a).comp (geo.onVertex a) y) := by
      intro a b c h1 h2 y
      subst h1
      subst h2
      rfl
    change (Gd.F Y1).carrier v (k.onVertex v (sk.onVertex v x)) = _
    rw [e2', e1', hgeo1]
    exact key h1' h2' _
  · rw [himg s hs]
    exact (Set.disjoint_image_iff (φ.onVertex s).injective).2 (hdisj s hs)
  · have h3 := (Set.image_union (φ.onVertex s) (geo.onVertex s '' (Gd.G V).piece s hs)
      (extra s hs)).symm.trans ((congrArg (fun A => φ.onVertex s '' A) (hunion s hs)).trans
        (hφo s hs))
    rw [himg s hs]
    exact h3

end
end AEC
