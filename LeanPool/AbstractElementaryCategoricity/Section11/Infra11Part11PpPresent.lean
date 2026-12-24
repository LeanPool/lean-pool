/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbExchange
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledRich
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:731-734
- step: re-present the host of an arrow V → H with pieces chosen to extend the image of the pieces
  of V (Lemma 11.4), so that V → H followed by the re-presentation is a piece-carrying arrow.
- excerpt: aec.tex 4462 "The assertion just proved puts each new coordinate in a complementary
  piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly
  fresh over X."; aec.tex 4280 (Definition 11.1) "An arrow X → Y is a commuting family of pointed
  strong embeddings for which a witnessing partition for X extends to a witnessing partition for
  Y."; aec.tex 4332 "The basis partition witnesses the definition; it is not named in the system
  structure."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_pp_lift`. A permitted arrow of `G_L` is a `PointedSystemMap` (some witnessing
  partition R of V extends to some Q of H), while freshness over V (`JointlyFreshIndexed`) is read
  against the named pieces of V. Route: re-piece V by R and H by Q, so the map is a piece-carrying
  arrow with complementary pieces Q \ f(R); `infra_11_10_tb_exchange` (Lemma 11.4, "Replacing H_s
  by any basis of the same flat over its lower span") makes f(named pieces of V) ∪ (Q \ f(R)) a
  witnessing partition of H, of size μ at each label; `Gd.realize` gives an object H' presenting H
  with these pieces and `Gd.arrow_exists` the scheme arrow H → H'. Needs `hD`, `hls0` (the point
  matroids of Lemma 11.4); Claim 11.11's assembly `infra_11_11_remaining` already has them.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Re-presentation of the host of a permitted arrow so that the arrow carries the named pieces
of its source into the named pieces of the new host (aec.tex 4462, Lemma 11.4). -/
theorem infra_11_11_pp_present (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ} {L : Set (Finset (Fin n))}
    {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (V H : W.Object μ hμ)
    (s : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ H))
    (hs : W.permitted (X := V) (Y := H) s) :
    ∃ (H' : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ H) (W.asSystem hμ H'))
      (_hk : W.permitted (X := H) (Y := H') k) (geo : GeometricArrow K (Gd.G V) (Gd.G H')),
      geo.IsPointed (Gd.P V) (Gd.P H') ∧
        SchemeFacesAgree geo (SystemArrow.comp s k) (Gd.F V) (Gd.F H') := by
  classical
  -- the arrow of Definition 11.1 carried by s, with witnessing partitions R of V and Q of H
  obtain ⟨f, hag⟩ := (Gd.permitted_iff μ μ hμ hμ V H s).1 hs
  obtain ⟨R, Q, hR, hQ, hRQ⟩ := f.extends_witness
  have hcV : (Gd.G V).LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gd.P V).copy t).injective
  have hind : ∀ t (S' : Set ((Gd.G V).vertex t).carrier),
      (Gd.G V).indep t S' ↔ (Gd.G H).indep t (f.onVertex t '' S') := fun t S' => by
    rw [(Gd.P V).indep_eq, (Gd.P H).indep_eq]
    exact pointIndep_map_iff K D hD _ _ ((Gd.P V).copy t) ((Gd.P H).copy t) (f.onVertex t)
      ((Gd.G V).inK t) ((Gd.G H).inK t) ((Gd.P V).copy_strong t) (f.onVertex_strong t)
      (f.pointed t) (hcV t) hls0 S'
  -- the same map between the systems re-pieced by R and Q (aec.tex 4332: pieces not named)
  let PXR := (Gd.P V).repiece R hR
  let PYQ := (Gd.P H).repiece Q hQ
  let gR : GeometricArrow K ((Gd.G V).repiece R) ((Gd.G H).repiece Q) :=
    { onVertex := f.onVertex
      onVertex_strong := f.onVertex_strong
      comm := f.comm
      extends_piece := hRQ
      indep_image := hind }
  have hgp : gR.IsPointed PXR PYQ := fun t => f.pointed t
  let extra : ∀ s, s ∈ L → Set (((Gd.G H).repiece Q).vertex s).carrier :=
    fun s hs => Q s hs \ f.onVertex s '' R s hs
  have hpe : IsPieceExtension gR extra := fun s hs =>
    ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel (hRQ s hs)⟩
  -- the named pieces of V are a witnessing partition of the re-pieced V
  have hN := (Gd.P V).piece_witnessing
  have hR' : ((Gd.G V).repiece R).IsWitnessingPartition (Gd.G V).piece :=
    ⟨hN.1, hN.2.1, fun t => (hR.2.2 t).symm.trans (hN.2.2 t)⟩
  -- Lemma 11.4 exchange: f(named pieces of V) ∪ (Q \ f(R)) is a witnessing partition of H
  obtain ⟨hQw, -⟩ := infra_11_10_tb_exchange K hD hls0 PXR PYQ gR hgp extra hpe
    (Gd.G V).piece hR'
  let Q' : ∀ s, s ∈ L → Set ((Gd.G H).vertex s).carrier :=
    fun s hs => f.onVertex s '' (Gd.G V).piece s hs ∪ extra s hs
  have hQ' : (Gd.G H).IsWitnessingPartition Q' :=
    ⟨hQw.1, hQw.2.1, fun t => (hQ.2.2 t).trans (hQw.2.2 t)⟩
  -- H re-pieced by Q' is a pointed system uniform at μ
  let G' := (Gd.G H).repiece Q'
  let PG' : G'.IsPointed D := (Gd.P H).repiece Q' hQ'
  have hvert : ∀ t, #((Gd.G H).vertex t).carrier = μ := fun t => by
    have h1 := Cardinal.mk_congr ((Gd.F H).carrier ((Gd.F H).vertex.symm t))
    rw [(Gd.F H).vertex.apply_symm_apply t] at h1
    rw [← h1]
    exact W.vertex_card hμ H _
  have hpiece : ∀ s (hs : s ∈ L), #((Gd.G V).piece s hs) = μ :=
    fun s hs => ((Gd.G V).piece_card s hs).trans ((Gd.uniform μ hμ V).2 s hs)
  have hG' : G'.UniformAt μ := by
    refine ⟨(Gd.uniform μ hμ H).1, fun s hs => ?_⟩
    change #(Q' s hs) = μ
    refine le_antisymm ((Cardinal.mk_set_le _).trans (hvert s).le) ?_
    calc μ = #((Gd.G V).piece s hs) := (hpiece s hs).symm
      _ = #(f.onVertex s '' (Gd.G V).piece s hs) :=
          (Cardinal.mk_image_eq (f.onVertex s).injective).symm
      _ ≤ #(Q' s hs) := Cardinal.mk_le_mk_of_subset Set.subset_union_left
  -- an object H' presenting it, and the scheme arrow H → H'
  obtain ⟨H', φ, hφp, -, hφo⟩ := Gd.realize μ hμ G' PG' hG'
  let ψ : PointedSystemMap (Gd.P H) (Gd.P H') :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      pointed := hφp
      extends_witness := ⟨Q', (Gd.G H').piece, hQ', (Gd.P H').piece_witnessing,
        fun s hs => (hφo s hs).le⟩ }
  obtain ⟨k, hagk⟩ := Gd.arrow_exists μ μ hμ hμ H H' ψ
  have hk : W.permitted (X := H) (Y := H') k := (Gd.permitted_iff μ μ hμ hμ H H' k).2 ⟨ψ, hagk⟩
  -- V → H' carries the named pieces of V into those of H'
  let fN : GeometricArrow K (Gd.G V) G' :=
    { onVertex := f.onVertex
      onVertex_strong := f.onVertex_strong
      comm := f.comm
      extends_piece := fun s hs => Set.subset_union_left
      indep_image := hind }
  obtain ⟨geo, hgeo⟩ := GeometricArrow.exists_comp K (Gd.G V) G' (Gd.G H') fN φ
  refine ⟨H', k, hk, geo, fun t => ?_, fun v => ?_⟩
  · rw [hgeo, Language.Embedding.comp_assoc]
    exact (congrArg (fun e => (φ.onVertex t).comp e) (f.pointed t)).trans (hφp t)
  · obtain ⟨h1', e1'⟩ := hag v
    obtain ⟨h2', e2'⟩ := hagk v
    refine ⟨h1'.trans h2', fun x => ?_⟩
    have key : ∀ {a b c : Finset (Fin n)} (h1 : a = b) (h2 : b = c)
        (y : ((Gd.G V).vertex a).carrier),
        castCarrier h2 (φ.onVertex b (castCarrier h1 (f.onVertex a y))) =
          castCarrier (h1.trans h2) ((φ.onVertex a).comp (f.onVertex a) y) := by
      intro a b c h1 h2 y
      subst h1
      subst h2
      rfl
    change (Gd.F H').carrier v (k.onVertex v (s.onVertex v x)) = _
    rw [e2', e1', hgeo]
    exact key h1' h2' _

end
end AEC
