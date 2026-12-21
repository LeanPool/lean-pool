/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpPresent
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FhFaces
public import LeanPool.AbstractElementaryCategoricity.Section11.GLObjectCode

/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: the hull Z, re-pieced by Lemma 11.4 to extend the pieces of X, is realized as an object U
  isomorphic to Z by permitted arrows both ways, with a pointed piece-preserving arrow G_X → G_U.
- excerpt: aec.tex 4528 "Call its image U."; 4332 "The basis partition witnesses the definition; it
  is not named in the system structure."
- note: proved (Dec 15); proof copied from infra_11_11_pp_present with the inverse realization
  arrow added (PointedSystemMap.exists_inverse). Split (Dec 15), REPAIR OF STUB DECOMPOSITION:
  split of `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: as
  `infra_11_11_pp_present` (Lemma114Extend, repiece, realize), exposing the inverse realization
  arrow (GeometricArrow.exists_inverse, arrow_exists, permitted_iff).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Scheme arrows agreeing with mutually inverse maps of `G_L` are mutually inverse. -/
theorem infra_11_12_fh_inv_aux {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {O1 : W.Object μ hμ} {O2 : W.Object ν hν} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {G1 G2 : GeometricSystem K n L} {P1 : G1.IsPointed D}
    {P2 : G2.IsPointed D} (a : PointedSystemMap P1 P2) (b : PointedSystemMap P2 P1)
    (sa : SystemArrow K S (W.asSystem hμ O1) (W.asSystem hν O2))
    (sb : SystemArrow K S (W.asSystem hν O2) (W.asSystem hμ O1))
    (F1 : SchemeFace W hμ O1 G1) (F2 : SchemeFace W hν O2 G2)
    (ha : SchemeFacesAgreeP a sa F1 F2) (hb : SchemeFacesAgreeP b sb F2 F1)
    (hab : ∀ t z, b.onVertex t (a.onVertex t z) = z) :
    ∀ v x, sb.onVertex v (sa.onVertex v x) = x := by
  intro v x
  obtain ⟨e1, h1⟩ := ha v
  obtain ⟨e2, h2⟩ := hb v
  apply (F1.carrier v).injective
  rw [h2, h1, PointedSystemMap.onVertex_castCarrier_occ, hab, castCarrier_trans_faces]
  rfl

/-- The re-pieced hull as an object of `G_L` (aec.tex 4528). -/
theorem infra_11_12_fh_present (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ} {L : Set (Finset (Fin n))}
    {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Z : W.Object μ hμ)
    (sz : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hsz : W.permitted (X := X) (Y := Z) sz) :
    ∃ (U : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ Z) (W.asSystem hμ U))
      (_hk : W.permitted (X := Z) (Y := U) k)
      (kinv : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Z))
      (_hkinv : W.permitted (X := U) (Y := Z) kinv)
      (geo : GeometricArrow K (Gd.G X) (Gd.G U)),
      (∀ v x, kinv.onVertex v (k.onVertex v x) = x) ∧
      (∀ v y, k.onVertex v (kinv.onVertex v y) = y) ∧
      geo.IsPointed (Gd.P X) (Gd.P U) ∧
      SchemeFacesAgree geo (SystemArrow.comp sz k) (Gd.F X) (Gd.F U) := by
  classical
  -- the arrow of Definition 11.1 carried by s, with witnessing partitions R of X and Q of Z
  obtain ⟨f, hag⟩ := (Gd.permitted_iff μ μ hμ hμ X Z sz).1 hsz
  obtain ⟨R, Q, hR, hQ, hRQ⟩ := f.extends_witness
  have hcV : (Gd.G X).LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gd.P X).copy t).injective
  have hind : ∀ t (S' : Set ((Gd.G X).vertex t).carrier),
      (Gd.G X).indep t S' ↔ (Gd.G Z).indep t (f.onVertex t '' S') := fun t S' => by
    rw [(Gd.P X).indep_eq, (Gd.P Z).indep_eq]
    exact pointIndep_map_iff K D hD _ _ ((Gd.P X).copy t) ((Gd.P Z).copy t) (f.onVertex t)
      ((Gd.G X).inK t) ((Gd.G Z).inK t) ((Gd.P X).copy_strong t) (f.onVertex_strong t)
      (f.pointed t) (hcV t) hls0 S'
  -- the same map between the systems re-pieced by R and Q (aec.tex 4332: pieces not named)
  let PXR := (Gd.P X).repiece R hR
  let PYQ := (Gd.P Z).repiece Q hQ
  let gR : GeometricArrow K ((Gd.G X).repiece R) ((Gd.G Z).repiece Q) :=
    { onVertex := f.onVertex
      onVertex_strong := f.onVertex_strong
      comm := f.comm
      extends_piece := hRQ
      indep_image := hind }
  have hgp : gR.IsPointed PXR PYQ := fun t => f.pointed t
  let extra : ∀ s, s ∈ L → Set (((Gd.G Z).repiece Q).vertex s).carrier :=
    fun s hs => Q s hs \ f.onVertex s '' R s hs
  have hpe : IsPieceExtension gR extra := fun s hs =>
    ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel (hRQ s hs)⟩
  -- the named pieces of X are a witnessing partition of the re-pieced X
  have hN := (Gd.P X).piece_witnessing
  have hR' : ((Gd.G X).repiece R).IsWitnessingPartition (Gd.G X).piece :=
    ⟨hN.1, hN.2.1, fun t => (hR.2.2 t).symm.trans (hN.2.2 t)⟩
  -- Lemma 11.4 exchange: f(named pieces of X) ∪ (Q \ f(R)) is a witnessing partition of Z
  obtain ⟨hQw, -⟩ := infra_11_10_tb_exchange K hD hls0 PXR PYQ gR hgp extra hpe
    (Gd.G X).piece hR'
  let Q' : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier :=
    fun s hs => f.onVertex s '' (Gd.G X).piece s hs ∪ extra s hs
  have hQ' : (Gd.G Z).IsWitnessingPartition Q' :=
    ⟨hQw.1, hQw.2.1, fun t => (hQ.2.2 t).trans (hQw.2.2 t)⟩
  -- Z re-pieced by Q' is a pointed system uniform at μ
  let G' := (Gd.G Z).repiece Q'
  let PG' : G'.IsPointed D := (Gd.P Z).repiece Q' hQ'
  have hvert : ∀ t, #((Gd.G Z).vertex t).carrier = μ := fun t => by
    have h1 := Cardinal.mk_congr ((Gd.F Z).carrier ((Gd.F Z).vertex.symm t))
    rw [(Gd.F Z).vertex.apply_symm_apply t] at h1
    rw [← h1]
    exact W.vertex_card hμ Z _
  have hpiece : ∀ s (hs : s ∈ L), #((Gd.G X).piece s hs) = μ :=
    fun s hs => ((Gd.G X).piece_card s hs).trans ((Gd.uniform μ hμ X).2 s hs)
  have hG' : G'.UniformAt μ := by
    refine ⟨(Gd.uniform μ hμ Z).1, fun s hs => ?_⟩
    change #(Q' s hs) = μ
    refine le_antisymm ((Cardinal.mk_set_le _).trans (hvert s).le) ?_
    calc μ = #((Gd.G X).piece s hs) := (hpiece s hs).symm
      _ = #(f.onVertex s '' (Gd.G X).piece s hs) :=
          (Cardinal.mk_image_eq (f.onVertex s).injective).symm
      _ ≤ #(Q' s hs) := Cardinal.mk_le_mk_of_subset Set.subset_union_left
  -- an object U presenting it, and the scheme arrow Z → U
  obtain ⟨U, φ, hφp, hφb, hφo⟩ := Gd.realize μ hμ G' PG' hG'
  let ψ : PointedSystemMap (Gd.P Z) (Gd.P U) :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      pointed := hφp
      extends_witness := ⟨Q', (Gd.G U).piece, hQ', (Gd.P U).piece_witnessing,
        fun s hs => (hφo s hs).le⟩ }
  obtain ⟨k, hagk⟩ := Gd.arrow_exists μ μ hμ hμ Z U ψ
  have hk : W.permitted (X := Z) (Y := U) k := (Gd.permitted_iff μ μ hμ hμ Z U k).2 ⟨ψ, hagk⟩
  -- X → U carries the named pieces of X into those of U
  let fN : GeometricArrow K (Gd.G X) G' :=
    { onVertex := f.onVertex
      onVertex_strong := f.onVertex_strong
      comm := f.comm
      extends_piece := fun s hs => Set.subset_union_left
      indep_image := hind }
  obtain ⟨geo, hgeo⟩ := GeometricArrow.exists_comp K (Gd.G X) G' (Gd.G U) fN φ
  have hcZ : (Gd.G Z).LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gd.P Z).copy t).injective
  obtain ⟨ψi, hψl, hψr⟩ := PointedSystemMap.exists_inverse hD hls0 hcZ ψ hφb
  obtain ⟨kinv, hagki⟩ := Gd.arrow_exists μ μ hμ hμ U Z ψi
  have hkinv : W.permitted (X := U) (Y := Z) kinv :=
    (Gd.permitted_iff μ μ hμ hμ U Z kinv).2 ⟨ψi, hagki⟩
  refine ⟨U, k, hk, kinv, hkinv, geo, infra_11_12_fh_inv_aux ψ ψi k kinv _ _ hagk hagki hψl,
    infra_11_12_fh_inv_aux ψi ψ kinv k _ _ hagki hagk hψr, fun t => ?_, fun v => ?_⟩
  · rw [hgeo, Language.Embedding.comp_assoc]
    exact (congrArg (fun e => (φ.onVertex t).comp e) (f.pointed t)).trans (hφp t)
  · obtain ⟨h1', e1'⟩ := hag v
    obtain ⟨h2', e2'⟩ := hagk v
    refine ⟨h1'.trans h2', fun x => ?_⟩
    have key : ∀ {a b c : Finset (Fin n)} (h1 : a = b) (h2 : b = c)
        (y : ((Gd.G X).vertex a).carrier),
        castCarrier h2 (φ.onVertex b (castCarrier h1 (f.onVertex a y))) =
          castCarrier (h1.trans h2) ((φ.onVertex a).comp (f.onVertex a) y) := by
      intro a b c h1 h2 y
      subst h1
      subst h2
      rfl
    change (Gd.F U).carrier v (k.onVertex v (sz.onVertex v x)) = _
    rw [e2', e1', hgeo]
    exact key h1' h2' _


end
end AEC
