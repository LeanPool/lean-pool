/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScDefs
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12BdLimit
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FhFaces
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlApprox
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:877-888
- step: a forth step: the next bounded list of the first target is taken into a larger stage.
- excerpt: aec.tex 4494 "At a forth step, apply Claim 11.12 over the current subextension on the
  first side to include the next bounded list and to use only remaining specified coordinates. Its
  new complementary list is bounded. The corresponding coordinates on the second side are jointly
  fresh over its current subextension. Claim 11.13, transported by the current isomorphism, embeds
  the enlarged subextension into the second target over that isomorphism and realizes their
  prescribed matching. Its image is the next subextension there. The span identities show that its
  complementary pieces are exactly the specified images of the new pieces, so the invariant is
  preserved."
- note: Proved (Dec 15): Claim 11.12 over the stage object U (Q := CY) gives U' with the next list
  and new pieces `extra`; their e-images on the Z side are jointly fresh over U (they avoid the
  image of U's pieces by the stage's matching and the injectivity of e); Claim 11.13 along the
  stage's arrow U → Z embeds U' into Z matching them; the new stage has pieces g''C ∪ extra. REPAIR
  OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_forth
    (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hlam : D.lam0 ≤ μ)
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (_hfY : fY.IsPointed (Gd.P X) (Gd.P Y)) (_hfZ : fZ.IsPointed (Gd.P X) (Gd.P Z))
    (hCY : IsPieceExtension fY CY) (hCZ : IsPieceExtension fZ CZ)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hμT : μ ∈ T)
    (hchosen : ChosenRankCost K S W Gd T hT) (hembed : ComplementsEmbed K S W Gd T hT)
    (hω : ℵ₀ < μ)
    (A : Infra119Stage Gd sfY sfZ fY fZ CY CZ e) {ι : Type u}
    (d : ι → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier) (hd : #ι < μ) :
    ∃ B : Infra119Stage Gd sfY sfZ fY fZ CY CZ e, A.Le B ∧
      ∀ i, ∃ x, B.uy.onVertex (d i).1 x = (d i).2 := by
  classical
  -- every vertex of an object at μ has size μ ≥ λ₀
  have hLV : ∀ V : W.Object μ hμ, (Gd.G V).LargeVertices D := by
    intro V t
    have h1 := W.vertex_card hμ V ((Gd.F V).vertex.symm t)
    have e1 := (Gd.F V).carrier ((Gd.F V).vertex.symm t)
    rw [Equiv.apply_symm_apply] at e1
    have h2 : Model.card ((Gd.G V).vertex t) = μ := (Cardinal.mk_congr e1).symm.trans h1
    rw [h2]
    exact hlam
  -- the stage's arrows carry pieces into pieces
  have hpieceY : ∀ s hs, A.uy.onVertex s '' (Gd.G A.U).piece s hs ⊆ (Gd.G Y).piece s hs := by
    rintro s hs _ ⟨y, hy, rfl⟩
    rw [← (A.hC s hs).2] at hy
    rcases hy with ⟨x0, hx0, rfl⟩ | hy
    · rw [A.geo_y]; exact fY.extends_piece s hs ⟨x0, hx0, rfl⟩
    · rw [← (hCY s hs).2]
      exact Or.inr (A.C_y s hs y hy)
  have hpieceZ : ∀ s hs, A.uz.onVertex s '' (Gd.G A.U).piece s hs ⊆ (Gd.G Z).piece s hs := by
    rintro s hs _ ⟨y, hy, rfl⟩
    rw [← (A.hC s hs).2] at hy
    rcases hy with ⟨x0, hx0, rfl⟩ | hy
    · rw [A.geo_z]; exact fZ.extends_piece s hs ⟨x0, hx0, rfl⟩
    · rw [← (hCZ s hs).2]
      exact Or.inr (A.C_z s hs y hy)
  -- Claim 11.12 over the current subextension, inside the specified pieces
  obtain ⟨U', sg, hsg, sh, hsh, g, h', extra, ⟨hcomp, hgfaces, hhfaces, hgp, hhg, hext⟩, hcov,
      hsize, hextra⟩ :=
    hchosen μ hμT A.U Y A.suy A.huy A.uy A.uy_faces (Gd.G Y).piece (Gd.P Y).piece_witnessing
      hpieceY d hd
  have hhg' : ∀ t x, h'.onVertex t (g.onVertex t x) = A.uy.onVertex t x := fun t x => by
    rw [← hhg t]; rfl
  -- the new complementary pieces go into the remaining specified pieces of Y
  have hextraCY : ∀ s hs x, x ∈ extra s hs → h'.onVertex s x ∈ CY s hs := by
    intro s hs x hx
    obtain ⟨hxY, hxU⟩ := hextra s hs ⟨x, hx, rfl⟩
    rw [← (hCY s hs).2] at hxY
    rcases hxY with ⟨x0, hx0, hx0e⟩ | hxY
    · exfalso
      refine hxU ⟨A.xu.onVertex s x0, A.xu.extends_piece s hs ⟨x0, hx0, rfl⟩, ?_⟩
      rw [A.geo_y, hx0e]
    · exact hxY
  -- the enumeration of the new complementary pieces
  let ι' := Σ s : {s : Finset (Fin n) // s ∈ L}, ↥(extra s.val s.property)
  let label : ι' → Finset (Fin n) := fun i => i.1.val
  let active : ∀ i, label i ∈ L := fun i => i.1.property
  let b : ∀ i, ((Gd.G U').vertex (label i)).carrier := fun i => i.2.val
  have hbx : ∀ i, b i ∈ extra (label i) (active i) := fun i => i.2.property
  have hι' : #ι' < μ := lt_of_le_of_lt ((Cardinal.lift_id #ι').symm.trans_le hsize) (max_lt hd hω)
  have hEnum : EnumeratesComplements g label active b := by
    refine ⟨⟨extra, fun s hs => (hext s hs).1, fun s hs => (hext s hs).2, hbx, ?_⟩, ?_⟩
    · intro s hs x hx; exact ⟨⟨⟨s, hs⟩, ⟨x, hx⟩⟩, rfl, rfl⟩
    · rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩ ⟨⟨s', hs'⟩, ⟨x', hx'⟩⟩ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨rfl, heq⟩ := heq
      simp only [heq_eq_eq] at heq
      subst heq
      rfl
  -- their prescribed images in Z
  let c : ∀ i, ((Gd.G Z).vertex (label i)).carrier := fun i =>
    (e (label i) (active i) ⟨h'.onVertex (label i) (b i), hextraCY _ _ _ (hbx i)⟩).val
  have hcZ : ∀ i, c i ∈ CZ (label i) (active i) := fun i => (e _ _ _).property
  obtain ⟨uzG, huzGp, huzGv⟩ := PointedSystemMap.exists_geometricArrow hD hls0 A.uz (hLV A.U)
    hpieceZ
  have huzGfaces : SchemeFacesAgree uzG A.suz (Gd.F A.U) (Gd.F Z) := fun v => by
    obtain ⟨hv, hx⟩ := A.uz_faces v
    exact ⟨hv, fun x => by rw [hx, huzGv]⟩
  -- they are jointly fresh over the current subextension on the Z side
  have hfresh : JointlyFreshIndexed uzG label active c := by
    refine ⟨⟨fun s hs => (Gd.G Z).piece s hs \ uzG.onVertex s '' (Gd.G A.U).piece s hs,
      fun s hs => Set.disjoint_sdiff_right, fun s hs => ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · refine Set.union_sdiff_cancel ?_
      rw [huzGv]
      exact hpieceZ s hs
    · rw [← (hCZ _ _).2]
      exact Or.inr (hcZ i)
    · rintro ⟨w, hw, hwc⟩
      rw [huzGv] at hwc
      rw [← (A.hC _ _).2] at hw
      rcases hw with ⟨x0, hx0, rfl⟩ | hw
      · rw [A.geo_z] at hwc
        exact Set.disjoint_left.mp ((hCZ _ _).1) ⟨x0, hx0, hwc⟩ (hcZ i)
      · have h1 : (e (label i) (active i) ⟨A.uy.onVertex _ w, A.C_y _ _ w hw⟩).val = c i :=
          (A.C_e _ _ w hw).trans hwc
        have h2 := Subtype.ext_iff.mp ((e (label i) (active i)).injective (Subtype.ext h1))
        simp only at h2
        rw [← hhg'] at h2
        have h3 := (h'.onVertex _).injective h2
        exact Set.disjoint_left.mp ((hext _ _).1)
          ⟨w, by rw [← (A.hC _ _).2]; exact Or.inr hw, h3⟩ (hbx i)
    · rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩ ⟨⟨s', hs'⟩, ⟨x', hx'⟩⟩ hij
      simp only [Sigma.mk.inj_iff] at hij
      obtain ⟨rfl, hij⟩ := hij
      simp only [heq_eq_eq] at hij
      have h2 := Subtype.ext_iff.mp ((e s hs).injective (Subtype.ext hij))
      have h3 := (h'.onVertex s).injective h2
      subst h3
      rfl
  -- Claim 11.13, transported by the current isomorphism
  obtain ⟨sh2, hsh2, hcomp2, hocc⟩ :=
    hembed μ hμT A.U U' sg hsg g hgp hgfaces label active b hι' hEnum Z A.suz A.huz uzG c
      huzGp huzGfaces hfresh
  obtain ⟨uz', huz'faces⟩ := (Gd.permitted_iff μ μ hμ hμ U' Z sh2).mp hsh2
  have huzg : ∀ t x, uz'.onVertex t (g.onVertex t x) = A.uz.onVertex t x := fun t x => by
    have := infra_11_12_fh_faces g uz' A.uz sg sh2 (Gd.F A.U) (Gd.F U') (Gd.F Z) hgfaces
      huz'faces (by rw [hcomp2]; exact A.uz_faces) t
    rw [← this]; rfl
  have hb : ∀ i, uz'.onVertex (label i) (b i) = c i := fun i =>
    fla_occOf_inj (Gd.F Z) _ (by
      rw [fla_face_occ (Gd.F U') (Gd.F Z) sh2 (fun t => uz'.onVertex t) huz'faces]
      exact hocc i)
  -- the next stage
  let xu' := A.xu.compArrow g
  have hxu' : ∀ t x, xu'.onVertex t x = g.onVertex t (A.xu.onVertex t x) := fun t x => by
    rw [GeometricArrow.compArrow_onVertex]; rfl
  have hxu'p : xu'.IsPointed (Gd.P X) (Gd.P U') := fun t => by
    ext a
    rw [Language.Embedding.comp_apply, hxu']
    have h1 := DFunLike.congr_fun (A.xu_pointed t) a
    have h2 := DFunLike.congr_fun (hgp t) a
    simp only [Language.Embedding.comp_apply] at h1 h2
    rw [h1, h2]
  have hxu'faces : SchemeFacesAgree xu' (SystemArrow.comp A.sxu sg) (Gd.F X) (Gd.F U') :=
    fun v => by
      obtain ⟨e1, h1⟩ := A.xu_faces v; obtain ⟨e2, h2⟩ := hgfaces v
      refine ⟨e1.trans e2, fun x => ?_⟩
      change (Gd.F U').carrier v (sg.onVertex v (A.sxu.onVertex v x)) = _
      rw [h2, h1, GeometricArrow.onVertex_castCarrier, castCarrier_trans_faces, hxu']
  refine ⟨{
    U := U'
    sxu := SystemArrow.comp A.sxu sg
    hxu := W.comp _ _ A.hxu hsg
    xu := xu'
    xu_pointed := hxu'p
    xu_faces := hxu'faces
    suy := sh
    huy := hsh
    uy := h'
    uy_faces := hhfaces
    suz := sh2
    huz := hsh2
    uz := uz'
    uz_faces := huz'faces
    comp_y := by
      refine Eq.trans ?_ A.comp_y
      rw [← hcomp]
      exact SystemArrow.ext fun v => by ext x; rfl
    comp_z := by
      refine Eq.trans ?_ A.comp_z
      rw [← hcomp2]
      exact SystemArrow.ext fun v => by ext x; rfl
    geo_y := fun t x => by rw [hxu', hhg', A.geo_y]
    geo_z := fun t x => by rw [hxu', huzg, A.geo_z]
    C := fun s hs => g.onVertex s '' A.C s hs ∪ extra s hs
    hC := fun s hs => by
      have himg : xu'.onVertex s '' (Gd.G X).piece s hs =
          g.onVertex s '' (A.xu.onVertex s '' (Gd.G X).piece s hs) := by
        rw [Set.image_image]
        exact Set.image_congr fun x _ => hxu' s x
      rw [himg]
      refine ⟨Set.disjoint_union_right.mpr
        ⟨(Set.disjoint_image_iff (g.onVertex s).injective).mpr (A.hC s hs).1, ?_⟩, ?_⟩
      · exact (hext s hs).1.mono_left
          (Set.image_mono fun y hy => by rw [← (A.hC s hs).2]; exact Or.inl hy)
      · rw [← Set.union_assoc, ← Set.image_union, (A.hC s hs).2, (hext s hs).2]
    C_y := fun s hs x hx => by
      rcases hx with ⟨w, hw, rfl⟩ | hx
      · rw [hhg']
        exact A.C_y s hs w hw
      · exact hextraCY s hs x hx
    C_z := fun s hs x hx => by
      rcases hx with ⟨w, hw, rfl⟩ | hx
      · rw [huzg]
        exact A.C_z s hs w hw
      · have h1 : uz'.onVertex s x = c ⟨⟨s, hs⟩, ⟨x, hx⟩⟩ := hb ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
        rw [h1]
        exact hcZ ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
    C_e := fun s hs x hx => by
      rcases hx with ⟨w, hw, rfl⟩ | hx'
      · have key : ∀ p : h'.onVertex s (g.onVertex s w) ∈ CY s hs,
            (e s hs ⟨_, p⟩).val = uz'.onVertex s (g.onVertex s w) := by
          intro p
          have h1 : (⟨h'.onVertex s (g.onVertex s w), p⟩ : ↥(CY s hs)) =
              ⟨A.uy.onVertex s w, A.C_y s hs w hw⟩ := Subtype.ext (hhg' s w)
          rw [h1, A.C_e s hs w hw, huzg]
        exact key _
      · have key : ∀ p : h'.onVertex s x ∈ CY s hs, (e s hs ⟨_, p⟩).val = uz'.onVertex s x := by
          intro p
          have h1 : uz'.onVertex s x = c ⟨⟨s, hs⟩, ⟨x, hx'⟩⟩ := hb ⟨⟨s, hs⟩, ⟨x, hx'⟩⟩
          rw [h1]
        exact key _ }, fun t a => ⟨g.onVertex t a, hhg' t a, huzg t a⟩, hcov⟩

end
end AEC
