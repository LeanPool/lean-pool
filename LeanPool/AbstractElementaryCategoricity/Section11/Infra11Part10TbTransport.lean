/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbStage
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbReturnIso
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbExchange
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledRich
public import LeanPool.AbstractElementaryCategoricity.Section11.GLObjectCode
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11TypeBridge

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:623-627
- step: transport of a witness extension along the return isomorphism: a child of the node V.
- excerpt: aec.tex 4494 "Transport the two witness extensions along this isomorphism to form the
  children of V. Their marked tuples are fresh over V, and their diagrams with f have the two
  specified different values. ... Extend chosen basis pieces at every step."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own. The child is the witness `Y
  c`, reached from `V` by the return isomorphism (`infra_11_10_tb_return_iso`) followed by `X → Y
  c`, re-pieced by `infra_11_10_tb_exchange` and realized as an object of `G_L` (aec.tex 4428).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A child of the node `V` for the witness `c` (aec.tex 4494): an extension `V → V'` with
complementary pieces `extra'` over `V`, a fresh tuple `m'` in them, and the diagram of `m'`
with the image of `f` equal to that of `b^c` with `f`. -/
theorem infra_11_10_tb_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} [CategoricalUnbounded K]
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (w : TbWitness Gb hμ X labs hlabs) {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (hβ : #β < μ) {V : W.Object μ hμ} (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hsf : W.permitted (X := X) (Y := V) sf) (c : Bool) :
    ∃ (V' : W.Object μ hμ) (sk : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ V'))
      (kg : GeometricArrow K (Gb.G V) (Gb.G V'))
      (extra' : ∀ s, s ∈ L → Set ((Gb.G V').vertex s).carrier)
      (m' : ∀ i : ULift.{u} (Fin k), ((Gb.G V').vertex (labs i.down)).carrier),
      W.permitted (X := V) (Y := V') sk ∧ kg.IsPointed (Gb.P V) (Gb.P V') ∧
      SchemeFacesAgree kg sk (Gb.F V) (Gb.F V') ∧ IsPieceExtension kg extra' ∧
      (∀ i, m' i ∈ extra' (labs i.down) (hlabs i.down)) ∧
      Function.Injective (fun i => (⟨labs i.down, m' i⟩ :
        Σ t : Finset (Fin n), ((Gb.G V').vertex t).carrier)) ∧
      TbDiag w f c V' (SystemArrow.comp sf sk) m' := by
  -- aec.tex 4494: "Transport the two witness extensions along this isomorphism to form the
  -- children of V. ... Extend chosen basis pieces at every step."
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((by simp : #(ULift.{u} (Fin k)) < ℵ₀).trans_le hμinf) hβ
  have hcard : ∀ (Z : W.Object μ hμ), (Gb.G Z).LargeVertices D := fun Z t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gb.P Z).copy t).injective
  have hpiece : ∀ (Z : W.Object μ hμ) s (hs : s ∈ L), #((Gb.G Z).piece s hs) = μ :=
    fun Z s hs => ((Gb.G Z).piece_card s hs).trans ((Gb.uniform μ hμ Z).2 s hs)
  -- the return isomorphism d : V → X fixing f (aec.tex 4494)
  obtain ⟨d, hdi, hdf⟩ := infra_11_10_tb_return_iso W sf hsf f hβ
  have hdp : W.permitted (X := V) (Y := X) d := W.structural_iso V X d hdi
  have hdb := W.isStructIso_bijective V X d hdi
  obtain ⟨dP, hdag⟩ := (Gb.permitted_iff μ μ hμ hμ V X d).1 hdp
  have hcb : ∀ {Z : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t),
      Function.Bijective (castCarrier (Y := Z) h) := by
    intro Z s t h; subst h; exact ⟨fun a b hab => hab, fun y => ⟨y, rfl⟩⟩
  have hdPb : ∀ t, Function.Bijective (dP.onVertex t) := by
    intro t
    obtain ⟨v, rfl⟩ := (Gb.F V).vertex.surjective t
    obtain ⟨h1, e1⟩ := hdag v
    have hcomp : (castCarrier h1 ∘ dP.onVertex ((Gb.F V).vertex v)) ∘ ((Gb.F V).carrier v) =
        ((Gb.F X).carrier v) ∘ d.onVertex v := by
      funext x; exact (e1 x).symm
    have hb : Function.Bijective (((Gb.F X).carrier v) ∘ d.onVertex v) :=
      ((Gb.F X).carrier v).bijective.comp (hdb v)
    rw [← hcomp, Function.Bijective.of_comp_iff _ ((Gb.F V).carrier v).bijective,
      Function.Bijective.of_comp_iff' (hcb h1)] at hb
    exact hb
  -- the image of the named pieces of V is a witnessing partition of X; exchange in Y c
  have hRw := GLObjectCode.imageWitness hD hls0 (hcard V) dP hdPb (Gb.P V).piece_witnessing
  obtain ⟨⟨extra, hdisj, hunion, hmem⟩, hinj⟩ := w.hfr c
  have hpe : IsPieceExtension (w.g c) extra := fun s hs => ⟨hdisj s hs, hunion s hs⟩
  obtain ⟨hNw, hNd⟩ := infra_11_10_tb_exchange K hD hls0 (Gb.P X) (Gb.P (w.Y c)) (w.g c)
    (w.hp c) extra hpe _ hRw
  set N : ∀ s, s ∈ L → Set ((Gb.G (w.Y c)).vertex s).carrier := fun s hs =>
    (w.g c).onVertex s '' (dP.onVertex s '' (Gb.G V).piece s hs) ∪ extra s hs with hN
  have hNc : ∀ s (hs : s ∈ L), #(N s hs) = μ := by
    intro s hs
    have hA : #((w.g c).onVertex s '' (dP.onVertex s '' (Gb.G V).piece s hs)) = μ := by
      rw [mk_image_eq ((w.g c).onVertex s).injective, mk_image_eq (dP.onVertex s).injective,
        hpiece V s hs]
    apply le_antisymm
    · refine (mk_union_le _ _).trans ?_
      rw [hA]
      have hB : #(extra s hs) ≤ μ :=
        (mk_le_mk_of_subset (by rw [← hunion s hs]; exact Set.subset_union_right)).trans
          (hpiece (w.Y c) s hs).le
      exact (add_le_add le_rfl hB).trans (add_eq_self hμinf).le
    · exact hA.symm.le.trans (mk_le_mk_of_subset Set.subset_union_left)
  let PY' := (Gb.P (w.Y c)).repiece N hNw
  have hU : ((Gb.G (w.Y c)).repiece N).UniformAt μ := ⟨(Gb.uniform μ hμ (w.Y c)).1, hNc⟩
  obtain ⟨V', φ, hφp, hφb, hφpc⟩ := Gb.realize μ hμ _ PY' hU
  -- the geometric arrow from V to the re-pieced Y c: (w.g c) after dP
  let qE : PointedSystemEmb (Gb.P V) PY' :=
    { onVertex := fun t => ((w.g c).onVertex t).comp (dP.onVertex t)
      onVertex_strong := fun t => K.strong_trans (dP.onVertex t) ((w.g c).onVertex t)
        (dP.onVertex_strong t) ((w.g c).onVertex_strong t)
      comm := by
        intro s t h
        ext x
        have hf : dP.onVertex t ((Gb.G V).le h x) = (Gb.G X).le h (dP.onVertex s x) :=
          DFunLike.congr_fun (dP.comm h) x
        have hg : (w.g c).onVertex t ((Gb.G X).le h (dP.onVertex s x)) =
            (Gb.G (w.Y c)).le h ((w.g c).onVertex s (dP.onVertex s x)) :=
          DFunLike.congr_fun ((w.g c).comm h) _
        change (w.g c).onVertex t (dP.onVertex t ((Gb.G V).le h x)) = _
        rw [hf]
        exact hg
      pointed := fun t => by
        ext x
        change (w.g c).onVertex t (dP.onVertex t ((Gb.P V).copy t x)) = (Gb.P (w.Y c)).copy t x
        rw [show dP.onVertex t ((Gb.P V).copy t x) = (Gb.P X).copy t x from
          DFunLike.congr_fun (dP.pointed t) x]
        exact DFunLike.congr_fun (w.hp c t) x }
  let q := qE.toGeometricArrow hD hls0 (hcard V) (fun s hs => by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨dP.onVertex s x, ⟨x, hx, rfl⟩, rfl⟩)
  obtain ⟨kg, hkg⟩ := GeometricArrow.exists_comp K (Gb.G V) _ (Gb.G V') q φ
  have hkgx : ∀ t x, kg.onVertex t x = φ.onVertex t ((w.g c).onVertex t (dP.onVertex t x)) :=
    fun t x => by rw [hkg]; rfl
  have hkp : kg.IsPointed (Gb.P V) (Gb.P V') := by
    intro t
    ext x
    change kg.onVertex t ((Gb.P V).copy t x) = (Gb.P V').copy t x
    rw [hkgx, show dP.onVertex t ((Gb.P V).copy t x) = (Gb.P X).copy t x from
        DFunLike.congr_fun (dP.pointed t) x,
      show (w.g c).onVertex t ((Gb.P X).copy t x) = (Gb.P (w.Y c)).copy t x from
        DFunLike.congr_fun (w.hp c t) x]
    exact DFunLike.congr_fun (hφp t) x
  -- the scheme arrow from Y c to V' of the realizing isomorphism
  let eP : PointedSystemMap (Gb.P (w.Y c)) (Gb.P V') :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      pointed := hφp
      extends_witness := ⟨N, (Gb.G V').piece, hNw, (Gb.P V').piece_witnessing,
        fun s hs => (hφpc s hs).subset⟩ }
  obtain ⟨e, heag⟩ := Gb.arrow_exists μ μ hμ hμ (w.Y c) V' eP
  have he : W.permitted (X := w.Y c) (Y := V') e :=
    (Gb.permitted_iff μ μ hμ hμ (w.Y c) V' e).2 ⟨_, heag⟩
  have hcast3 : ∀ {a b c' d' : Finset (Fin n)} (H1 : a = b) (H2 : b = c') (H3 : c' = d')
      (y : ((Gb.G V).vertex a).carrier),
      castCarrier (Y := Gb.G V') H3 (φ.onVertex c' (castCarrier (Y := Gb.G (w.Y c)) H2
        ((w.g c).onVertex b (castCarrier (Y := Gb.G X) H1 (dP.onVertex a y))))) =
      castCarrier (H1.trans (H2.trans H3)) (kg.onVertex a y) := by
    intro a b c' d' H1 H2 H3 y
    subst H1; subst H2; subst H3
    exact (hkgx a y).symm
  have hφinj : ∀ s, Function.Injective (φ.onVertex s) := fun s => (φ.onVertex s).injective
  refine ⟨V', SystemArrow.comp (SystemArrow.comp d (w.sf c)) e, kg,
    fun s hs => φ.onVertex s '' extra s hs, fun i => φ.onVertex _ (w.m c i.down),
    W.comp _ _ (W.comp _ _ hdp (w.hf c)) he, hkp, ?_, ?_, ?_, ?_, ?_⟩
  · -- faces agree: compose the three agreements
    intro v
    obtain ⟨h1, e1⟩ := hdag v
    obtain ⟨h2, e2⟩ := w.hface c v
    obtain ⟨h3, e3⟩ := heag v
    refine ⟨h1.trans (h2.trans h3), fun x => ?_⟩
    change (Gb.F V').carrier v (e.onVertex v ((w.sf c).onVertex v (d.onVertex v x))) = _
    rw [e3, e2, e1]
    exact hcast3 h1 h2 h3 _
  · -- complementary pieces of V' over V
    intro s hs
    have himg : kg.onVertex s '' (Gb.G V).piece s hs =
        φ.onVertex s '' ((w.g c).onVertex s '' (dP.onVertex s '' (Gb.G V).piece s hs)) := by
      ext y
      simp only [Set.mem_image, hkgx]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [himg]
    refine ⟨(Set.disjoint_image_iff (hφinj s)).2 (hNd s hs), ?_⟩
    rw [← hφpc s hs]
    exact (Set.image_union _ _ _).symm
  · intro i
    exact ⟨w.m c i.down, hmem i.down, rfl⟩
  · intro i j hij
    apply ULift.ext
    apply hinj
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hij
    have hl : labs i.down = labs j.down := h1
    change (⟨labs i.down, w.m c i.down⟩ : Σ t : Finset (Fin n), ((Gb.G (w.Y c)).vertex t).carrier) =
      ⟨labs j.down, w.m c j.down⟩
    refine Sigma.ext hl ?_
    have key : ∀ {s t : Finset (Fin n)} (hst : s = t) (x : ((Gb.G (w.Y c)).vertex s).carrier)
        (y : ((Gb.G (w.Y c)).vertex t).carrier),
        HEq (φ.onVertex s x) (φ.onVertex t y) → HEq x y := by
      intro s t hst x y hxy
      subst hst
      exact heq_of_eq ((φ.onVertex s).injective (eq_of_heq hxy))
    exact key hl _ _ h2
  · -- the diagram of the new marks with f, carried from Y c along e
    have hT := W.diagram_preserved (w.Y c) V' e he
      (typeJoint (p := asTuple (w.sf c) (w.hf c) (freshOcc Gb (w.Y c) labs hlabs (w.m c))) f)
      hlen hlen
    have heq : (fun t => (⟨(typeJoint (p := asTuple (w.sf c) (w.hf c)
        (freshOcc Gb (w.Y c) labs hlabs (w.m c))) f t).1, e.onVertex _ (typeJoint
        (p := asTuple (w.sf c) (w.hf c) (freshOcc Gb (w.Y c) labs hlabs (w.m c))) f t).2⟩ :
        Occurrence K S (W.asSystem hμ V'))) =
        Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F V').toOccurrence
          (⟨labs i.down, hlabs i.down, φ.onVertex _ (w.m c i.down)⟩ : Coordinate (Gb.G V')))
          (fun j => (SystemArrow.comp sf (SystemArrow.comp (SystemArrow.comp d (w.sf c)) e)).mapOcc
            (f j)) := by
      funext t
      rcases t with i | j
      · exact infra_11_11_occ_map (Gb.F (w.Y c)) (Gb.F V') e (fun t => φ.onVertex t) heag
          ⟨labs i.down, hlabs i.down, w.m c i.down⟩
      · change e.mapOcc ((w.sf c).mapOcc (f j)) =
          e.mapOcc ((w.sf c).mapOcc (d.mapOcc (sf.mapOcc (f j))))
        rw [hdf j]
    rw [heq] at hT
    exact W.diagram_symm _ _ _ _ hT

end
end AEC
