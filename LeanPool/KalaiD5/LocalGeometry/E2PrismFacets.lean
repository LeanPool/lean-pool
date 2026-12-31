/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Geometry.CombIncidence
public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.LocalGeometry.PackingEquality
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces
public import LeanPool.KalaiD5.LocalGeometry.SaturatedPrism
public import LeanPool.KalaiD5.Recognition.StackedPrism.Labels

/-!
# The prism facets of a four-polytope with signature `E₂`

`PolytopeSet.natCard_prism_facets_of_E2`: a polytope `X` of dimension `4` with `(v, u) = (4, 1)`
has exactly two facets of type `Pr = Δ₂ × Δ₁`.

* Step 1 (`combEquiv_prism_iff_counts`, the negative moment lemma and the prism faces lemma (a)): a
  face
  `K` of rank `4` has type `Pr` iff `(f₀, f₂)(K) = (6, 5)` (`CombEquiv.prism_faces`,
  `PolytopeSet.combEquiv_prism_of_counts`).
* Step 2: `exists_stackedPrism_polar_of_E2` gives a polytope
  `H` with core point `0`, `X ≅ polar H`, obtained by stacking a vertex `w` on a facet of a
  polytope of type `E = pyr² (Δ₁ × Δ₁)`. Through `polarFaceEquiv` the
  facets of `X` are the faces `K_q` attached to the vertices `q` of `H`, with `f₀(K_q) = φ(q)`, the
  number of facets of `H` through `q`, and `f₂(K_q) = deg q` (`natCard_le_polarFaceEquiv`,
  `Face.natCard_rank_eq`, `natCard_le_orderIso`).
* Step 3: `IsStacking.exists_stackedPrism_labels` at `(p, h) = (1, 2)` labels the vertices
  and facets of `H` with the incidence table `stackedPrismInc 1`. So `φ(q)` is a row count of the
  table, and `deg q` is read off it by the edge criterion `isEdge_iff_forall_facets`: two vertices
  span an edge iff no third vertex lies in all facets through both (an edge is the intersection of
  the facets containing it, `IsFaceOf.eq_sInter_facets`).
* Step 4 (`card_table_prism`, by `decide`): on the table, `(φ, deg)` is `(4, 4)` at `w` and at
  `b₁, b₂`, `(6, 5)` at `g₁, g₂` (C's `s, s'`) and `(7, 6)` at `g₃, g₄` (C's apices `x, y`).

Here both
`deg` and `φ` are read off the incidence table of the stacked prism (rather than obtaining
`φ(s) = 6` from (P1) and the incidence identities). The facets of `H` are the faces of `H`
themselves and
the edges are actual faces; no count is assumed.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The incidence table of `F₂` -/

/-- Adjacency read off the incidence table `stackedPrismInc 1` of a realization of `F₂`: the
labels `u ≠ u'` are adjacent iff every vertex label incident with all facet labels incident with
both `u` and `u'` is `u` or `u'`. -/
private def tableAdj (u u' : Option (Fin 4 ⊕ Fin (1 + 1))) : Prop :=
  u ≠ u' ∧ ∀ r, (∀ k, stackedPrismInc 1 u k → stackedPrismInc 1 u' k → stackedPrismInc 1 r k) →
    r = u ∨ r = u'

private instance (u u' : Option (Fin 4 ⊕ Fin (1 + 1))) : Decidable (tableAdj u u') := by
  unfold tableAdj
  infer_instance

/-- **Step 4**, a finite check: exactly two vertex labels of the table `stackedPrismInc 1` lie in
six facet labels and have five neighbours, namely `g₁` and `g₂`. -/
private theorem card_table_prism :
    Nat.card {u : Option (Fin 4 ⊕ Fin (1 + 1)) //
      Nat.card {k : Option (Bool × Fin 4) // stackedPrismInc 1 u k} = 6 ∧
      Nat.card {u' // tableAdj u u'} = 5} = 2 := by
  simp only [Nat.card_eq_fintype_card]
  decide

namespace PolytopeSet

/-! ### Edges from vertex–facet incidences -/

/-- The trace on a convex set `P` of an intersection of faces of `P` is a face of `P`. -/
private theorem isFaceOf_inter_biInter_faces {P : Set E} (hP : Convex ℝ P) (s : Set (Face P)) :
    IsFaceOf (P ∩ ⋂ K ∈ s, (K : Set E)) P := by
  refine ⟨hP.inter (convex_iInter₂ fun K _ ↦ K.isFaceOf.convex), inter_subset_left,
    fun x₁ hx₁ x₂ hx₂ z hz hzs ↦ ?_⟩
  exact mem_inter hx₁ (mem_iInter₂.2 fun K hK ↦
    K.isFaceOf.isExtreme.left_mem_of_mem_openSegment hx₁ hx₂ (mem_iInter₂.1 hz.2 K hK) hzs)

/-- **The edge criterion.** Two distinct vertices `a, b` of a polytope `P` of dimension `4` span
an edge iff every vertex lying in all facets through `a` and `b` is `a` or `b`. An edge is the
intersection of the facets containing it (`IsFaceOf.eq_sInter_facets`); conversely the trace on
`P` of the facets through `a` and `b` is a face whose vertices are `a` and `b`, so it is the
segment `[a, b]`. -/
private theorem isEdge_iff_forall_facets {P : Set E} (hP : PolytopeSet P)
    (h4 : finrank ℝ (vectorSpan ℝ P) = 4) {a b : E} (ha : a ∈ extremePoints ℝ P)
    (hb : b ∈ extremePoints ℝ P) (hab : a ≠ b) :
    IsEdge P a b ↔ ∀ r ∈ extremePoints ℝ P, (∀ K : Face P, K.rank = 4 → a ∈ (K : Set E) →
      b ∈ (K : Set E) → r ∈ (K : Set E)) → r = a ∨ r = b := by
  constructor
  · rintro ⟨G, hG, hseg⟩ r hr hrK
    have haG : a ∈ (G : Set E) := hseg ▸ left_mem_segment ℝ a b
    have hbG : b ∈ (G : Set E) := hseg ▸ right_mem_segment ℝ a b
    have hGP : (G : Set E) ≠ P := fun h ↦ by
      have := G.rank_eq_finrank_vectorSpan_add_one ⟨a, haG⟩
      rw [h, h4] at this
      omega
    have hrG : r ∈ (G : Set E) := by
      rw [IsFaceOf.eq_sInter_facets hP G hGP]
      exact mem_iInter₂.2 fun K hK ↦ hrK K (hK.1.trans h4) (hK.2 haG) (hK.2 hbG)
    have : r ∈ extremePoints ℝ (convexHull ℝ {a, b}) := by
      rw [convexHull_pair, ← hseg,
        show extremePoints ℝ (G : Set E) = _ from G.isFaceOf.extremePoints_eq]
      exact ⟨hrG, hr⟩
    simpa using extremePoints_convexHull_subset this
  · intro h
    let C : Face P := ⟨_, isFaceOf_inter_biInter_faces hP.convex
      {K : Face P | K.rank = 4 ∧ a ∈ (K : Set E) ∧ b ∈ (K : Set E)}⟩
    have hmem : ∀ {z : E}, z ∈ P → (∀ K : Face P, K.rank = 4 → a ∈ (K : Set E) →
        b ∈ (K : Set E) → z ∈ (K : Set E)) → z ∈ (C : Set E) := fun hz hzK ↦
      ⟨hz, mem_iInter₂.2 fun K hK ↦ hzK K hK.1 hK.2.1 hK.2.2⟩
    have hV : extremePoints ℝ (C : Set E) = {a, b} := by
      rw [show extremePoints ℝ (C : Set E) = _ from C.isFaceOf.extremePoints_eq]
      ext r
      refine ⟨fun ⟨hrC, hr⟩ ↦ ?_, ?_⟩
      · exact h r hr fun K hK haK hbK ↦ mem_iInter₂.1 hrC.2 K ⟨hK, haK, hbK⟩
      · rintro (rfl | rfl)
        exacts [⟨hmem (extremePoints_subset ha) fun _ _ h _ ↦ h, ha⟩,
          ⟨hmem (extremePoints_subset hb) fun _ _ _ h ↦ h, hb⟩]
    have hCP : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hP
    have hseg : (C : Set E) = segment ℝ a b := by
      rw [← hCP.convexHull_extremePoints, hV, convexHull_pair]
    exact isEdge_iff_isFaceOf_segment.2 ⟨hab, hseg ▸ C.isFaceOf⟩

section Labels

variable {α β : Type*} {P : Set E} (hP : PolytopeSet P) (h4 : finrank ℝ (vectorSpan ℝ P) = 4)
  (ev : α ≃ extremePoints ℝ P) (ef : β ≃ {K : Face P // K.rank = 4}) {I : α → β → Prop}
  (hinc : ∀ u k, (ev u : E) ∈ ((ef k).val : Set E) ↔ I u k)

include hP h4 hinc in
/-- The edge criterion in labels: if `ev` labels the vertices and `ef` the facets of `P`, with
incidence `I`, then `[ev u, ev u']` is an edge iff `u ≠ u'` and every vertex label incident with
all facet labels incident with both `u` and `u'` is `u` or `u'`. -/
private theorem isEdge_iff_labels (u u' : α) :
    IsEdge P (ev u) (ev u') ↔ u ≠ u' ∧ ∀ r, (∀ k, I u k → I u' k → I r k) → r = u ∨ r = u' := by
  by_cases huu : u = u'
  · subst huu
    exact iff_of_false (fun h ↦ (isEdge_iff_isFaceOf_segment.1 h).1 rfl) fun h ↦ h.1 rfl
  have hne : (ev u : E) ≠ ev u' := fun h ↦ huu (ev.injective (Subtype.ext h))
  rw [isEdge_iff_forall_facets hP h4 (ev u).property (ev u').property hne, and_iff_right huu]
  constructor
  · intro h r hr
    rcases h (ev r) (ev r).property fun K hK hu hu' ↦ by
        obtain ⟨k, hk⟩ := ef.surjective ⟨K, hK⟩
        have hK' : (K : Set E) = ((ef k).val : Set E) := by rw [hk]
        rw [hK'] at hu hu' ⊢
        exact (hinc r k).2 (hr k ((hinc u k).1 hu) ((hinc u' k).1 hu')) with h | h
    exacts [Or.inl (ev.injective (Subtype.ext h)), Or.inr (ev.injective (Subtype.ext h))]
  · intro h r hr hrK
    obtain ⟨ρ, hρ⟩ := ev.surjective ⟨r, hr⟩
    obtain rfl : r = ev ρ := (congrArg Subtype.val hρ).symm
    rcases h ρ fun k hu hu' ↦
        (hinc ρ k).1 (hrK _ (ef k).property ((hinc u k).2 hu) ((hinc u' k).2 hu')) with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]

include hP h4 hinc in
/-- The degree `deg (ev u)` in labels: the number of labels `u'` adjacent to `u` by the edge
criterion `isEdge_iff_labels`. -/
private theorem natCard_edges_mem_labels (u : α) :
    Nat.card {K : Face P // K.rank = 2 ∧ (ev u : E) ∈ (K : Set E)} =
      Nat.card {u' : α // u ≠ u' ∧ ∀ r, (∀ k, I u k → I u' k → I r k) → r = u ∨ r = u'} := by
  rw [hP.natCard_edges_mem_eq_ncard_isEdge (ev u).property, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective (fun u' ↦ ⟨ev u'.val,
    (isEdge_iff_labels hP h4 ev ef hinc u u'.val).2 u'.property⟩)
        ⟨fun a b hab ↦ ?_, fun w ↦ ?_⟩)).symm
  · have h := Subtype.ext_iff.1 hab
    exact Subtype.ext (ev.injective (Subtype.ext h))
  · obtain ⟨u', hu'⟩ := ev.surjective ⟨w, w.property.mem_extremePoints_right⟩
    have h : (ev u' : E) = w := by rw [hu']
    have hw : IsEdge P (ev u) (ev u') := by rw [h]; exact w.property
    exact ⟨⟨u', (isEdge_iff_labels hP h4 ev ef hinc u u').1 hw⟩, Subtype.ext h⟩

include hinc in
/-- The number `φ (ev u)` of facets through `ev u` in labels: a row count of the table `I`. -/
private theorem natCard_facets_mem_labels (u : α) :
    Nat.card {K : Face P // K.rank = 4 ∧ (ev u : E) ∈ (K : Set E)} = Nat.card {k : β // I u k} :=
  Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun K : Face P ↦ K.rank = 4)
    fun K ↦ (ev u : E) ∈ (K : Set E)).symm.trans (ef.symm.subtypeEquiv fun K ↦ by
      rw [← hinc u, Equiv.apply_symm_apply]))

end Labels

/-! ### Steps 1 and 2: the type `Pr` through the polar -/

/-- **Step 1**: a face `K` of rank `4` of a
polytope has type `Pr = Δ₂ × Δ₁` iff it has six vertices and five faces of rank `3`. -/
private theorem combEquiv_prism_iff_counts {X : Set E} (hX : PolytopeSet X) {K : Face X}
    (hK : K.rank = 4) :
    CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1) ↔
      (extremePoints ℝ (K : Set E)).ncard = 6 ∧
        Nat.card {G : Face (K : Set E) // G.rank = 3} = 5 := by
  have hKP := K.isFaceOf.polytopeSet hX
  refine ⟨fun h ↦ ?_, fun ⟨h0, h2⟩ ↦ hKP.combEquiv_prism_of_counts
    (K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK) h0 h2⟩
  obtain ⟨-, hv, -, hf, -⟩ := CombEquiv.prism_faces hKP h
  exact ⟨hv, hf⟩

/-- **Step 2**, transport: an order isomorphism `e` of face posets matches the faces of rank `n`
of a face `K` with the faces of rank `n` below `e K`. -/
private theorem natCard_le_orderIso {F : Type*} [AddCommGroup F] [Module ℝ F] {X : Set E}
    {Q : Set F} (hX : PolytopeSet X) (hQ : PolytopeSet Q) (e : Face X ≃o Face Q) (K : Face X)
    (n : ℕ) :
    Nat.card {G : Face (K : Set E) // G.rank = n} =
      Nat.card {G : Face Q // G ≤ e K ∧ G.rank = n} := by
  rw [Face.natCard_rank_eq K n]
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun G ↦ by
    rw [OrderIso.coe_toEquiv, Face.rank_orderIso_apply hX hQ e G, e.le_iff_le]
    rfl)

/-! ### The stacked prism lemma (b) -/

/-- **Part (b)**: a `4`-polytope with `(v, u) = (4, 1)`, hence signature `E₂`, has exactly
two facets of type `Pr = Δ₂ × Δ₁`.

Its intrinsic polar `H` (`exists_stackedPrism_polar_of_E2`) is a realization of `F₂`; the facets
of `X` correspond to the vertices `q` of `H`, with `f₀ = φ(q)` and `f₂ = deg q`
(`polarFaceEquiv`), and on the incidence table of `H` (`IsStacking.exists_stackedPrism_labels`)
exactly the two vertices `s, s'` have `(φ, deg) = (6, 5)`. -/
theorem natCard_prism_facets_of_E2 {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 4) (hu : charge X = 1) :
    Nat.card {K : Face X // K.rank = 4 ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} = 2 := by
  obtain ⟨H, hH, h0, ⟨e⟩, Y, G, w, hs, hM⟩ := hX.exists_stackedPrism_polar_of_E2 h4 hv hu
  have : FiniteDimensional ℝ (vectorSpan ℝ X) :=
    Module.finite_of_finrank_pos (by rw [h4]; norm_num)
  have hQ := hH.polytopeSet_polar h0
  set D := polarFaceEquiv hH h0
  -- the vertex `q` of `H` as a face, and the facet `K q` of `X` attached to it
  let sF : extremePoints ℝ H → Face H := fun q ↦
    ⟨{(q : Module.Dual ℝ (vectorSpan ℝ X))}, convex_singleton _, isExtreme_singleton.2 q.property⟩
  have hsF : ∀ q, (sF q).rank = 1 := fun q ↦ (Face.rank_eq_one_iff hH _).2 ⟨q, q.property, rfl⟩
  let K : extremePoints ℝ H → Face X := fun q ↦ e.symm (OrderDual.ofDual (D (sF q)))
  have heK : ∀ q, e (K q) = OrderDual.ofDual (D (sF q)) := fun q ↦ e.apply_symm_apply _
  have hrank : ∀ q, (K q).rank = 4 := fun q ↦ by
    have h : (sF q).rank + (OrderDual.ofDual (D (sF q))).rank = _ :=
      rank_add_rank_polarFaceEquiv hH h0 (sF q)
    rw [hsF, Subspace.dual_finrank_eq, h4] at h
    rw [← Face.rank_orderIso_apply hX hQ e, heK]
    omega
  -- `f_n (K q)` is the number of faces of `H` of rank `5 - n` through `q`
  have hcount : ∀ q (j n : ℕ), j + n = 5 →
      Nat.card {L : Face (K q : Set E) // L.rank = n} =
        Nat.card {M : Face H // M.rank = j ∧ (q : Module.Dual ℝ (vectorSpan ℝ X)) ∈
          (M : Set (Module.Dual ℝ (vectorSpan ℝ X)))} := fun q j n hjn ↦ by
    rw [natCard_le_orderIso hX hQ e, heK,
      natCard_le_polarFaceEquiv hH h0 (sF q) (j := j) (k := n)
        (by rw [Subspace.dual_finrank_eq, h4]; omega)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun M ↦ by
      change {(q : Module.Dual ℝ (vectorSpan ℝ X))} ⊆ (M : Set _) ∧ _ ↔ _
      rw [singleton_subset_iff, and_comm])
  -- every facet of `X` is `K q` for exactly one vertex `q`
  have hinj : Function.Injective K := fun q q' h ↦ by
    have h' := D.injective (OrderDual.ofDual.injective (e.symm.injective h))
    exact Subtype.ext (singleton_eq_singleton_iff.1
      (congrArg (fun L : Face H ↦ (L : Set (Module.Dual ℝ (vectorSpan ℝ X)))) h'))
  have hsurj : ∀ L : Face X, L.rank = 4 → ∃ q, K q = L := fun L hL ↦ by
    set M := D.symm (OrderDual.toDual (e L))
    have hDM : OrderDual.ofDual (D M) = e L := by simp [M]
    have hM1 : M.rank = 1 := by
      have h : M.rank + (OrderDual.ofDual (D M)).rank = _ := rank_add_rank_polarFaceEquiv hH h0 M
      rw [hDM, Face.rank_orderIso_apply hX hQ e, hL, Subspace.dual_finrank_eq, h4] at h
      omega
    obtain ⟨q, hq, hMq⟩ := (Face.rank_eq_one_iff hH M).1 hM1
    have hsq : sF ⟨q, hq⟩ = M := SetLike.coe_injective hMq.symm
    exact ⟨⟨q, hq⟩, by simp only [K, hsq, hDM, OrderIso.symm_apply_apply]⟩
  -- Step 1 at `K q`: type `Pr` iff `(φ, deg)(q) = (6, 5)`
  have hPr : ∀ q, CombEquiv (K q : Set E) (simplexModel 2 ×ˢ simplexModel 1) ↔
      Nat.card {M : Face H // M.rank = 4 ∧ (q : Module.Dual ℝ (vectorSpan ℝ X)) ∈
        (M : Set (Module.Dual ℝ (vectorSpan ℝ X)))} = 6 ∧
      Nat.card {M : Face H // M.rank = 2 ∧ (q : Module.Dual ℝ (vectorSpan ℝ X)) ∈
        (M : Set (Module.Dual ℝ (vectorSpan ℝ X)))} = 5 := fun q ↦ by
    have hKP : PolytopeSet (K q : Set E) := (K q).isFaceOf.polytopeSet hX
    rw [combEquiv_prism_iff_counts hX (hrank q), ← hKP.natCard_rank_eq_one, hcount q 4 1 rfl,
      hcount q 2 3 rfl]
  -- Step 3: the labels of `H`
  obtain ⟨hd, ev, ef, -, -, hinc⟩ := hs.exists_stackedPrism_labels (p := 1) (h := 2)
    le_rfl rfl hM
  calc Nat.card {L : Face X // L.rank = 4 ∧
        CombEquiv (L : Set E) (simplexModel 2 ×ˢ simplexModel 1)}
      = Nat.card {q : extremePoints ℝ H //
          Nat.card {M : Face H // M.rank = 4 ∧ (q : Module.Dual ℝ (vectorSpan ℝ X)) ∈
            (M : Set (Module.Dual ℝ (vectorSpan ℝ X)))} = 6 ∧
          Nat.card {M : Face H // M.rank = 2 ∧ (q : Module.Dual ℝ (vectorSpan ℝ X)) ∈
            (M : Set (Module.Dual ℝ (vectorSpan ℝ X)))} = 5} := by
        refine (Nat.card_congr (Equiv.ofBijective (fun q ↦ ⟨K q.val, hrank q.val,
            (hPr q.val).2 q.property⟩)
          ⟨fun q q' h ↦ Subtype.ext (hinj (congrArg Subtype.val h)), fun L ↦ ?_⟩)).symm
        obtain ⟨q, hq⟩ := hsurj L.val L.property.1
        exact ⟨⟨q, (hPr q).1 (hq ▸ L.property.2)⟩, Subtype.ext hq⟩
    _ = Nat.card {u : Option (Fin 4 ⊕ Fin (1 + 1)) //
          Nat.card {k : Option (Bool × Fin 4) // stackedPrismInc 1 u k} = 6 ∧
          Nat.card {u' // tableAdj u u'} = 5} := by
        refine (Nat.card_congr (ev.subtypeEquiv fun u ↦ ?_)).symm
        rw [natCard_facets_mem_labels ev ef hinc u, natCard_edges_mem_labels hH hd ev ef hinc u]
        rfl
    _ = 2 := card_table_prism

end PolytopeSet

end KalaiD5
