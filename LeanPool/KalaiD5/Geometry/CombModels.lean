/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CombType
public import LeanPool.KalaiD5.Geometry.FaceProd
public import LeanPool.KalaiD5.Geometry.Pyramid

/-!
# Products of combinatorial types and the face poset of the iterated pyramid

* `CombEquiv.prod`: if `A ≃ A'` and `B ≃ B'` combinatorially, then `A ×ˢ B ≃ A' ×ˢ B'`. No
  nonemptiness is needed. The face poset of any set `X` is `WithBot` of its poset of nonempty faces
  (`Face.orderIsoWithBot`), because `∅` is the least face. An order isomorphism of face posets
  restricts to the nonempty faces, and `nonemptyFaceProdEquiv` is an order isomorphism of the
  nonempty faces of a product with the product order on pairs. The product of two order
  isomorphisms is `orderIsoProdCongr` (mathlib has only the lexicographic
  `OrderIso.prodLexCongr`).
* `Face.rank_prod_add_one`: for nonempty faces `K`, `L` of polytopes,
  `rk (K × L) + 1 = rk K + rk L`, because the vector span of a product is the product of the vector
  spans.
* `polytopeSet_pyrModel`: `pyrModel h B` is a polytope when `B` is.
* `pyrModel_orderIso`: `Face (pyrModel h B) ≃o Face B × (Fin h → Bool)` with the rank of `(K, ε)`
  equal to `rk K + #{j | ε j}`. Induction on `h`: `pyrModel 0 B` is the image of `B` under
  `x ↦ (x, 0)`; and `pyrModel (h + 1) B` is, after the linear identification
  `V × (Fin (h + 1) → ℝ) ≃ (V × (Fin h → ℝ)) × ℝ`, the pyramid over `pyrModel h B × {0}` with apex
  `((0, 0), 1)`, to which `IsPyramid.exists_orderIso` applies. The statement holds for
  `B = ∅` as well.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### Face posets as `WithBot` of the nonempty faces -/

section WithBot

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The poset of nonempty faces of `X`, with the order of inclusion. -/
abbrev NonemptyFace (X : Set E) : Type _ := {G : Face X // (G : Set E).Nonempty}

/-- A face as an element of `WithBot` of the nonempty faces: `∅` goes to `⊥`. -/
noncomputable def Face.toWithBot {X : Set E} (G : Face X) : WithBot (NonemptyFace X) :=
  open Classical in
  if h : (G : Set E).Nonempty then ((⟨G, h⟩ : NonemptyFace X) : WithBot (NonemptyFace X)) else ⊥

theorem Face.toWithBot_of_nonempty {X : Set E} (G : Face X) (h : (G : Set E).Nonempty) :
    G.toWithBot = ((⟨G, h⟩ : NonemptyFace X) : WithBot (NonemptyFace X)) :=
  by simp only [Face.toWithBot, h, dite_true]

theorem Face.toWithBot_of_not_nonempty {X : Set E} (G : Face X)
    (h : ¬ (G : Set E).Nonempty) : G.toWithBot = ⊥ :=
  by simp only [Face.toWithBot, h, dite_false]

/-- The inverse of `Face.toWithBot`. -/
def Face.ofWithBot {X : Set E} : WithBot (NonemptyFace X) → Face X :=
  WithBot.recBotCoe ⟨∅, IsFaceOf.empty⟩ fun G ↦ G.val

/-- The face poset of `X` is `WithBot` of its nonempty faces: the empty set is the least face. -/
noncomputable def Face.orderIsoWithBot (X : Set E) : Face X ≃o WithBot (NonemptyFace X) where
  toFun := Face.toWithBot
  invFun := Face.ofWithBot
  left_inv G := by
    by_cases h : (G : Set E).Nonempty
    · rw [G.toWithBot_of_nonempty h]
      rfl
    · rw [G.toWithBot_of_not_nonempty h]
      exact SetLike.coe_injective (not_nonempty_iff_eq_empty.1 h).symm
  right_inv G := by
    induction G using WithBot.recBotCoe with
    | bot => exact Face.toWithBot_of_not_nonempty _ not_nonempty_empty
    | coe G => exact Face.toWithBot_of_nonempty _ G.property
  map_rel_iff' {G H} := by
    by_cases hG : (G : Set E).Nonempty
    · by_cases hH : (H : Set E).Nonempty
      · change G.toWithBot ≤ H.toWithBot ↔ _
        rw [G.toWithBot_of_nonempty hG, H.toWithBot_of_nonempty hH, WithBot.coe_le_coe]
        rfl
      · change G.toWithBot ≤ H.toWithBot ↔ _
        rw [H.toWithBot_of_not_nonempty hH, G.toWithBot_of_nonempty hG]
        refine iff_of_false (by simp) fun h ↦ hG.ne_empty (subset_empty_iff.1 ?_)
        simpa [not_nonempty_iff_eq_empty.1 hH] using (show (G : Set E) ⊆ H from h)
    · change G.toWithBot ≤ H.toWithBot ↔ _
      rw [G.toWithBot_of_not_nonempty hG]
      refine iff_of_true bot_le ?_
      change (G : Set E) ⊆ H
      rw [not_nonempty_iff_eq_empty.1 hG]
      exact empty_subset _

/-- The product `(a, c) ↦ (e₁ a, e₂ c)` of two order isomorphisms, for the product order:
`Equiv.prodCongr` as an order isomorphism (mathlib's `OrderIso.prodLexCongr` is the lexicographic
version). -/
def orderIsoProdCongr {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    [Preorder δ] (e₁ : α ≃o β) (e₂ : γ ≃o δ) : α × γ ≃o β × δ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by simp [Prod.le_def]

/-- `orderIsoProdCongr e₁ e₂` acts componentwise. -/
@[simp]
theorem orderIsoProdCongr_apply {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    [Preorder δ] (e₁ : α ≃o β) (e₂ : γ ≃o δ) (x : α × γ) :
    orderIsoProdCongr e₁ e₂ x = (e₁ x.1, e₂ x.2) :=
  rfl

/-- The inverse of `orderIsoProdCongr e₁ e₂` acts componentwise by `e₁.symm` and `e₂.symm`. -/
@[simp]
theorem orderIsoProdCongr_symm_apply {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    [Preorder δ] (e₁ : α ≃o β) (e₂ : γ ≃o δ) (y : β × δ) :
    (orderIsoProdCongr e₁ e₂).symm y = (e₁.symm y.1, e₂.symm y.2) :=
  rfl

/-- An order isomorphism of face posets sends the empty face to the empty face. -/
private theorem Face.orderIso_apply_eq_empty {X : Set E} {Y : Set F} (e : Face X ≃o Face Y)
    {G : Face X} (hG : (G : Set E) = ∅) : (e G : Set F) = ∅ := by
  have h : e G ≤ e (e.symm ⟨∅, IsFaceOf.empty⟩) := e.monotone (show (G : Set E) ⊆ _ by
    rw [hG]
    exact empty_subset _)
  rw [e.apply_symm_apply] at h
  exact subset_empty_iff.1 h

/-- An order isomorphism of face posets restricts to an order isomorphism of the posets of
nonempty faces. -/
private def Face.nonemptyOrderIso {X : Set E} {Y : Set F} (e : Face X ≃o Face Y) :
    NonemptyFace X ≃o NonemptyFace Y where
  toEquiv := e.toEquiv.subtypeEquiv fun G ↦ by
    simp only [ne_empty_iff_nonempty.symm, ne_eq]
    refine not_congr ⟨fun hG ↦ Face.orderIso_apply_eq_empty e hG, fun hG ↦ ?_⟩
    simpa using Face.orderIso_apply_eq_empty e.symm hG
  map_rel_iff' := e.le_iff_le

/-- The nonempty faces of a product, with the inclusion order, are order isomorphic to pairs of
nonempty faces with the product order (an order upgrade of `nonemptyFaceProdEquiv`). -/
def nonemptyFaceProdOrderIso {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (P : Set E)
    (Q : Set E') : NonemptyFace (P ×ˢ Q) ≃o NonemptyFace P × NonemptyFace Q where
  toEquiv := nonemptyFaceProdEquiv P Q
  map_rel_iff' {H H'} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨image_mono h, image_mono h⟩⟩
    change (H.val : Set (E × E')) ⊆ H'.val
    calc (H.val : Set (E × E')) = _ := H.val.isFaceOf.eq_prod
      _ ⊆ _ := prod_mono h.1 h.2
      _ = H'.val := H'.val.isFaceOf.eq_prod.symm

end WithBot

section Prod

variable {E E' F F' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup F] [Module ℝ F] [AddCommGroup F'] [Module ℝ F']

/-- Combinatorial equivalence is compatible with products. No
nonemptiness is needed: the face poset is `WithBot` of the nonempty faces, an isomorphism of face
posets restricts to the nonempty faces, and the nonempty faces of a product are the products of
nonempty faces, ordered componentwise. -/
theorem CombEquiv.prod {A : Set E} {A' : Set E'} {B : Set F} {B' : Set F'} (h₁ : CombEquiv A A')
    (h₂ : CombEquiv B B') : CombEquiv (A ×ˢ B) (A' ×ˢ B') := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  exact ⟨((Face.orderIsoWithBot _).trans
    (((nonemptyFaceProdOrderIso A B).trans
      (orderIsoProdCongr (Face.nonemptyOrderIso e₁) (Face.nonemptyOrderIso e₂))).trans
        (nonemptyFaceProdOrderIso A' B').symm).withBotCongr).trans (Face.orderIsoWithBot _).symm⟩

/-- The rank of a product of nonempty faces. With the convention
`rk = dim + 1`, `rk (K × L) = rk K + rk L - 1`; stated in `ℕ` as `rk (K × L) + 1 = rk K + rk L`.
The vector span of a product of nonempty sets is the product of the vector spans. -/
theorem Face.rank_prod_add_one {A : Set E} {B : Set F} (hA : PolytopeSet A) (hB : PolytopeSet B)
    (K : Face A) (L : Face B) (hK : (K : Set E).Nonempty) (hL : (L : Set F).Nonempty) :
    (⟨(K : Set E) ×ˢ (L : Set F), K.isFaceOf.prod L.isFaceOf⟩ : Face (A ×ˢ B)).rank + 1 =
      K.rank + L.rank := by
  have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hA
  have hLp : PolytopeSet (L : Set F) := L.isFaceOf.polytopeSet hB
  have := hKp.finiteDimensional_vectorSpan
  have := hLp.finiteDimensional_vectorSpan
  rw [rank_eq_finrank_vectorSpan_add_one _ (hK.prod hL), rank_eq_finrank_vectorSpan_add_one K hK,
    rank_eq_finrank_vectorSpan_add_one L hL]
  change finrank ℝ (vectorSpan ℝ ((K : Set E) ×ˢ (L : Set F))) + 1 + 1 = _
  rw [vectorSpan_prod_eq hK hL, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  ring

end Prod

/-! ### The iterated pyramid -/

section Pyramid

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The embedding `x ↦ (x, 0)` of `V` in `V × (Fin h → ℝ)` as an injective linear map. -/
private abbrev pyrEmb (h : ℕ) : V →ₗ[ℝ] V × (Fin h → ℝ) := LinearMap.inl ℝ V (Fin h → ℝ)

private theorem pyrModel_eq (h : ℕ) (B : Set V) :
    pyrModel h B = convexHull ℝ (pyrEmb h '' B ∪
      range fun j : Fin h ↦ ((0 : V), (Pi.single j 1 : Fin h → ℝ))) := by
  rfl

/-- The iterated pyramid `pyrModel h B` over a polytope `B` is a polytope. -/
theorem polytopeSet_pyrModel {B : Set V} (hB : PolytopeSet B) (h : ℕ) :
    PolytopeSet (pyrModel h B) := by
  classical
  obtain ⟨S, rfl⟩ := hB
  refine ⟨S.image (pyrEmb h) ∪ Finset.univ.image fun j : Fin h ↦
    ((0 : V), (Pi.single j 1 : Fin h → ℝ)), ?_⟩
  rw [pyrModel_eq, Finset.coe_union, Finset.coe_image, Finset.coe_image, Finset.coe_univ,
    image_univ, LinearMap.image_convexHull, convexHull_convexHull_union_left]

/-- A face poset isomorphism induced by an injective affine map `φ` with `φ '' X = Y`, between
polytopes: it preserves rank. -/
private theorem exists_rank_orderIso_of_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E →ᵃ[ℝ] F) (hφ : Function.Injective φ) {X : Set E}
    {Y : Set F} (hXY : φ '' X = Y) (hX : PolytopeSet X) :
    ∃ e : Face X ≃o Face Y, ∀ G, (e G).rank = G.rank := by
  subst hXY
  exact ⟨Face.mapOfInjective φ hφ X, fun G ↦
    Face.rank_orderIso_apply hX (hX.image φ) (Face.mapOfInjective φ hφ X) G⟩

/-- `Fin 0 → Bool` has a single element, so it can be dropped from a product. -/
private def orderIsoProdUnique (α β : Type*) [Preorder α] [Preorder β] [Unique β] :
    α × β ≃o α where
  toEquiv := Equiv.prodUnique α β
  map_rel_iff' := by simp [Prod.le_def]

/-- The case `h = 0`: `pyrModel 0 B` is the image of `B` under `x ↦ (x, 0)`. -/
private theorem pyrModel_zero {B : Set V} (hB : Convex ℝ B) :
    pyrModel 0 B = pyrEmb 0 '' B := by
  rw [pyrModel_eq, range_eq_empty, union_empty, ← LinearMap.image_convexHull, hB.convexHull_eq]

private theorem pyrModel_orderIso_zero {B : Set V} (hB : PolytopeSet B) :
    ∃ e : Face (pyrModel 0 B) ≃o Face B × (Fin 0 → Bool), ∀ G,
      G.rank = (e G).1.rank + (Finset.univ.filter fun j ↦ (e G).2 j = true).card := by
  classical
  rw [pyrModel_zero hB.convex]
  obtain ⟨f, hf⟩ := exists_rank_orderIso_of_image (pyrEmb (V := V) 0).toAffineMap
    (fun x y hxy ↦ LinearMap.inl_injective hxy) (Y := pyrEmb 0 '' B) rfl hB
  refine ⟨f.symm.trans (orderIsoProdUnique _ _).symm, fun G ↦ ?_⟩
  simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero]
  change G.rank = (f.symm G).rank
  rw [← hf (f.symm G), f.apply_symm_apply]

/-- The linear identification `V × ℝ^(h+1) ≃ (V × ℝ^h) × ℝ`, splitting off the last coordinate. -/
private def pyrSplit (h : ℕ) : (V × (Fin (h + 1) → ℝ)) ≃ₗ[ℝ] (V × (Fin h → ℝ)) × ℝ where
  toFun p := ((p.1, Fin.init p.2), p.2 (Fin.last h))
  invFun q := (q.1.1, Fin.snoc (α := fun _ ↦ ℝ) q.1.2 q.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by simp
  right_inv q := by simp

private theorem pyrSplit_apply (h : ℕ) (p : V × (Fin (h + 1) → ℝ)) :
    pyrSplit h p = ((p.1, Fin.init p.2), p.2 (Fin.last h)) :=
  rfl

private theorem init_zero (h : ℕ) : Fin.init (0 : Fin (h + 1) → ℝ) = 0 :=
  rfl

private theorem init_single_last (h : ℕ) :
    Fin.init (Pi.single (Fin.last h) 1 : Fin (h + 1) → ℝ) = 0 := by
  ext i
  simp [Fin.init, (Fin.castSucc_lt_last i).ne]

/-- The embedding `y ↦ (y, 0)` of `V × ℝ^h` in `(V × ℝ^h) × ℝ`. -/
private abbrev pyrBase (h : ℕ) : (V × (Fin h → ℝ)) →ₗ[ℝ] (V × (Fin h → ℝ)) × ℝ :=
  LinearMap.inl ℝ (V × (Fin h → ℝ)) ℝ

/-- The apex `((0, 0), 1)` of the last pyramid step. -/
private def pyrApex (h : ℕ) : (V × (Fin h → ℝ)) × ℝ := ((0, 0), 1)

private theorem pyrSplit_image (h : ℕ) (B : Set V) :
    (pyrSplit (V := V) h).toLinearMap '' pyrModel (h + 1) B =
      convexHull ℝ (insert (pyrApex h) (pyrBase h '' pyrModel h B)) := by
  rw [pyrModel_eq, pyrModel_eq, LinearMap.image_convexHull, LinearMap.image_convexHull,
    insert_eq, convexHull_convexHull_union_right]
  congr 1
  ext q
  simp only [mem_image, mem_union, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨p, (⟨x, hx, rfl⟩ | ⟨j, rfl⟩), rfl⟩
    · exact Or.inr ⟨pyrEmb h x, Or.inl ⟨x, hx, rfl⟩, by simp [pyrSplit_apply, init_zero]⟩
    · induction j using Fin.lastCases with
      | last => exact Or.inl (by simp [pyrSplit_apply, pyrApex, init_single_last])
      | cast k =>
        refine Or.inr ⟨(0, Pi.single k 1), Or.inr ⟨k, rfl⟩, ?_⟩
        ext <;> simp [pyrSplit_apply, Fin.init, Pi.single_apply, Fin.ext_iff, k.isLt.ne']
  · rintro (rfl | ⟨y, (⟨x, hx, rfl⟩ | ⟨k, rfl⟩), rfl⟩)
    · exact ⟨_, Or.inr ⟨Fin.last h, rfl⟩, by simp [pyrSplit_apply, pyrApex, init_single_last]⟩
    · exact ⟨pyrEmb (h + 1) x, Or.inl ⟨x, hx, rfl⟩, by simp [pyrSplit_apply, init_zero]⟩
    · refine ⟨_, Or.inr ⟨k.castSucc, rfl⟩, ?_⟩
      ext <;> simp [pyrSplit_apply, Fin.init, Pi.single_apply, Fin.ext_iff, k.isLt.ne']

/-- `pyrModel (h + 1) B` is, after the linear identification `pyrSplit`, the pyramid over
`pyrModel h B × {0}` with apex `((0, 0), 1)`. -/
private theorem isPyramid_pyrBase {B : Set V} (hB : PolytopeSet B) (h : ℕ) :
    IsPyramid (convexHull ℝ (insert (pyrApex h) (pyrBase h '' pyrModel h B)))
      (pyrBase h '' pyrModel h B) (pyrApex h) := by
  have hp : PolytopeSet (pyrBase h '' pyrModel h B) :=
    PolytopeSet.image (pyrBase (V := V) h).toAffineMap (polytopeSet_pyrModel hB h)
  refine ⟨hp, fun ha ↦ ?_, rfl⟩
  have hle : affineSpan ℝ (pyrBase h '' pyrModel h B) ≤
      (LinearMap.ker (LinearMap.snd ℝ (V × (Fin h → ℝ)) ℝ)).toAffineSubspace := by
    refine affineSpan_le.2 ?_
    rintro _ ⟨y, -, rfl⟩
    simp
  have := hle ha
  simp [pyrApex] at this

/-- The order isomorphism `(Fin h → Bool) × Bool ≃o (Fin (h + 1) → Bool)` appending the last
coordinate. -/
private def orderIsoBoolSucc (h : ℕ) : (Fin h → Bool) × Bool ≃o (Fin (h + 1) → Bool) :=
  OrderIso.prodComm.trans (Fin.snocOrderIso (fun _ ↦ Bool))

private theorem card_filter_orderIsoBoolSucc (h : ℕ) (ε : Fin h → Bool) (b : Bool) :
    (Finset.univ.filter fun j ↦ orderIsoBoolSucc h (ε, b) j = true).card =
      (Finset.univ.filter fun j ↦ ε j = true).card + if b then 1 else 0 := by
  have key : ∀ j : Fin (h + 1), orderIsoBoolSucc h (ε, b) j = Fin.snoc (α := fun _ ↦ Bool) ε b j :=
    fun j ↦ by simp [orderIsoBoolSucc]
  simp only [key, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- The induction step: from `h` to `h + 1`, through the pyramid structure of
`pyrModel (h + 1) B` over `pyrModel h B × {0}`. -/
private theorem pyrModel_orderIso_succ {B : Set V} (hB : PolytopeSet B) (h : ℕ)
    (ih : ∃ e : Face (pyrModel h B) ≃o Face B × (Fin h → Bool), ∀ G,
      G.rank = (e G).1.rank + (Finset.univ.filter fun j ↦ (e G).2 j = true).card) :
    ∃ e : Face (pyrModel (h + 1) B) ≃o Face B × (Fin (h + 1) → Bool), ∀ G,
      G.rank = (e G).1.rank + (Finset.univ.filter fun j ↦ (e G).2 j = true).card := by
  classical
  obtain ⟨e, he⟩ := ih
  have hX := polytopeSet_pyrModel hB (h + 1)
  have hR := polytopeSet_pyrModel hB h
  have hpyr := isPyramid_pyrBase hB h
  obtain ⟨ep, hep⟩ := hpyr.exists_orderIso
  obtain ⟨ei, hei⟩ := exists_rank_orderIso_of_image (pyrBase (V := V) h).toAffineMap
    (fun x y hxy ↦ LinearMap.inl_injective hxy) (Y := pyrBase h '' pyrModel h B) rfl hR
  obtain ⟨ef, hef⟩ := exists_rank_orderIso_of_image
    (pyrSplit (V := V) h).toLinearMap.toAffineMap (pyrSplit h).injective
    (Y := convexHull ℝ (insert (pyrApex h) (pyrBase h '' pyrModel h B))) (pyrSplit_image h B) hX
  refine ⟨ef.trans (ep.trans ((orderIsoProdCongr ei.symm (OrderIso.refl Bool)).trans
    ((orderIsoProdCongr e (OrderIso.refl Bool)).trans ((OrderIso.prodAssoc _ _ _).trans
      (orderIsoProdCongr (OrderIso.refl _) (orderIsoBoolSucc h)))))), fun G ↦ ?_⟩
  have h1 := hef G
  have h2 := (hep (ef G)).2.2
  have h3 := he (ei.symm (ep (ef G)).1)
  have h4 := hei (ei.symm (ep (ef G)).1)
  rw [ei.apply_symm_apply] at h4
  change G.rank = (e (ei.symm (ep (ef G)).1)).1.rank + (Finset.univ.filter fun j ↦
    orderIsoBoolSucc h ((e (ei.symm (ep (ef G)).1)).2, (ep (ef G)).2) j = true).card
  rw [card_filter_orderIsoBoolSucc]
  omega

/-- The face poset of the `h`-fold pyramid `pyrModel h B` over a polytope
`B` is order isomorphic to `Face B × {0, 1}^h` (product and pointwise orders), and the rank of
`(K, ε)` is `rk K + #{j | ε j = 1}`. The statement includes `B = ∅`, where `pyrModel h ∅` is the
hull of the `h` apices. -/
theorem pyrModel_orderIso {B : Set V} (hB : PolytopeSet B) (h : ℕ) :
    ∃ e : Face (pyrModel h B) ≃o Face B × (Fin h → Bool), ∀ G,
      G.rank = (e G).1.rank + (Finset.univ.filter fun j ↦ (e G).2 j = true).card := by
  induction h with
  | zero => exact pyrModel_orderIso_zero hB
  | succ h ih => exact pyrModel_orderIso_succ hB h ih

end Pyramid

end KalaiD5
