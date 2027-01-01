/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.Geometry.FaceCovers

/-!
# The polygonal link of a face of corank three

Let `X` be a polytope of dimension `d` and `C` a face with `rk C + 2 = d` (so `dim C = d - 3`).
By `PolytopeSet.exists_orderIso_Icc` the interval `[C, X]` of faces is the face poset of a polygon
`Y₀` (rank shift `rk C`); the facets containing `C` are its edges and the ridges containing `C` are
its vertices. The oriented labelling `PolytopeSet.exists_polygon_labelling` of `Y₀` gives:

* `PolytopeSet.exists_polygonLink`: there are `q ≥ 3` facets and `q` ridges containing `C`, and the
  facets can be indexed by `ZMod q` so that consecutive facets meet in a ridge containing `C`.

The triangle test is in `KalaiD5/Geometry/PolygonLink2.lean`.
No dimension-five hypothesis is used anywhere.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The interval `[C, X]` is a polygon -/

/-- The faces containing a face `C` of corank three form (via a rank-lowering order isomorphism)
the face poset of a polytope of vector-span dimension `2`. -/
private theorem exists_polygon_model {X : Set E} (hX : PolytopeSet X) {d : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = d) {C : Face X} (hC : C.rank + 2 = d) :
    ∃ Y : Set E, PolytopeSet Y ∧ finrank ℝ (vectorSpan ℝ Y) = 2 ∧
      ∃ Ψ : {H : Face X // C ≤ H} ≃o Face Y, ∀ H, (Ψ H).rank + C.rank = H.val.rank := by
  have hXne : X.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  set T : Face X := ⟨X, IsFaceOf.self hX.convex⟩ with hT
  have hTrank : T.rank = d + 1 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one T hXne]
    exact congrArg (· + 1) hd
  have hCT : C ≤ T := C.isFaceOf.isExtreme.subset
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hCT
  let Ψ' : {H : Face X // C ≤ H} ≃o Face Y :=
    { toFun := fun H ↦ Ψ ⟨H.val, H.property, H.val.isFaceOf.isExtreme.subset⟩
      invFun := fun K ↦ ⟨(Ψ.symm K).val, (Ψ.symm K).property.1⟩
      left_inv := fun H ↦ by simp
      right_inv := fun K ↦ Ψ.apply_symm_apply K
      map_rel_iff' := Ψ.le_iff_le }
  have hrk : ∀ H, (Ψ' H).rank + C.rank = H.val.rank := fun H ↦ hΨ _
  -- the top face of `Y` is the image of `X`, hence has rank `3`
  set TY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
  have hTY : TY = Ψ' ⟨T, hCT⟩ :=
    le_antisymm (Ψ.symm_apply_le.1 (Ψ.symm TY).property.2)
      (Ψ' ⟨T, hCT⟩).isFaceOf.isExtreme.subset
  have h3 : TY.rank = 3 := by
    have := hrk ⟨T, hCT⟩
    rw [← hTY] at this
    change TY.rank + C.rank = T.rank at this
    omega
  have hYne : Y.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by
    have := (Face.rank_eq_zero_iff TY).2 h
    omega
  refine ⟨Y, hY, ?_, Ψ', hrk⟩
  have := Face.rank_eq_finrank_vectorSpan_add_one TY hYne
  change TY.rank = finrank ℝ (vectorSpan ℝ Y) + 1 at this
  omega

/-! ### Labelled polygons: edges and vertices as faces -/

section Labelled

variable {Y : Set E} {n : ℕ} {x : Fin (n + 3) → E}

private lemma val_add_one (i : Fin (n + 3)) :
    (i + 1).val = if i.val = n + 2 then 0 else i.val + 1 := by
  rw [Fin.val_add_one]
  simp [Fin.ext_iff]

private lemma fin_ne_add_one (i : Fin (n + 3)) : i ≠ i + 1 := by
  intro h
  have := congrArg Fin.val h
  rw [val_add_one] at this
  split_ifs at this <;> omega

private lemma fin_add_one_add_one_ne (k : Fin (n + 3)) : k + 1 + 1 ≠ k := by
  intro h
  have := congrArg Fin.val h
  rw [val_add_one, val_add_one] at this
  split_ifs at this <;> omega

/-- The edge `[x i, x (i + 1)]` of a polygon, as a face. -/
private def polyEdge (hcons : ∀ i : Fin (n + 3), IsEdge Y (x i) (x (i + 1))) (i : Fin (n + 3)) :
    Face Y :=
  ⟨segment ℝ (x i) (x (i + 1)), (isEdge_iff_isFaceOf_segment.1 (hcons i)).2⟩

/-- The vertex `x k` of a polygon, as a face. -/
private def polyVertex (hrange : Set.range x = extremePoints ℝ Y) (k : Fin (n + 3)) : Face Y :=
  ⟨{x k}, convex_singleton _, isExtreme_singleton.2 (hrange ▸ mem_range_self k)⟩

private lemma rank_polyEdge (hinj : Function.Injective x)
    (hcons : ∀ i : Fin (n + 3), IsEdge Y (x i) (x (i + 1))) (i : Fin (n + 3)) :
    (polyEdge hcons i).rank = 2 :=
  (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 (hinj.ne (fin_ne_add_one i))

private lemma rank_polyVertex (hY : PolytopeSet Y) (hrange : Set.range x = extremePoints ℝ Y)
    (k : Fin (n + 3)) : (polyVertex hrange k).rank = 1 :=
  (Face.rank_eq_one_iff hY _).2 ⟨x k, hrange ▸ mem_range_self k, rfl⟩

private lemma polyVertex_le_polyEdge_iff (hinj : Function.Injective x)
    (hrange : Set.range x = extremePoints ℝ Y)
    (hcons : ∀ i : Fin (n + 3), IsEdge Y (x i) (x (i + 1))) (i k : Fin (n + 3)) :
    polyVertex hrange k ≤ polyEdge hcons i ↔ k = i ∨ k = i + 1 := by
  rw [← SetLike.coe_subset_coe]
  change {x k} ⊆ segment ℝ (x i) (x (i + 1)) ↔ _
  rw [singleton_subset_iff]
  constructor
  · intro hk
    have hext : x k ∈ extremePoints ℝ Y := hrange ▸ mem_range_self k
    have hF := (isEdge_iff_isFaceOf_segment.1 (hcons i)).2
    have : x k ∈ extremePoints ℝ (segment ℝ (x i) (x (i + 1))) := by
      rw [hF.extremePoints_eq]
      exact ⟨hk, hext⟩
    rw [extremePoints_segment] at this
    rcases this with h | h
    exacts [Or.inl (hinj h), Or.inr (hinj h)]
  · rintro (rfl | rfl)
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

private lemma polyEdge_injective (hinj : Function.Injective x)
    (hrange : Set.range x = extremePoints ℝ Y)
    (hcons : ∀ i : Fin (n + 3), IsEdge Y (x i) (x (i + 1))) : Function.Injective (polyEdge
      hcons) := by
  intro i j hij
  have h₁ := (polyVertex_le_polyEdge_iff hinj hrange hcons j i).1
    (hij ▸ (polyVertex_le_polyEdge_iff hinj hrange hcons i i).2 (Or.inl rfl))
  have h₂ := (polyVertex_le_polyEdge_iff hinj hrange hcons j (i + 1)).1
    (hij ▸ (polyVertex_le_polyEdge_iff hinj hrange hcons i (i + 1)).2 (Or.inr rfl))
  rcases h₁ with h₁ | h₁
  · exact h₁
  · rcases h₂ with h₂ | h₂
    · rw [h₁] at h₂
      exact absurd h₂ (fin_add_one_add_one_ne j)
    · exact add_right_cancel h₂

private lemma polyVertex_injective (hinj : Function.Injective x)
    (hrange : Set.range x = extremePoints ℝ Y) : Function.Injective (polyVertex hrange) :=
      fun _ _ h ↦
  hinj (singleton_eq_singleton_iff.1 (congrArg (fun F : Face Y ↦ (F : Set E)) h))

private lemma exists_polyEdge_eq (hY : PolytopeSet Y)
    (hedge : ∀ y z, IsEdge Y y z ↔
      ∃ i : Fin (n + 3), (y = x i ∧ z = x (i + 1)) ∨ (y = x (i + 1) ∧ z = x i))
    (hcons : ∀ i : Fin (n + 3), IsEdge Y (x i) (x (i + 1))) {G : Face Y} (hG : G.rank = 2) :
    ∃ i, polyEdge hcons i = G := by
  obtain ⟨v, -, w, -, -, hGvw⟩ := (G.rank_eq_two_iff hY).1 hG
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hedge v w).1 ⟨G, hG, hGvw⟩
  · exact ⟨i, SetLike.coe_injective hGvw.symm⟩
  · exact ⟨i, SetLike.coe_injective (hGvw.trans (segment_symm ℝ _ _)).symm⟩

private lemma exists_polyVertex_eq (hY : PolytopeSet Y) (hrange : Set.range x = extremePoints ℝ Y)
    {G : Face Y} (hG : G.rank = 1) : ∃ k, polyVertex hrange k = G := by
  obtain ⟨v, hv, hGv⟩ := (Face.rank_eq_one_iff hY G).1 hG
  obtain ⟨k, rfl⟩ : v ∈ range x := hrange ▸ hv
  exact ⟨k, SetLike.coe_injective hGv.symm⟩

end Labelled

/-! ### The polygonal link -/

/-- **The polygonal link of a face of corank three**. If
`C` is a face of a polytope `X` with `rk C + 2 = dim X`, then at least `3` facets contain `C`, the
number of ridges (faces of rank `d - 1`) containing `C` equals the number of facets containing
`C`, and the facets containing `C` can be indexed by `ZMod q` (`q` their number) so that
consecutive facets meet exactly in a ridge containing `C`. -/
theorem PolytopeSet.exists_polygonLink {X : Set E} (hX : PolytopeSet X) {d : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = d) {C : Face X} (hC : C.rank + 2 = d) :
    3 ≤ Nat.card {H : Face X // C ≤ H ∧ H.rank = d} ∧
      Nat.card {R : Face X // C ≤ R ∧ R.rank + 1 = d} =
        Nat.card {H : Face X // C ≤ H ∧ H.rank = d} ∧
      ∃ e : ZMod (Nat.card {H : Face X // C ≤ H ∧ H.rank = d}) ≃
          {H : Face X // C ≤ H ∧ H.rank = d},
        ∀ i, ∃ R : Face X, C ≤ R ∧ R.rank + 1 = d ∧ ((e i).val : Set E) ∩ (e (i + 1)).val = R := by
  obtain ⟨Y, hY, h2, Ψ, hΨ⟩ := exists_polygon_model hX hd hC
  obtain ⟨n, x, hinj, hrange, hedge⟩ := hY.exists_polygon_labelling h2
  have hcons : ∀ i : Fin (n + 3), IsEdge Y (x i) (x (i + 1)) :=
    fun i ↦ (hedge _ _).2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  -- facets and ridges containing `C`, indexed by edges and vertices of the polygon
  let Φ : Fin (n + 3) → {H : Face X // C ≤ H ∧ H.rank = d} := fun i ↦
    ⟨(Ψ.symm (polyEdge hcons i)).val, (Ψ.symm _).property, by
      have := hΨ (Ψ.symm (polyEdge hcons i))
      rw [Ψ.apply_symm_apply, rank_polyEdge hinj hcons] at this
      omega⟩
  let Θ : Fin (n + 3) → {R : Face X // C ≤ R ∧ R.rank + 1 = d} := fun k ↦
    ⟨(Ψ.symm (polyVertex hrange k)).val, (Ψ.symm _).property, by
      have := hΨ (Ψ.symm (polyVertex hrange k))
      rw [Ψ.apply_symm_apply, rank_polyVertex hY hrange] at this
      omega⟩
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun i j h ↦ polyEdge_injective hinj hrange hcons (Ψ.symm.injective ?_), fun H ↦ ?_⟩
    · have h' : (Ψ.symm (polyEdge hcons i)).val = (Ψ.symm (polyEdge hcons j)).val :=
        congrArg (fun H : {H : Face X // C ≤ H ∧ H.rank = d} ↦ H.val) h
      exact Subtype.ext h'
    have hr : (Ψ ⟨H.val, H.property.1⟩).rank = 2 := by
      have := hΨ ⟨H.val, H.property.1⟩
      change _ + C.rank = H.val.rank at this
      omega
    obtain ⟨i, hi⟩ := exists_polyEdge_eq hY hedge hcons hr
    refine ⟨i, Subtype.ext ?_⟩
    change (Ψ.symm (polyEdge hcons i)).val = H.val
    rw [hi]
    exact congrArg Subtype.val (Ψ.symm_apply_apply _)
  have hΘ : Function.Bijective Θ := by
    refine ⟨fun i j h ↦ polyVertex_injective hinj hrange (Ψ.symm.injective ?_), fun R ↦ ?_⟩
    · have h' : (Ψ.symm (polyVertex hrange i)).val = (Ψ.symm (polyVertex hrange j)).val :=
        congrArg (fun R : {R : Face X // C ≤ R ∧ R.rank + 1 = d} ↦ R.val) h
      exact Subtype.ext h'
    have hr : (Ψ ⟨R.val, R.property.1⟩).rank = 1 := by
      have := hΨ ⟨R.val, R.property.1⟩
      change _ + C.rank = R.val.rank at this
      omega
    obtain ⟨k, hk⟩ := exists_polyVertex_eq hY hrange hr
    refine ⟨k, Subtype.ext ?_⟩
    change (Ψ.symm (polyVertex hrange k)).val = R.val
    rw [hk]
    exact congrArg Subtype.val (Ψ.symm_apply_apply _)
  have hqF : Nat.card {H : Face X // C ≤ H ∧ H.rank = d} = n + 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hqR : Nat.card {R : Face X // C ≤ R ∧ R.rank + 1 = d} = n + 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective Θ hΘ), Nat.card_eq_fintype_card, Fintype.card_fin]
  -- consecutive facets meet in the ridge at the shared vertex
  have hmeet : ∀ j : Fin (n + 3), ∃ R : Face X, C ≤ R ∧ R.rank + 1 = d ∧
      ((Φ j).val : Set E) ∩ (Φ (j + 1)).val = R := by
    intro j
    refine ⟨(Θ (j + 1)).val, (Θ (j + 1)).property.1, (Θ (j + 1)).property.2, ?_⟩
    have hle₁ : (Θ (j + 1)).val ≤ (Φ j).val :=
      (Ψ.symm.le_iff_le (x := polyVertex hrange (j + 1)) (y := polyEdge hcons j)).2
        ((polyVertex_le_polyEdge_iff hinj hrange hcons j (j + 1)).2 (Or.inr rfl))
    have hle₂ : (Θ (j + 1)).val ≤ (Φ (j + 1)).val :=
      (Ψ.symm.le_iff_le (x := polyVertex hrange (j + 1)) (y := polyEdge hcons (j + 1))).2
        ((polyVertex_le_polyEdge_iff hinj hrange hcons (j + 1) (j + 1)).2 (Or.inl rfl))
    exact Face.coe_inter_eq_of_rank_eq_add_one hX hle₁ hle₂
      (by have := (Φ j).property.2; have := (Θ (j + 1)).property.2; omega)
      (by have := (Φ (j + 1)).property.2; have := (Θ (j + 1)).property.2; omega)
      (fun h ↦ fin_ne_add_one j (hΦ.1 (Subtype.ext h)))
  refine ⟨by omega, hqR.trans hqF.symm, ?_⟩
  rw [hqF]
  refine ⟨(ZMod.finEquiv (n + 3)).symm.toEquiv.trans (Equiv.ofBijective Φ hΦ), fun i ↦ ?_⟩
  simpa using hmeet ((ZMod.finEquiv (n + 3)).symm i)

end KalaiD5
