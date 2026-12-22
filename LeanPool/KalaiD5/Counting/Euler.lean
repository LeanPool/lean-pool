/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceInterval

/-!
# Euler's relation by the halfspace sweep

`X` is a polytope in an arbitrary real vector space (no finite dimension, no topology). Sums run
over the finite type `Face X` (`PolytopeSet.finite_face`) and include the empty face and `X`.
* `PolytopeSet.finsum_faces_subset_halfspace`: the faces of `X` contained in the
  open halfspace `U = {ℓ > c}` have signed count `∑ (-1) ^ rk K = 0` if `X` meets `U`, and `1`
  otherwise (then only `∅` lies in `U`). By strong induction on `rk X`:
  - Step 0: a face lies in a convex set iff its vertices do (`IsFaceOf.subset_iff_of_convex`);
  - Step 2: perturb `ℓ` to be injective on the vertices without changing which vertices lie in
    `U` (`exists_dual_injOn_lt_iff`). The perturbation is `ℓ' = M ℓ + μ = M (ℓ + ε μ)` with
    `ε = 1 / M`, for `μ` injective on the vertices (`exists_dual_injOn_of_finite`), threshold
    `M c + C` with `μ ≤ C` on the vertices, and `M` large avoiding finitely many values;
  - Step 3: a nonempty face `K ⊆ U` has a unique lowest vertex `v`, characterised by `v ∈ K` and
    `K ⊆ {ℓ ≥ ℓ v}`;
  - Step 4: the faces with lowest vertex `v` correspond to the faces of the vertex figure
    `X ∩ {g = δ}` contained in `{ℓ > ℓ v}`, with rank shift one;
  - Step 5: only the top vertex contributes, with `-1`.
* `PolytopeSet.finsum_neg_one_pow_rank`: for nonempty `X`, `∑ (-1) ^ rk K = 0`.
  This is the case `ℓ = 0`, `c = -1`.
* `PolytopeSet.finsum_Icc_neg_one_pow_rank`: for faces `F < G`, the
  signed count of the interval `[F, G]` vanishes, through `PolytopeSet.exists_orderIso_Icc`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Step 0: vertex form -/

/-- A face `K` of a polytope `X` lies in a convex set `U` iff every vertex of `X` in `K` lies in
`U`, since `K = conv (K ∩ V(X))`. -/
theorem IsFaceOf.subset_iff_of_convex {K U : Set E} (hX : PolytopeSet X) (hK : IsFaceOf K X)
    (hU : Convex ℝ U) : K ⊆ U ↔ ∀ v ∈ Set.extremePoints ℝ X, v ∈ K → v ∈ U :=
  ⟨fun h _ _ hv ↦ h hv, fun h ↦ (hK.convexHull_inter_extremePoints hX).symm.trans_subset
    (convexHull_min (fun v hv ↦ h v hv.2 hv.1) hU)⟩

/-- A polytope `X` meets the open halfspace `{ℓ > c}` iff one of its vertices does. -/
theorem PolytopeSet.inter_halfspace_nonempty_iff (hX : PolytopeSet X) (ℓ : Module.Dual ℝ E)
    (c : ℝ) : (X ∩ {x | c < ℓ x}).Nonempty ↔ ∃ v ∈ Set.extremePoints ℝ X, c < ℓ v := by
  refine ⟨fun ⟨x, hxX, hx⟩ ↦ ?_, fun ⟨v, hv, hcv⟩ ↦ ⟨v, extremePoints_subset hv, hcv⟩⟩
  by_contra! h
  rw [← hX.convexHull_extremePoints] at hxX
  have hsubset : extremePoints ℝ X ⊆ {y | ℓ y ≤ c} := h
  have hle : ℓ x ≤ c := convexHull_min hsubset (convex_halfSpace_le ℓ.isLinear c) hxX
  exact hle.not_gt hx

/-! ### Step 2: general position -/

/-- For a finite set `V`, every functional `ℓ` and threshold `c` can be replaced by a functional
`ℓ'` injective on `V` and a threshold `c'` defining an open halfspace with the same points of `V`.
Here `ℓ' = M ℓ + μ` and `c' = M c + C`, where `μ` is injective on `V`, `μ ≤ C` on `V`, and `M ≥ 0`
is large and avoids finitely many values. -/
theorem exists_dual_injOn_lt_iff {V : Set E} (hV : V.Finite) (ℓ : Module.Dual ℝ E) (c : ℝ) :
    ∃ (ℓ' : Module.Dual ℝ E) (c' : ℝ), Set.InjOn ℓ' V ∧ ∀ v ∈ V, (c' < ℓ' v ↔ c < ℓ v) := by
  obtain ⟨μ, hμ⟩ := exists_dual_injOn_of_finite hV
  obtain ⟨C, hC⟩ := (hV.image μ).bddAbove
  -- The values of `M` at which `M ℓ + μ` takes the same value at two points of `V`.
  set D := (fun p : E × E ↦ (μ p.2 - μ p.1) / (ℓ p.1 - ℓ p.2)) '' (V ×ˢ V)
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 0 ≤ M ∧ M ∉ D ∧
      ∀ v ∈ {v ∈ V | c < ℓ v}, C - μ v < M * (ℓ v - c) := by
    refine (Filter.eventually_ge_atTop 0).and
      ((((hV.prod hV).image _).eventually_cofinite_notMem.filter_mono Filter.atTop_le_cofinite).and
        ((Filter.eventually_all_finite (hV.subset (sep_subset _ _))).2 fun v hv ↦ ?_))
    exact (Filter.tendsto_id.atTop_mul_const (sub_pos.2 hv.2)).eventually_gt_atTop _
  obtain ⟨M, hM0, hMD, hMv⟩ := hev.exists
  have hℓ' : ∀ x, (M • ℓ + μ) x = M * ℓ x + μ x := fun x ↦ rfl
  refine ⟨M • ℓ + μ, M * c + C, fun v hv w hw h ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hℓ', hℓ'] at h
    by_cases hvw : ℓ v = ℓ w
    · exact hμ hv hw (by rw [hvw] at h; linarith)
    · refine (hMD ⟨(v, w), ⟨hv, hw⟩, ?_⟩).elim
      change (μ w - μ v) / (ℓ v - ℓ w) = M
      rw [div_eq_iff (sub_ne_zero.2 hvw)]
      linarith
  · have hμC : μ v ≤ C := hC ⟨v, hv, rfl⟩
    rw [hℓ']
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hle
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hle) hM0]
    · have := hMv v ⟨hv, h⟩
      linarith

/-- Two open halfspaces containing the same vertices of a polytope `X` contain the same faces of
`X`, so their signed face counts agree (Steps 0 and 2). -/
private theorem finsum_congr_halfspace (hX : PolytopeSet X) {ℓ ℓ' : Module.Dual ℝ E} {c c' : ℝ}
    (h : ∀ v ∈ Set.extremePoints ℝ X, (c' < ℓ' v ↔ c < ℓ v)) :
    (∑ᶠ (K : Face X) (_ : (K : Set E) ⊆ {x | c' < ℓ' x}), (-1 : ℤ) ^ K.rank) =
      ∑ᶠ (K : Face X) (_ : (K : Set E) ⊆ {x | c < ℓ x}), (-1 : ℤ) ^ K.rank := by
  refine finsum_congr fun K ↦ finsum_congr_Prop (propext ?_) fun _ ↦ rfl
  exact (K.isFaceOf.subset_iff_of_convex hX (convex_halfSpace_gt ℓ'.isLinear c')).trans
    ((forall₂_congr fun v hv ↦ imp_congr_right fun _ ↦ h v hv).trans
      (K.isFaceOf.subset_iff_of_convex hX (convex_halfSpace_gt ℓ.isLinear c)).symm)

/-! ### Step 1: the empty case -/

/-- If `X` does not meet `U`, the only face of `X` contained in `U` is `∅`, and the signed count
is `1`. -/
private theorem finsum_faces_subset_eq_one {U : Set E} (h : ¬ (X ∩ U).Nonempty) :
    (∑ᶠ (K : Face X) (_ : (K : Set E) ⊆ U), (-1 : ℤ) ^ K.rank) = 1 := by
  have hset : {K : Face X | (K : Set E) ⊆ U} = {⟨∅, IsFaceOf.empty⟩} := by
    ext K
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hK ↦ SetLike.coe_injective (eq_empty_of_forall_notMem fun x hx ↦
      h ⟨x, K.isFaceOf.isExtreme.subset hx, hK hx⟩), ?_⟩
    rintro rfl
    exact empty_subset U
  change ∑ᶠ K ∈ {K : Face X | (K : Set E) ⊆ U}, (-1 : ℤ) ^ K.rank = 1
  rw [hset, finsum_mem_singleton, (Face.rank_eq_zero_iff _).2 rfl, pow_zero]

/-! ### Step 4: faces with a given lowest vertex and the vertex figure -/

/-- The point `q_w` where the segment `[v, w]` crosses `{g = δ}` lies in every convex set
containing `v` and `w`, and `ℓ q_w - ℓ v` is a positive multiple of `ℓ w - ℓ v`. -/
private theorem exists_cut_point {K : Set E} (hK : Convex ℝ K) {v w : E} (hvK : v ∈ K)
    (hwK : w ∈ K) {g : Module.Dual ℝ E} {δ : ℝ} (hδ : δ < g v) (hgw : g w < δ)
    (ℓ : Module.Dual ℝ E) :
    ∃ q ∈ K ∩ {x | g x = δ}, ∃ t : ℝ, 0 < t ∧ ℓ q = ℓ v + t * (ℓ w - ℓ v) := by
  obtain ⟨h0, h1⟩ := PolytopeSet.cut_param_mem hδ hgw
  refine ⟨_, ⟨hK.lineMap_mem hvK hwK ⟨h0.le, h1.le⟩,
    PolytopeSet.apply_lineMap_cut g δ (hgw.trans hδ).ne⟩, _, h0, ?_⟩
  rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
  ring

variable {ℓ : Module.Dual ℝ E} {v : E} {g : Module.Dual ℝ E} {δ : ℝ}

/-- For `ℓ` injective on the vertices of `X`, a face `K ∋ v`
lies in `{ℓ ≥ ℓ v}` iff its section `K ∩ {g = δ}` by the cutting hyperplane lies in
`{ℓ > ℓ v}`. -/
private theorem subset_ge_iff_inter_hyperplane_subset (hX : PolytopeSet X)
    (hinj : Set.InjOn ℓ (Set.extremePoints ℝ X)) (hv : v ∈ Set.extremePoints ℝ X)
    (hδ : δ < g v) (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) {K : Set E}
    (hK : IsFaceOf K X) (hvK : v ∈ K) :
    K ⊆ {x | ℓ v ≤ ℓ x} ↔ K ∩ {x | g x = δ} ⊆ {x | ℓ v < ℓ x} := by
  refine ⟨fun hKv p ⟨hpK, hpδ⟩ ↦ ?_, fun h ↦ ?_⟩
  · refine (show ℓ v ≤ ℓ p from hKv hpK).lt_of_ne fun hp ↦ ?_
    -- `p` minimises `ℓ` on `K`; the minimisers form the convex hull of the vertices of `K` where
    -- `ℓ` is minimal, and `v` is the only such vertex.
    have hpmin : p ∈ {x ∈ K | ∀ y ∈ K, (-ℓ) y ≤ (-ℓ) x} :=
      ⟨hpK, fun y hy ↦ by simpa [← hp] using hKv hy⟩
    rw [(hK.polytopeSet hX).argmax_eq_convexHull] at hpmin
    have hsub : {w ∈ Set.extremePoints ℝ K | ∀ y ∈ K, (-ℓ) y ≤ (-ℓ) w} ⊆ {v} := by
      rintro w ⟨hw, hwmin⟩
      rw [hK.extremePoints_eq] at hw
      refine hinj hw.2 hv (le_antisymm ?_ (hKv hw.1))
      simpa using hwmin v hvK
    have hpv : p = v := convexHull_min hsub (convex_singleton v) hpmin
    have hgp : g p = δ := hpδ
    exact hδ.ne' (hpv ▸ hgp)
  · refine (hK.subset_iff_of_convex hX (convex_halfSpace_ge ℓ.isLinear (ℓ v))).2 fun w hw hwK ↦ ?_
    by_cases hwv : w = v
    · exact hwv ▸ le_refl (ℓ v)
    obtain ⟨q, hq, t, ht, hℓq⟩ := exists_cut_point hK.convex hvK hwK hδ (hW w hw hwv) ℓ
    have := h hq
    change ℓ v < ℓ q at this
    change ℓ v ≤ ℓ w
    nlinarith

/-- For `ℓ` injective on the vertices of `X`, the signed count of
the faces `K ∋ v` of `X` with `K ⊆ {ℓ ≥ ℓ v}` is minus the signed count of the faces of the vertex
figure `X ∩ {g = δ}` contained in `{ℓ > ℓ v}`. The map is `K ↦ K ∩ {g = δ}`, and it lowers ranks by
one. -/
private theorem finsum_lowest_eq (hX : PolytopeSet X) (hinj : Set.InjOn ℓ (Set.extremePoints ℝ X))
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) :
    ∑ᶠ K ∈ {K : Face X | v ∈ (K : Set E) ∧ (K : Set E) ⊆ {x | ℓ v ≤ ℓ x}}, (-1 : ℤ) ^ K.rank =
      -∑ᶠ (K' : Face (X ∩ {x | g x = δ})) (_ : (K' : Set E) ⊆ {x | ℓ v < ℓ x}),
        (-1 : ℤ) ^ K'.rank := by
  have hY := hX.polytopeSet_inter_hyperplane hv hδ hW
  have := hY.finite_face
  let cut : Face X → Face (X ∩ {x | g x = δ}) := fun K ↦
    ⟨_, K.isFaceOf.inter_convex (convex_hyperplane g.isLinear δ)⟩
  have hiff := fun (K : Face X) (hvK : v ∈ (K : Set E)) ↦
    subset_ge_iff_inter_hyperplane_subset hX hinj hv hδ hW K.isFaceOf hvK
  change _ = -∑ᶠ K' ∈ {K' : Face (X ∩ {x | g x = δ}) | (K' : Set E) ⊆ {x | ℓ v < ℓ x}},
    (-1 : ℤ) ^ K'.rank
  rw [← finsum_mem_neg_distrib _ (Set.toFinite _)]
  refine finsum_mem_eq_of_bijOn cut ⟨fun K hK ↦ (hiff K hK.1).1 hK.2, fun K₁ hK₁ K₂ hK₂ h ↦ ?_,
    fun K' hK' ↦ ?_⟩ fun K hK ↦ ?_
  · have h' : (K₁ : Set E) ∩ {x | g x = δ} = (K₂ : Set E) ∩ {x | g x = δ} :=
      congrArg (fun K : Face (X ∩ {x | g x = δ}) ↦ (K : Set E)) h
    have h₁₂ := hX.inter_hyperplane_subset_iff hv hδ hW K₁.isFaceOf K₂.isFaceOf hK₁.1 hK₂.1
    have h₂₁ := hX.inter_hyperplane_subset_iff hv hδ hW K₂.isFaceOf K₁.isFaceOf hK₂.1 hK₁.1
    exact SetLike.coe_injective (subset_antisymm (h₁₂.1 h'.le) (h₂₁.1 h'.ge))
  · obtain ⟨K, hK, hvK, hKK'⟩ := hX.exists_isFaceOf_inter_hyperplane_eq hv hδ hW K'.isFaceOf
    refine ⟨⟨K, hK⟩, ⟨hvK, (hiff ⟨K, hK⟩ hvK).2 ?_⟩, SetLike.coe_injective hKK'⟩
    change K ∩ {x | g x = δ} ⊆ {x | ℓ v < ℓ x}
    rw [hKK']
    exact hK'
  · rw [← Face.rank_inter_hyperplane_add_one hX hv hδ hW K (cut K) hK.1 rfl, pow_succ, mul_neg_one]

/-! ### Steps 3 and 5: the lowest-vertex partition -/

/-- The vertex figure `X ∩ {g = δ}` at `v` meets `{ℓ > ℓ v}` iff some vertex `w` of `X` has
`ℓ w > ℓ v`. -/
private theorem inter_hyperplane_inter_nonempty_iff (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) :
    (X ∩ {x | g x = δ} ∩ {x | ℓ v < ℓ x}).Nonempty ↔
      ∃ w ∈ Set.extremePoints ℝ X, ℓ v < ℓ w := by
  refine ⟨fun ⟨p, ⟨hpX, _⟩, hp⟩ ↦ (hX.inter_halfspace_nonempty_iff ℓ (ℓ v)).1 ⟨p, hpX, hp⟩,
    fun ⟨w, hw, hlt⟩ ↦ ?_⟩
  have hwv : w ≠ v := fun h ↦ (h ▸ hlt).false
  obtain ⟨q, hq, t, ht, hℓq⟩ := exists_cut_point hX.convex (extremePoints_subset hv)
    (extremePoints_subset hw) hδ (hW w hw hwv) ℓ
  refine ⟨q, hq, ?_⟩
  change ℓ v < ℓ q
  nlinarith

open Classical in
/-- The inductive step of the sweep lemma, for `ℓ` injective on the vertices of `X`
and `X` meeting `{ℓ > c}`, given the lemma for polytopes of smaller rank. -/
private theorem sweep_step (hX : PolytopeSet X) {c : ℝ}
    (hinj : Set.InjOn ℓ (Set.extremePoints ℝ X)) (hne : (X ∩ {x | c < ℓ x}).Nonempty)
    (ih : ∀ (Y : Set E) (hY : PolytopeSet Y),
      (⟨Y, IsFaceOf.self hY.convex⟩ : Face Y).rank <
        (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank →
      ∀ (ℓ : Module.Dual ℝ E) (c : ℝ),
        (∑ᶠ (K : Face Y) (_ : (K : Set E) ⊆ {x | c < ℓ x}), (-1 : ℤ) ^ K.rank) =
          if (Y ∩ {x | c < ℓ x}).Nonempty then 0 else 1) :
    (∑ᶠ (K : Face X) (_ : (K : Set E) ⊆ {x | c < ℓ x}), (-1 : ℤ) ^ K.rank) = 0 := by
  have := hX.finite_face
  set A := {v ∈ Set.extremePoints ℝ X | c < ℓ v} with hA
  have hAfin : A.Finite := hX.extremePoints_finite.subset (sep_subset _ _)
  -- `T v`: the faces with lowest vertex `v`.
  set T : E → Set (Face X) := fun v ↦ {K | v ∈ (K : Set E) ∧ (K : Set E) ⊆ {x | ℓ v ≤ ℓ x}}
  set e : Face X := ⟨∅, IsFaceOf.empty⟩
  -- Step 3: the faces in `{ℓ > c}` are `∅` and the faces with lowest vertex in `A`.
  have hpart : {K : Face X | (K : Set E) ⊆ {x | c < ℓ x}} = insert e (⋃ v ∈ A, T v) := by
    ext K
    simp only [mem_ofPred_eq, mem_insert_iff, mem_iUnion, exists_prop, T]
    refine ⟨fun hKU ↦ ?_, ?_⟩
    · rcases (K : Set E).eq_empty_or_nonempty with h | h
      · exact Or.inl (SetLike.coe_injective h)
      obtain ⟨v, hv, hmin⟩ := (K.isFaceOf.polytopeSet hX).exists_mem_extremePoints_forall_le h (-ℓ)
      have hvK : v ∈ (K : Set E) := extremePoints_subset hv
      refine Or.inr ⟨v, ⟨(K.isFaceOf.extremePoints_eq ▸ hv).2, hKU hvK⟩, hvK, fun x hx ↦ ?_⟩
      simpa using hmin x hx
    · rintro (rfl | ⟨v, ⟨-, hcv⟩, -, hKv⟩)
      · exact empty_subset _
      · exact fun x hx ↦ hcv.trans_le (hKv hx)
  have he : e ∉ ⋃ v ∈ A, T v := by
    simp only [mem_iUnion, not_exists]
    exact fun v _ hvK ↦ notMem_empty v hvK.1
  -- Distinct vertices are distinct lowest vertices, as `ℓ` is injective on the vertices.
  have hdisj : A.PairwiseDisjoint T := fun v hv w hw hvw ↦ Set.disjoint_left.2
    fun K hKv hKw ↦ hvw (hinj hv.1 hw.1 (le_antisymm (hKv.2 hKw.1) (hKw.2 hKv.1)))
  -- Steps 4 and 5: the faces with lowest vertex `v` contribute `-1` if `v` is the top vertex
  -- and `0` otherwise.
  have hS : ∀ v ∈ A, ∑ᶠ K ∈ T v, (-1 : ℤ) ^ K.rank =
      if ∀ w ∈ Set.extremePoints ℝ X, ℓ w ≤ ℓ v then -1 else 0 := by
    intro v hv
    obtain ⟨g, δ, hδ, hW⟩ := hX.exists_cutting_functional hv.1
    have hY := hX.polytopeSet_inter_hyperplane hv.1 hδ hW
    have hrk := Face.rank_inter_hyperplane_add_one hX hv.1 hδ hW ⟨X, IsFaceOf.self hX.convex⟩
      ⟨_, IsFaceOf.self hY.convex⟩ (extremePoints_subset hv.1) rfl
    rw [finsum_lowest_eq hX hinj hv.1 hδ hW, ih _ hY (by omega) ℓ (ℓ v),
      inter_hyperplane_inter_nonempty_iff hX hv.1 hδ hW]
    by_cases h : ∀ w ∈ Set.extremePoints ℝ X, ℓ w ≤ ℓ v
    · rw [ite_eq_right fun ⟨w, hw, hlt⟩ ↦ (h w hw).not_gt hlt, ite_eq_left h]
    · push Not at h
      rw [ite_eq_left h, ite_eq_right fun h' ↦ ?_, neg_zero]
      obtain ⟨w, hw, hlt⟩ := h
      exact (h' w hw).not_gt hlt
  -- The top vertex `v₀` lies in `A`, since `X` meets `{ℓ > c}`.
  obtain ⟨v₀, hv₀, hmax⟩ := hX.exists_mem_extremePoints_forall_le (hne.mono inter_subset_left) ℓ
  have hv₀A : v₀ ∈ A := by
    obtain ⟨x, hxX, hx⟩ := hne
    exact ⟨hv₀, hx.trans_le (hmax x hxX)⟩
  change ∑ᶠ K ∈ {K : Face X | (K : Set E) ⊆ {x | c < ℓ x}}, (-1 : ℤ) ^ K.rank = 0
  rw [hpart, finsum_mem_insert _ he (Set.toFinite _),
    finsum_mem_biUnion hdisj hAfin fun _ _ ↦ Set.toFinite _, finsum_mem_congr rfl hS,
    ← insert_eq_of_mem hv₀A, ← insert_sdiff_singleton, finsum_mem_insert _ (by simp) hAfin.sdiff,
    ite_eq_left fun w hw ↦ hmax w (extremePoints_subset hw), finsum_mem_eq_zero_of_forall_eq_zero,
    (Face.rank_eq_zero_iff e).2 rfl]
  · norm_num
  · intro v hv
    refine ite_eq_right fun h ↦ hv.2 ?_
    exact hinj hv.1.1 hv₀ (le_antisymm (hmax v (extremePoints_subset hv.1.1)) (h v₀ hv₀))

/-! ### The sweep lemma, Euler's relation, and Euler's relation on intervals -/

open Classical in
/-- For a polytope `X` (possibly empty) in a real vector space, a linear
functional `ℓ` and `c : ℝ`, the faces of `X` contained in the open halfspace `{ℓ > c}`, including
`∅`, satisfy `∑ (-1) ^ rk K = 0` if `X` meets `{ℓ > c}` and `= 1` otherwise. -/
theorem PolytopeSet.finsum_faces_subset_halfspace {X : Set E} (hX : PolytopeSet X)
    (ℓ : Module.Dual ℝ E) (c : ℝ) :
    (∑ᶠ (K : Face X) (_ : (K : Set E) ⊆ {x | c < ℓ x}), (-1 : ℤ) ^ K.rank) =
      if (X ∩ {x | c < ℓ x}).Nonempty then 0 else 1 := by
  -- Strong induction on `rk X`.
  suffices H : ∀ n : ℕ, ∀ (X : Set E) (hX : PolytopeSet X),
      (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = n → ∀ (ℓ : Module.Dual ℝ E) (c : ℝ),
        (∑ᶠ (K : Face X) (_ : (K : Set E) ⊆ {x | c < ℓ x}), (-1 : ℤ) ^ K.rank) =
          if (X ∩ {x | c < ℓ x}).Nonempty then 0 else 1 from H _ X hX rfl ℓ c
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX hn ℓ c
  by_cases hne : (X ∩ {x | c < ℓ x}).Nonempty
  · rw [ite_eq_left hne]
    -- Step 2: make `ℓ` injective on the vertices without changing the faces in the halfspace.
    obtain ⟨ℓ', c', hinj, hiff⟩ := exists_dual_injOn_lt_iff hX.extremePoints_finite ℓ c
    have hne' : (X ∩ {x | c' < ℓ' x}).Nonempty := by
      obtain ⟨v, hv, hcv⟩ := (hX.inter_halfspace_nonempty_iff ℓ c).1 hne
      exact (hX.inter_halfspace_nonempty_iff ℓ' c').2 ⟨v, hv, (hiff v hv).2 hcv⟩
    rw [← finsum_congr_halfspace hX hiff]
    exact sweep_step hX hinj hne' fun Y hY hlt ↦ ih _ (hn ▸ hlt) Y hY rfl
  · rw [ite_eq_right hne]
    exact finsum_faces_subset_eq_one hne

/-- Euler's relation: a nonempty polytope `X` in a real vector space satisfies
`∑ (-1) ^ rk K = 0` over all faces `K` of `X`, including `∅` and `X`. This is
the sweep lemma with `ℓ = 0` and `c = -1`. -/
theorem PolytopeSet.finsum_neg_one_pow_rank {X : Set E} (hX : PolytopeSet X) (hne : X.Nonempty) :
    ∑ᶠ K : Face X, (-1 : ℤ) ^ K.rank = 0 := by
  classical
  have h := hX.finsum_faces_subset_halfspace 0 (-1)
  have hU : {x : E | (-1 : ℝ) < (0 : Module.Dual ℝ E) x} = univ :=
    eq_univ_of_forall fun x ↦ by simp
  rw [hU, inter_univ, ite_eq_left hne] at h
  simpa using h

/-- Euler's relation on face intervals: for faces `F < G` of a polytope
`X`, `∑ (-1) ^ rk H = 0` over the faces `H` of `X` with `F ⊆ H ⊆ G`. The interval is the face
poset of a polytope `Y` with ranks shifted by `rk F`, and `Y` is nonempty
since `rk Y = rk G - rk F ≥ 1`. -/
theorem PolytopeSet.finsum_Icc_neg_one_pow_rank {X : Set E} (hX : PolytopeSet X) {F G : Face X}
    (hFG : F < G) : ∑ᶠ (H : Face X) (_ : H ∈ Set.Icc F G), (-1 : ℤ) ^ H.rank = 0 := by
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hFG.le
  have hYne : Y.Nonempty := by
    set G' : Set.Icc F G := ⟨G, hFG.le, le_rfl⟩
    have h1 : (Ψ G').rank + F.rank = G.rank := hΨ G'
    have h2 := Face.rank_strictMono hX hFG
    obtain ⟨y, hy⟩ : ((Ψ G' : Face Y) : Set E).Nonempty := by
      refine nonempty_iff_ne_empty.2 fun h0 ↦ ?_
      have := (Face.rank_eq_zero_iff _).2 h0
      omega
    exact ⟨y, (Ψ G').isFaceOf.isExtreme.subset hy⟩
  rw [← finsum_set_coe_eq_finsum_mem]
  calc ∑ᶠ H : Set.Icc F G, (-1 : ℤ) ^ (H : Face X).rank
      = ∑ᶠ H : Set.Icc F G, (-1 : ℤ) ^ F.rank * (-1 : ℤ) ^ (Ψ H).rank :=
        finsum_congr fun H ↦ by rw [← hΨ H, pow_add, mul_comm]
    _ = (-1 : ℤ) ^ F.rank * ∑ᶠ K : Face Y, (-1 : ℤ) ^ K.rank := by
        rw [mul_finsum]
        exact finsum_comp_equiv Ψ.toEquiv (f := fun K : Face Y ↦ (-1 : ℤ) ^ F.rank * (-1) ^ K.rank)
    _ = 0 := by rw [hY.finsum_neg_one_pow_rank hYne, mul_zero]

end KalaiD5
