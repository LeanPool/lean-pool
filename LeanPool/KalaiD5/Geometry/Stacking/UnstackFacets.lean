/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Stacking.Unstack

/-!
# Unstacking a simple vertex: the facets and the stacking

Steps (7)–(9) of the proof that cutting a polytope at a simple vertex `w` removes the simplex star
at `w`, adds the neighbour simplex as a facet and preserves all other facets, which is the inverse
of stacking (`Unstack.lean` has steps (1)–(6)).

Conventions of `Unstack.lean`: `X` is a polytope in a real vector space `E` (no topology, no finite
dimension), `d = dim X`, `w` a vertex of `X` lying in exactly `d` edges (`hsimple`) such that every
facet of `X` through `w` is a simplex (`hstar`), `N = {u | IsEdge X w u}`, `Y = conv (V(X) \ {w})`
and `G = conv N`; `hns` says that `X` does not have `d + 1` vertices.
* (7) `PolytopeSet.exists_facet_convexHull_insert_diff_of_simple`: for every `u ∈ N`,
  `K_u = conv ({w} ∪ N \ {u})` is a facet of `X`. A facet `K ∋ w` is a simplex, so its `d`
  vertices are `w` and `d - 1` neighbours, and it misses exactly one `u_K ∈ N`; `K ↦ u_K` is
  injective and `w` lies in at least `d = |N|` facets, so it is onto `N`.
* (8) `PolytopeSet.isFaceOf_of_facet_ne_of_simple`: a facet `H ≠ G` of `Y` is a face of `X` not
  containing `w`. The argument uses the edge coordinates `μ ≥ 0`, the neighbour functional `φ` and
  the cut `X ∩ {φ ≤ c} = Y` of `PolytopeSet.exists_unstack_coords`, and the facet `K_{u₀}` of (7)
  for a neighbour `u₀ ∉ H`.
* (9) and block A: `isStacking_of_simple_vertex`, `X` is obtained from `Y` by stacking `w` on `G`.
  The field `beneath` compares any functional exposing `H` in `Y` with a functional `ψ` exposing the
  face `H` of `X` (`IsFaceOf.exists_eq_argmax`, the form of the exposedness statement valid without
  topology), by the facet-functional lemma (`PolytopeSet.exists_pos_sub_eq_mul_sub_of_facet`).

Two simplifications in step (8): the point `p'` where the segment from `x₁` meets
the neighbour hyperplane is taken on `[p, x₁]`, and it lies in `H` because a functional `ψ` exposing
`H` in `Y` satisfies `ψ x₁ ≥ ψ p`; and only the coordinate `ℓ = μ_{u₀}` is used: it vanishes at
`p'`, hence at `p` and at `x₂`, which puts `x₂` in `aff K_{u₀}`.

The hypothesis `d ≥ 3` is not used by the proof, so it is dropped from
`isStacking_of_simple_vertex` (a stronger statement). Every other hypothesis is used.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {w : E}

namespace PolytopeSet

/-! ### Step (7): the facets through `w` -/

/-- The neighbours of `w` are finitely many. -/
private theorem setOf_isEdge_finite (hX : PolytopeSet X) : {u | IsEdge X w u}.Finite :=
  hX.extremePoints_finite.subset fun _ hu ↦ IsEdge.mem_extremePoints_right hu

/-- An affine simplex has `dim + 1` vertices: at most its `m + 1` points, and at least
`dim + 1 = m + 1` (`PolytopeSet.finrank_vectorSpan_add_one_le_ncard`). -/
private theorem ncard_extremePoints_closedInterior {m : ℕ} (s : Affine.Simplex ℝ E m) :
    (extremePoints ℝ s.closedInterior).ncard =
      finrank ℝ (vectorSpan ℝ s.closedInterior) + 1 := by
  have hfr : finrank ℝ (vectorSpan ℝ s.closedInterior) = m := by
    rw [← s.convexHull_eq_closedInterior, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan, s.independent.finrank_vectorSpan (Fintype.card_fin _)]
  refine le_antisymm ?_ ((polytopeSet_closedInterior s).finrank_vectorSpan_add_one_le_ncard
    ⟨s.points 0, s.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨0, rfl⟩⟩)
  calc (extremePoints ℝ s.closedInterior).ncard ≤ (range s.points).ncard :=
        ncard_le_ncard (s.convexHull_eq_closedInterior ▸ extremePoints_convexHull_subset)
          (finite_range _)
    _ = finrank ℝ (vectorSpan ℝ s.closedInterior) + 1 := by
        rw [hfr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective s.independent.injective,
          Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Step (7) for one facet: the vertices of a simplex facet `K ∋ w` are `w` and all neighbours of
`w` but one. Two vertices of `K` span an edge of `K` (`isEdge_of_ncard_extremePoints_eq`), hence
of `X`, so `V(K) \ {w} ⊆ N`; and `K` has `d` vertices while `N` has `d` elements. -/
private theorem exists_extremePoints_facet_eq (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X))
    (K : Face X) (hK : K.rank = finrank ℝ (vectorSpan ℝ X)) (hwK : w ∈ (K : Set E))
    {m : ℕ} (s : Affine.Simplex ℝ E m) (hs : (K : Set E) = s.closedInterior) :
    ∃ u, IsEdge X w u ∧ extremePoints ℝ (K : Set E) = insert w ({v | IsEdge X w v} \ {u}) := by
  have hKP : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  have hn : (extremePoints ℝ (K : Set E)).ncard = finrank ℝ (vectorSpan ℝ (K : Set E)) + 1 :=
    hs ▸ ncard_extremePoints_closedInterior s
  have hVK : (extremePoints ℝ (K : Set E)).ncard = finrank ℝ (vectorSpan ℝ X) := by
    rw [hn, ← Face.rank_eq_finrank_vectorSpan_add_one K ⟨w, hwK⟩, hK]
  have hwV : w ∈ extremePoints ℝ (K : Set E) := K.isFaceOf.extremePoints_eq.ge ⟨hwK, hw⟩
  have hsub : extremePoints ℝ (K : Set E) \ {w} ⊆ {v | IsEdge X w v} := by
    rintro v ⟨hv, hvw⟩
    obtain ⟨F, hF, hFs⟩ := hKP.isEdge_of_ncard_extremePoints_eq hn hwV hv (Ne.symm hvw)
    exact ⟨K.ofFace F, hF, hFs⟩
  have hNfin := setOf_isEdge_finite hX (w := w)
  have hN := ncard_setOf_isEdge_of_simple hX hw hsimple
  have hVfin := hKP.extremePoints_finite
  have hVw := ncard_sdiff_singleton_add_one hwV hVfin
  obtain ⟨u, huN, huV⟩ : ∃ u ∈ {v | IsEdge X w v}, u ∉ extremePoints ℝ (K : Set E) \ {w} := by
    by_contra! h
    have := ncard_le_ncard (fun u hu ↦ h u hu) hVfin.sdiff
    omega
  refine ⟨u, huN, ?_⟩
  have hNu := ncard_sdiff_singleton_add_one huN hNfin
  have heq : extremePoints ℝ (K : Set E) \ {w} = {v | IsEdge X w v} \ {u} :=
    eq_of_subset_of_ncard_le (subset_sdiff_singleton hsub huV) (by omega) hNfin.sdiff
  rw [← heq, insert_sdiff_singleton, insert_eq_of_mem hwV]

/-- Step (7): for every neighbour `u` of `w`,
`K_u = conv ({w} ∪ N \ {u})` is a facet of `X`. Every facet `K ∋ w` is a simplex whose vertices are
`w` and `N \ {u_K}` for some `u_K ∈ N`; `K ↦ u_K` is injective, since a polytope is the convex hull
of its vertices (`PolytopeSet.eq_of_extremePoints_eq`), and `w` lies in at least `d = |N|` facets
(`PolytopeSet.finrank_le_natCard_facets_mem`), so `K ↦ u_K` is onto `N`. -/
theorem exists_facet_convexHull_insert_diff_of_simple (hX : PolytopeSet X)
    (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X))
    (hstar : ∀ G : Face X, G.rank = finrank ℝ (vectorSpan ℝ X) → w ∈ (G : Set E) →
      ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (G : Set E) = s.closedInterior)
    {u : E} (hu : IsEdge X w u) :
    ∃ K : Face X, (K : Set E) = convexHull ℝ (insert w ({v | IsEdge X w v} \ {u})) ∧
      K.rank = finrank ℝ (vectorSpan ℝ X) := by
  have hex : ∀ K : {K : Face X // K.rank = finrank ℝ (vectorSpan ℝ X) ∧ w ∈ (K : Set E)},
      ∃ u : {u // IsEdge X w u},
        extremePoints ℝ ((K : Face X) : Set E) = insert w ({v | IsEdge X w v} \ {(u : E)}) :=
    fun K ↦ by
      obtain ⟨m, s, hs⟩ := hstar K.val K.property.1 K.property.2
      obtain ⟨u, hu, h⟩ := exists_extremePoints_facet_eq hX hw hsimple K.val K.property.1
          K.property.2 s hs
      exact ⟨⟨u, hu⟩, h⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun K K' h ↦ Subtype.ext <| SetLike.coe_injective <|
    (K.val.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq (K'.val.isFaceOf.polytopeSet hX)
      ((hf K).trans (by rw [h, hf K']))
  have : Finite {u // IsEdge X w u} := (setOf_isEdge_finite hX).to_subtype
  have hcard : Nat.card {u // IsEdge X w u} ≤
      Nat.card {K : Face X // K.rank = finrank ℝ (vectorSpan ℝ X) ∧ w ∈ (K : Set E)} := by
    rw [show Nat.card {u // IsEdge X w u} = _ from Nat.card_coe_set_eq {u | IsEdge X w u},
      ncard_setOf_isEdge_of_simple hX hw hsimple]
    exact hX.finrank_le_natCard_facets_mem hw
  obtain ⟨K, hK⟩ := (hinj.bijective_of_nat_card_le hcard).2 ⟨u, hu⟩
  have hKc : convexHull ℝ (extremePoints ℝ ((K.val : Face X) : Set E)) =
      ((K.val : Face X) : Set E) :=
    (K.val.isFaceOf.polytopeSet hX).convexHull_extremePoints
  refine ⟨K.val, ?_, K.property.1⟩
  rw [← hKc, hf K, hK]

/-! ### Step (8): the other facets of `Y` are faces of `X` -/

/-- Step (8), the extremality argument. Let `Y = X ∩ {φ ≤ c}` be a polytope, `H` a face of `Y`, and
`ℓ` an affine function, `ℓ ≥ 0` on `X`, vanishing at the points of `H` on `{φ = c}`, such that
`φ ≥ c` wherever `ℓ = 0` on `X`. Then `H` is extreme in `X`. Let `p ∈ H` lie in the open segment
`(x₁, x₂)` of `X`. If `φ x₁ > c`, then `φ x₂ < c`; the point `p'` of `[p, x₁]` with `φ p' = c` lies
in `Y`, and in `H` (a functional `ψ` exposing `H` in `Y` has `ψ x₁ ≥ ψ p`), so `ℓ p' = 0`, hence
`ℓ p = 0` and `ℓ x₂ = 0`, and `φ x₂ ≥ c`, a contradiction. So `φ ≤ c` at `x₁` and `x₂`, which lie
in `Y`, and `x₁ ∈ H`. -/
private theorem isExtreme_of_inter_le {Y H : Set E} {φ : Module.Dual ℝ E} {c : ℝ}
    {ℓ : E →ᵃ[ℝ] ℝ} (hX : Convex ℝ X) (hY : PolytopeSet Y) (hH : IsFaceOf H Y)
    (hcut : X ∩ {x | φ x ≤ c} = Y) (hℓ : ∀ x ∈ X, 0 ≤ ℓ x)
    (hHℓ : ∀ y ∈ H, φ y = c → ℓ y = 0) (hℓφ : ∀ x ∈ X, ℓ x = 0 → c ≤ φ x) :
    IsExtreme ℝ X H := by
  have hYX : Y ⊆ X := fun y hy ↦ (hcut.ge hy).1
  have hYc : ∀ y ∈ Y, φ y ≤ c := fun y hy ↦ (hcut.ge hy).2
  refine ⟨hH.isExtreme.subset.trans hYX, fun x₁ hx₁ x₂ hx₂ p hp hpx ↦ ?_⟩
  have hpY := hH.isExtreme.subset hp
  obtain ⟨ψ, hψ⟩ := hH.exists_eq_argmax hY ⟨p, hp⟩
  have hpψ : ∀ y ∈ Y, ψ y ≤ ψ p := (hψ ▸ hp : p ∈ {x ∈ Y | ∀ y ∈ Y, ψ y ≤ ψ x}).2
  have key : ∀ x₁ ∈ X, ∀ x₂ ∈ X, p ∈ openSegment ℝ x₁ x₂ → φ x₁ ≤ c := by
    intro x₁ hx₁ x₂ hx₂ hpx
    by_contra! h₁
    obtain ⟨a, b, ha, hb, hab, hpab⟩ := hpx
    have hφp : φ p = a * φ x₁ + b * φ x₂ := by
      rw [← hpab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hψp : ψ p = a * ψ x₁ + b * ψ x₂ := by
      rw [← hpab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hpc := hYc p hpY
    have h₂ : φ x₂ < c := by
      by_contra! h
      have := mul_pos ha (sub_pos.2 h₁)
      have := mul_nonneg hb.le (sub_nonneg.2 h)
      have : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      nlinarith
    have hψ₁ : ψ p ≤ ψ x₁ := by
      by_contra! h
      have := mul_pos ha (sub_pos.2 h)
      have := mul_nonneg hb.le (sub_nonneg.2 (hpψ x₂ (hcut.le ⟨hx₂, h₂.le⟩)))
      have : a * ψ p + b * ψ p = ψ p := by rw [← add_mul, hab, one_mul]
      nlinarith
    -- the point `p'` of `[p, x₁]` on the neighbour hyperplane
    set r := (c - φ p) / (φ x₁ - φ p) with hr_def
    have hr : r * (φ x₁ - φ p) = c - φ p := div_mul_cancel₀ _ (by linarith)
    have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have hr1 : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hp'X : (1 - r) • p + r • x₁ ∈ X := hX (hYX hpY) hx₁ (by linarith) hr0 (by ring)
    have hφp' : φ ((1 - r) • p + r • x₁) = c := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination hr
    have hp'H : (1 - r) • p + r • x₁ ∈ H := by
      rw [hψ]
      refine ⟨hcut.le ⟨hp'X, hφp'.le⟩, fun y hy ↦ ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [hpψ y hy, mul_nonneg hr0 (sub_nonneg.2 hψ₁)]
    have h1 : ℓ ((1 - r) • p + r • x₁) = (1 - r) * ℓ p + r * ℓ x₁ :=
      Convex.combo_affine_apply (by ring)
    have h2 : ℓ p = a * ℓ x₁ + b * ℓ x₂ := by
      rw [← hpab]
      exact Convex.combo_affine_apply hab
    have hℓp' := hHℓ _ hp'H hφp'
    have hℓp := hℓ p (hYX hpY)
    have hℓ₁ := hℓ x₁ hx₁
    have hℓ₂ := hℓ x₂ hx₂
    have hℓp0 : ℓ p = 0 := le_antisymm (by nlinarith) hℓp
    have hℓ₂0 : ℓ x₂ = 0 := le_antisymm (by nlinarith) hℓ₂
    linarith [hℓφ x₂ hx₂ hℓ₂0]
  have h₁ := key x₁ hx₁ x₂ hx₂ hpx
  have h₂ := key x₂ hx₂ x₁ hx₁ (openSegment_symm ℝ x₁ x₂ ▸ hpx)
  exact hH.isExtreme.left_mem_of_mem_openSegment (hcut.le ⟨hx₁, h₁⟩) (hcut.le ⟨hx₂, h₂⟩) hp hpx

open scoped Classical in
/-- Step (8): a facet `H ≠ G = conv N` of `Y = conv (V(X) \ {w})` is a face
of `X`, and `w ∉ H`. Some neighbour `u₀` is not in `H` (otherwise `G ⊆ H`, and `G = H` as both are
facets of `Y`). With the edge coordinates `μ`, the neighbour functional `φ` and the cut
`X ∩ {φ ≤ c} = Y` of `PolytopeSet.exists_unstack_coords`, the coordinate `ℓ = μ_{u₀}` is `≥ 0` on
`X`; it vanishes on `H ∩ {φ = c} ⊆ H ∩ G = conv (H ∩ V(G))`, as `u₀ ∉ H`; and a point of `X` with
`ℓ = 0` lies in `X ∩ aff K_{u₀} = K_{u₀}` (step (7), `IsFaceOf.eq_inter_affineSpan`), where
`φ ≥ c`. So `H` is extreme in `X` by the cut argument. -/
theorem isFaceOf_of_facet_ne_of_simple (hX : PolytopeSet X)
    (hns : (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1)
    (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X))
    (hstar : ∀ G : Face X, G.rank = finrank ℝ (vectorSpan ℝ X) → w ∈ (G : Set E) →
      ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (G : Set E) = s.closedInterior)
    (H : Face (convexHull ℝ (extremePoints ℝ X \ {w})))
    (hH : H.rank = finrank ℝ (vectorSpan ℝ (convexHull ℝ (extremePoints ℝ X \ {w}))))
    (hHG : (H : Set E) ≠ convexHull ℝ {u | IsEdge X w u}) :
    IsFaceOf (H : Set E) X ∧ w ∉ (H : Set E) := by
  revert H
  set Y := convexHull ℝ (extremePoints ℝ X \ {w}) with hY_def
  set N := {u | IsEdge X w u} with hN_def
  intro H hH hHG
  have hY : PolytopeSet Y := hX.polytopeSet_convexHull_diff_singleton w
  obtain ⟨μ, φ, c, -, hμN, hμnn, hrepr, hφ, hφw, hφlt, hcut⟩ :=
    hX.exists_unstack_coords hw hsimple
  have : Finite {u // IsEdge X w u} := (setOf_isEdge_finite hX).to_subtype
  have := Fintype.ofFinite {u // IsEdge X w u}
  have hφN : ∀ u ∈ N, φ u = c := fun u hu ↦ by
    have h := hφ u (subset_affineSpan ℝ X (extremePoints_subset hu.mem_extremePoints_right))
    have hu' := hμN ⟨u, hu⟩
    simp only at hu'
    simp only [finsum_eq_sum_of_fintype, hu', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    linarith
  have hYc : ∀ y ∈ Y, φ y ≤ c := fun y hy ↦ (hcut.ge hy).2
  have hwH : w ∉ (H : Set E) := fun h ↦ by
    linarith [hYc w (H.isFaceOf.isExtreme.subset h)]
  -- a neighbour `u₀ ∉ H`
  obtain ⟨KG, hKG, hKGr⟩ := hX.exists_facet_convexHull_setOf_isEdge hns hw hsimple
  obtain ⟨u₀, hu₀N, hu₀H⟩ : ∃ u₀ ∈ N, u₀ ∉ (H : Set E) := by
    by_contra! h
    have hle : KG ≤ H := SetLike.coe_subset_coe.1 (hKG ▸ convexHull_min h H.isFaceOf.convex)
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_irrefl _ ((Face.rank_strictMono hY hlt).trans_eq (hH.trans hKGr.symm))
    · exact hHG (by rw [← heq, hKG])
  obtain ⟨K₀, hK₀, -⟩ := hX.exists_facet_convexHull_insert_diff_of_simple hw hsimple hstar hu₀N
  let i₀ : {u // IsEdge X w u} := ⟨u₀, hu₀N⟩
  let ℓ : E →ᵃ[ℝ] ℝ := (LinearMap.proj i₀ : ({u // IsEdge X w u} → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp μ
  have hℓ : ∀ x, ℓ x = μ x i₀ := fun x ↦ rfl
  refine ⟨⟨H.isFaceOf.convex, isExtreme_of_inter_le hX.convex hY H.isFaceOf hcut
    (fun x hx ↦ (hℓ x).symm ▸ hμnn x hx i₀) (fun y hyH hyc ↦ ?_) (fun x hx hℓx ↦ ?_)⟩, hwH⟩
  · -- `ℓ = 0` on `H ∩ {φ = c}`
    have hyY : y ∈ Y := H.isFaceOf.isExtreme.subset hyH
    have hyG : y ∈ convexHull ℝ N := by
      have hmax : y ∈ {x ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ x} := by
        refine ⟨hyY, fun y' hy' ↦ ?_⟩
        rw [hyc]
        exact hYc y' hy'
      rw [hY.argmax_eq_convexHull] at hmax
      refine (convexHull_mono ?_ : _ ⊆ convexHull ℝ N) hmax
      rintro v ⟨hv, hvmax⟩
      rw [hX.extremePoints_convexHull_diff_singleton hw] at hv
      by_contra hvN
      linarith [hφlt v hv.1 hv.2 hvN, hvmax y hyY]
    have hG : PolytopeSet (convexHull ℝ N) :=
      polytopeSet_convexHull_of_finite (setOf_isEdge_finite hX)
    have hGY : IsFaceOf (convexHull ℝ N) Y := hKG ▸ KG.isFaceOf
    have hHG' : IsFaceOf ((H : Set E) ∩ convexHull ℝ N) (convexHull ℝ N) :=
      (H.isFaceOf.inter hGY).of_subset hGY inter_subset_right
    have hy : y ∈ convexHull ℝ (((H : Set E) ∩ convexHull ℝ N) ∩
        extremePoints ℝ (convexHull ℝ N)) := by
      rw [hHG'.convexHull_inter_extremePoints hG]
      exact ⟨hyH, hyG⟩
    refine convexHull_min (fun v hv ↦ ?_) ((convex_singleton (0 : ℝ)).affine_preimage ℓ) hy
    have hvN : v ∈ N := extremePoints_convexHull_subset hv.2
    have hvu : (⟨v, hvN⟩ : {u // IsEdge X w u}) ≠ i₀ := fun h ↦ by
      have hv₀ : v = u₀ := congrArg Subtype.val h
      exact hu₀H (hv₀ ▸ hv.1.1)
    rw [mem_preimage, hℓ, mem_singleton_iff,
      show v = ((⟨v, hvN⟩ : {u // IsEdge X w u}) : E) from rfl, hμN]
    simp [hvu]
  · -- `φ ≥ c` where `ℓ = 0`
    have hxA : x ∈ affineSpan ℝ (insert w (N \ {u₀})) := by
      rw [hrepr x (subset_affineSpan ℝ X hx), finsum_eq_sum_of_fintype, add_comm, ← vadd_eq_add]
      refine AffineSubspace.vadd_mem_of_mem_direction (Submodule.sum_mem _ fun u _ ↦ ?_)
        (subset_affineSpan ℝ _ (mem_insert w _))
      by_cases hu : u = i₀
      · rw [hu, ← hℓ, hℓx, zero_smul]
        exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ _ (mem_insert_of_mem w ⟨u.property, fun h ↦ hu (Subtype.ext h)⟩))
          (subset_affineSpan ℝ _ (mem_insert w _)))
    have hxK : x ∈ (K₀ : Set E) := by
      rw [show (K₀ : Set E) = X ∩ affineSpan ℝ (K₀ : Set E) from
        K₀.isFaceOf.eq_inter_affineSpan hX]
      refine ⟨hx, ?_⟩
      rw [hK₀, affineSpan_convexHull]
      exact hxA
    rw [hK₀] at hxK
    have hsub : N \ {u₀} ⊆ {v | c ≤ φ v} := fun u hu ↦ (hφN u hu.1).ge
    refine convexHull_min (insert_subset ?_ hsub) (convex_halfSpace_ge φ.isLinear c) hxK
    change c ≤ φ w
    linarith

/-! ### Step (9): the beneath condition -/

/-- Step (9): `w` is beneath every facet `H ≠ G` of `Y`, for every
functional `φ_H` exposing `H` in `Y`. By step (8), `H` is a face of `X` not containing `w`, so
`H = X^ψ` for some `ψ` (`IsFaceOf.exists_eq_argmax`) with `ψ w < max_X ψ`; `ψ` also exposes `H` in
`Y ⊆ X`, and the facet-functional lemma at `w ∈ aff Y` transfers the inequality to `φ_H`. -/
private theorem exists_lt_of_facet_ne_of_simple (hX : PolytopeSet X)
    (hns : (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1)
    (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X))
    (hstar : ∀ G : Face X, G.rank = finrank ℝ (vectorSpan ℝ X) → w ∈ (G : Set E) →
      ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (G : Set E) = s.closedInterior)
    (H : Face (convexHull ℝ (extremePoints ℝ X \ {w})))
    (hH : H.rank = finrank ℝ (vectorSpan ℝ (convexHull ℝ (extremePoints ℝ X \ {w}))))
    (hHG : (H : Set E) ≠ convexHull ℝ {u | IsEdge X w u}) (φ : Module.Dual ℝ E)
    (hφ : (H : Set E) = {y ∈ convexHull ℝ (extremePoints ℝ X \ {w}) |
      ∀ y' ∈ convexHull ℝ (extremePoints ℝ X \ {w}), φ y' ≤ φ y}) :
    ∃ y ∈ convexHull ℝ (extremePoints ℝ X \ {w}), φ w < φ y := by
  revert H
  set Y := convexHull ℝ (extremePoints ℝ X \ {w}) with hY_def
  intro H hH hHG hφ
  have hY : PolytopeSet Y := hX.polytopeSet_convexHull_diff_singleton w
  have hYX : Y ⊆ X := hX.convexHull_diff_singleton_subset w
  obtain ⟨hHX, hwH⟩ := hX.isFaceOf_of_facet_ne_of_simple hns hw hsimple hstar H hH hHG
  have hwY : w ∈ affineSpan ℝ Y := by
    rw [hX.affineSpan_convexHull_diff_singleton_of_simple hns hw hsimple]
    exact subset_affineSpan ℝ X (extremePoints_subset hw)
  obtain ⟨h₀, hh₀⟩ : (H : Set E).Nonempty := by
    rw [hφ]
    exact hY.argmax_nonempty ((affineSpan_nonempty ℝ).1 ⟨w, hwY⟩) φ
  have hh₀Y : h₀ ∈ Y := H.isFaceOf.isExtreme.subset hh₀
  obtain ⟨ψ, hψ⟩ := hHX.exists_eq_argmax hX ⟨h₀, hh₀⟩
  have hh₀X : ∀ x ∈ X, ψ x ≤ ψ h₀ := (hψ ▸ hh₀ : h₀ ∈ {x ∈ X | ∀ y ∈ X, ψ y ≤ ψ x}).2
  have hψY : (H : Set E) = {y ∈ Y | ∀ y' ∈ Y, ψ y' ≤ ψ y} := by
    ext y
    refine ⟨fun hy ↦ ⟨H.isFaceOf.isExtreme.subset hy, fun y' hy' ↦ ?_⟩, fun ⟨hyY, hymax⟩ ↦ ?_⟩
    · exact (hψ ▸ hy : y ∈ {x ∈ X | ∀ y ∈ X, ψ y ≤ ψ x}).2 y' (hYX hy')
    · rw [hψ]
      exact ⟨hYX hyY, fun x hx ↦ (hh₀X x hx).trans (hymax h₀ hh₀Y)⟩
  have hψw : ψ w < ψ h₀ := by
    refine lt_of_le_of_ne (hh₀X w (extremePoints_subset hw)) fun heq ↦ hwH ?_
    rw [hψ]
    exact ⟨extremePoints_subset hw, fun x hx ↦ heq ▸ hh₀X x hx⟩
  obtain ⟨t, ht, hrel⟩ := hY.exists_pos_sub_eq_mul_sub_of_facet H hH hψY hφ
  have h := hrel h₀ hh₀ w hwY
  exact ⟨h₀, hh₀Y, by nlinarith [mul_neg_of_pos_of_neg ht (sub_neg.2 hψw)]⟩

end PolytopeSet

/-- **Removing a simple simplex star**: let `X` be a polytope of dimension `d` that does not have `d
+ 1` vertices, and
`w` a vertex of `X` lying in exactly `d` edges such that every facet of `X` through `w` is a
simplex. Then `X` is obtained from `Y = conv (V(X) \ {w})` by stacking `w` on `G = conv N(w)`. The
fields come from `Unstack.lean` (step (5)), except `beneath`, which is step (9). The hypothesis
`d ≥ 3` is not used and is dropped (a stronger statement). -/
theorem isStacking_of_simple_vertex {X : Set E} (hX : PolytopeSet X)
    (hns : (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1) {w : E}
    (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X))
    (hstar : ∀ G : Face X, G.rank = finrank ℝ (vectorSpan ℝ X) → w ∈ (G : Set E) →
      ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (G : Set E) = s.closedInterior) :
    IsStacking X (convexHull ℝ (extremePoints ℝ X \ {w})) (convexHull ℝ {u | IsEdge X w u}) w where
  polytopeSet := hX.polytopeSet_convexHull_diff_singleton w
  isFacet := hX.exists_facet_convexHull_setOf_isEdge hns hw hsimple
  isSimplex := hX.exists_simplex_convexHull_setOf_isEdge hns hw hsimple
  mem_affineSpan := by
    rw [hX.affineSpan_convexHull_diff_singleton_of_simple hns hw hsimple]
    exact subset_affineSpan ℝ X (extremePoints_subset hw)
  eq_convexHull := by
    refine Subset.antisymm ?_ (convexHull_min (insert_subset (extremePoints_subset hw)
      (hX.convexHull_diff_singleton_subset w)) hX.convex)
    refine hX.convexHull_extremePoints.symm.subset.trans (convexHull_mono fun v hv ↦ ?_)
    by_cases hvw : v = w
    · exact hvw ▸ mem_insert v _
    · exact mem_insert_of_mem w (subset_convexHull ℝ _ ⟨hv, hvw⟩)
  beyond := hX.exists_beyond_convexHull_setOf_isEdge hw hsimple
  beneath H hH hHG φ hφ :=
    hX.exists_lt_of_facet_ne_of_simple hns hw hsimple hstar H hH hHG φ hφ

end KalaiD5
