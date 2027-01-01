/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Strictly antipodal pairs of a full facet are edges

`Q` is a polytope centred at `0`, and `F` a full facet: a face of rank `finrank E` with
`V(Q) ⊆ F ∪ -F` (`IsFullFacet`).

* `CentralAt.extremePoints_eq_union_of_isFullFacet`: for a face `F`
  and a full facet `G`, `V(F) = V(F ∩ G) ∪ V(F ∩ -G)`. The union is disjoint by
  `CentralAt.disjoint_inter_inter_neg`.
* `CentralAt.isStrictlyAntipodal_iff_isEdge_neg_of_isFullFacet`: for
  `x, y ∈ F`, `(x, y)` is an ordered strictly antipodal pair of `F` iff `[x, -y]` is an edge of `Q`.
  Forward, `ψ = ℓ + τ φ` with `τ = -(ℓ x + ℓ y) / 2` is at most `M = (ℓ x - ℓ y) / 2` on `F ∪ -F`,
  with equality only at `x` and `-y`; the level-set argument (`mem_convexHull_level`) makes
  `[x, -y]` the support face of `Q = conv (F ∪ -F)` for `ψ`. Backward, the functional exposing the
  edge exposes `{x}` and, negated, `{y}` in `F`, since the facet functional `φ` is `1` on `[x, -y]`
  only at `x` and `-1` only at `-y`.
* `CentralAt.natCard_edges_eq_add_mixed_of_isFullFacet`: for every
  face `G`, `f_1(G) = f_1(F ∩ G) + f_1(F ∩ -G) + m(G)`, where `m(G)` counts the ordered strictly
  antipodal pairs `(x, y)` of `F` with `x ∈ F ∩ G` and `y ∈ F ∩ -G`. The edges of `G`, counted
  among the faces of `Q` (`Face.natCard_rank_eq`), fall into those inside `F`, those inside `-F`
  (counted by `natCard_rank_neg`), and the mixed edges `[x, -y]`.

The rank convention is `rk = dim + 1`, so edges are the faces of rank `2`. Everything holds in an
arbitrary real vector space with `finrank E ≥ 2`; nothing refers to dimension five.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

local notation "f[" X ", " k "]" => Nat.card {K : Face X // Face.rank K = k}

/-! ### Part (a) -/

/-- **Vertices of a face across a full facet**: for a face
`F` of `Q` and a full facet `G`, every vertex of `F` is a vertex of `F ∩ G` or of `F ∩ -G`, and
conversely. The two parts are disjoint (`CentralAt.disjoint_inter_inter_neg`). -/
theorem CentralAt.extremePoints_eq_union_of_isFullFacet {Q : Set E} (hc : CentralAt 0 Q)
    (F : Face Q) {G : Face Q} (hG : IsFullFacet G) :
    extremePoints ℝ (F : Set E) = extremePoints ℝ ((F : Set E) ∩ G) ∪
      extremePoints ℝ ((F : Set E) ∩ -(G : Set E)) := by
  have hF : IsFaceOf (F : Set E) Q := F.isFaceOf
  have hG' : IsFaceOf (G : Set E) Q := G.isFaceOf
  rw [hF.extremePoints_eq, (hF.inter hG').extremePoints_eq,
    (hc.isFaceOf_inter_neg F G).extremePoints_eq]
  ext x
  constructor
  · rintro ⟨hxF, hxV⟩
    rcases hG.2 hxV with hxG | hxG
    · exact Or.inl ⟨⟨hxF, hxG⟩, hxV⟩
    · exact Or.inr ⟨⟨hxF, hxG⟩, hxV⟩
  · rintro (⟨⟨hxF, -⟩, hxV⟩ | ⟨⟨hxF, -⟩, hxV⟩) <;> exact ⟨hxF, hxV⟩

/-! ### Helpers -/

/-- The facet functional of a full facet `F` of a full-dimensional polytope `Q` centred at `0`:
`φ ≤ 1` on `Q` and `F = {φ = 1} ∩ Q`. -/
private theorem CentralAt.exists_dual_of_isFullFacet {Q : Set E} (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) :
    ∃ φ : Module.Dual ℝ E, (∀ x ∈ Q, φ x ≤ 1) ∧ (F : Set E) = {x ∈ Q | φ x = 1} := by
  have hne : (F : Set E).Nonempty := by
    obtain ⟨x, hx⟩ := hQ.extremePoints_nonempty hfull.nonempty
    rcases hF.2 hx with hx | hx
    · exact ⟨x, hx⟩
    · exact ⟨-x, hx⟩
  have hFQ : (F : Set E) ≠ Q := by
    intro h
    have := hF.1
    rw [Face.rank_eq_finrank_vectorSpan_add_one F hne, h, ← direction_affineSpan, hfull,
      AffineSubspace.direction_top, finrank_top] at this
    omega
  exact hQ.exists_dual_eq_level (hc.core_zero hQ hfull) F.isFaceOf hne hFQ

omit [AddCommGroup E] [Module ℝ E] in
/-- A unique maximizer, unfolded: `F^g = {x}` iff `x ∈ F`, `g ≤ g x` on `F`, and `x` is the only
point of `F` where `g ≥ g x`. -/
private theorem argmax_eq_singleton_iff {F : Set E} {g : E → ℝ} {x : E} :
    {z ∈ F | ∀ w ∈ F, g w ≤ g z} = {x} ↔
      x ∈ F ∧ (∀ w ∈ F, g w ≤ g x) ∧ ∀ z ∈ F, g x ≤ g z → z = x := by
  constructor
  · intro h
    have hx : x ∈ {z ∈ F | ∀ w ∈ F, g w ≤ g z} := h ▸ rfl
    refine ⟨hx.1, hx.2, fun z hz hxz ↦ ?_⟩
    have : z ∈ {z ∈ F | ∀ w ∈ F, g w ≤ g z} := ⟨hz, fun w hw ↦ (hx.2 w hw).trans hxz⟩
    rwa [h] at this
  · rintro ⟨hx, hmax, huniq⟩
    ext z
    exact ⟨fun hz ↦ huniq z hz.1 (hz.2 x hx), fun hz ↦ (mem_singleton_iff.1 hz) ▸ ⟨hx, hmax⟩⟩

/-- On the segment `[x, -y]` with `φ x = φ y = 1`, the level `φ = 1` is attained only at `x` and the
level `φ = -1` only at `-y`. -/
private theorem eq_of_mem_segment_neg {φ : Module.Dual ℝ E} {x y w : E} (hx : φ x = 1)
    (hy : φ y = 1) (hw : w ∈ segment ℝ x (-y)) :
    (φ w = 1 → w = x) ∧ (φ w = -1 → w = -y) := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hw
  simp only [map_add, map_smul, map_neg, smul_eq_mul, hx, hy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : b = 0 := by linarith
    obtain rfl : a = 1 := by linarith
    simp
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 1 := by linarith
    simp

/-- The level-set argument: if
`ψ ≤ M` on `S`, with equality at `a, b ∈ S` and nowhere else on `S`, the support face of `conv S`
for `ψ` is the segment `[a, b]`. -/
private theorem argmax_convexHull_eq_segment {S : Set E} {ψ : Module.Dual ℝ E} {M : ℝ} {a b : E}
    (hS : ∀ s ∈ S, ψ s ≤ M) (ha : a ∈ S) (hb : b ∈ S) (haM : ψ a = M) (hbM : ψ b = M)
    (hab : ∀ s ∈ S, ψ s = M → s = a ∨ s = b) :
    {x ∈ convexHull ℝ S | ∀ y ∈ convexHull ℝ S, ψ y ≤ ψ x} = segment ℝ a b := by
  have hle : ∀ y ∈ convexHull ℝ S, ψ y ≤ M :=
    fun y hy ↦ convexHull_min (show S ⊆ {z | ψ z ≤ M} from hS)
      (convex_halfSpace_le ψ.isLinear M) hy
  ext w
  constructor
  · rintro ⟨hw, hmax⟩
    have hwM : ψ w = M := le_antisymm (hle w hw) (haM ▸ hmax a (subset_convexHull ℝ S ha))
    rw [← convexHull_pair]
    refine convexHull_mono (fun s hs ↦ ?_) (mem_convexHull_level hS hw hwM)
    rcases hab s hs.1 hs.2 with rfl | rfl
    · exact mem_insert s _
    · exact mem_insert_of_mem _ (mem_singleton s)
  · intro hw
    have hwM : ψ w = M := (convex_hyperplane ψ.isLinear M).segment_subset haM hbM hw
    exact ⟨(convex_convexHull ℝ S).segment_subset (subset_convexHull ℝ S ha)
      (subset_convexHull ℝ S hb) hw, fun y hy ↦ hwM ▸ hle y hy⟩

/-! ### Part (a) -/

/-- **Strictly antipodal pairs of a full facet are edges**:
for a full facet `F` of a full-dimensional polytope `Q` centred at `0`, with `finrank E ≥ 2`, and
`x, y ∈ F`, the ordered pair `(x, y)` is strictly antipodal in `F` iff `[x, -y]` is an edge of
`Q`. -/
theorem CentralAt.isStrictlyAntipodal_iff_isEdge_neg_of_isFullFacet {Q : Set E}
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q}
    (hF : IsFullFacet F) (h2 : 2 ≤ finrank ℝ E) {x y : E} (hx : x ∈ (F : Set E))
    (hy : y ∈ (F : Set E)) :
    IsStrictlyAntipodal (F : Set E) x y ↔ IsEdge Q x (-y) := by
  obtain ⟨φ, -, hFφ⟩ := hc.exists_dual_of_isFullFacet hQ hfull hF
  have hFQ : (F : Set E) ⊆ Q := F.isFaceOf.isExtreme.subset
  have hF1 : ∀ z ∈ (F : Set E), φ z = 1 := fun z hz ↦ by rw [hFφ] at hz; exact hz.2
  have hφx := hF1 x hx
  have hφy := hF1 y hy
  constructor
  · rintro ⟨-, ℓ, hℓx, hℓy⟩
    obtain ⟨-, hxmax, hxuniq⟩ := argmax_eq_singleton_iff.1 hℓx
    obtain ⟨-, hymin, hyuniq⟩ := (argmax_eq_singleton_iff (g := fun z ↦ -ℓ z)).1
      (by simpa only [neg_le_neg_iff] using hℓy)
    simp only [neg_le_neg_iff] at hymin hyuniq
    set τ : ℝ := -(ℓ x + ℓ y) / 2 with hτ
    set M : ℝ := (ℓ x - ℓ y) / 2 with hM
    set ψ : Module.Dual ℝ E := ℓ + τ • φ
    have hψ : ∀ z, ψ z = ℓ z + τ * φ z := fun z ↦ rfl
    have hS : ∀ s ∈ (F : Set E) ∪ -(F : Set E), ψ s ≤ M := by
      rintro s (hs | hs)
      · rw [hψ, hF1 s hs]
        linarith [hxmax s hs]
      · have h1 := hF1 (-s) hs
        have h3 := hymin (-s) hs
        rw [map_neg] at h1 h3
        rw [hψ, show φ s = -1 by linarith]
        linarith
    have hT : ∀ s ∈ (F : Set E) ∪ -(F : Set E), ψ s = M → s = x ∨ s = -y := by
      rintro s (hs | hs) hsM
      · rw [hψ, hF1 s hs] at hsM
        exact Or.inl (hxuniq s hs (by linarith))
      · have h1 := hF1 (-s) hs
        rw [map_neg] at h1
        rw [hψ, show φ s = -1 by linarith] at hsM
        have h3 := hyuniq (-s) hs (by rw [map_neg]; linarith)
        exact Or.inr (by rw [← h3, neg_neg])
    have hxS : x ∈ (F : Set E) ∪ -(F : Set E) := Or.inl hx
    have hyS : -y ∈ (F : Set E) ∪ -(F : Set E) := Or.inr (by rwa [mem_neg, neg_neg])
    have hxM : ψ x = M := by rw [hψ, hφx]; ring
    have hyM : ψ (-y) = M := by rw [hψ, map_neg, map_neg, hφy]; ring
    have hseg := argmax_convexHull_eq_segment hS hxS hyS hxM hyM hT
    rw [← hc.eq_convexHull_union_neg_of_extremePoints_subset hQ hFQ hF.2] at hseg
    refine isEdge_iff_isFaceOf_segment.2 ⟨fun h ↦ ?_, hseg ▸ isFaceOf_argmax hQ.convex ψ⟩
    have := hφx
    rw [h, map_neg, hφy] at this
    norm_num at this
  · intro hedge
    obtain ⟨-, hface⟩ := isEdge_iff_isFaceOf_segment.1 hedge
    obtain ⟨ψ, hψ⟩ := hface.exists_eq_argmax hQ ⟨x, left_mem_segment ℝ x (-y)⟩
    have hxmax : ∀ v ∈ Q, ψ v ≤ ψ x := (hψ ▸ left_mem_segment ℝ x (-y) :
      x ∈ {w ∈ Q | ∀ v ∈ Q, ψ v ≤ ψ w}).2
    have hymax : ∀ v ∈ Q, ψ v ≤ ψ (-y) := (hψ ▸ right_mem_segment ℝ x (-y) :
      -y ∈ {w ∈ Q | ∀ v ∈ Q, ψ v ≤ ψ w}).2
    have hmem : ∀ w ∈ Q, (∀ v ∈ Q, ψ v ≤ ψ w) → w ∈ segment ℝ x (-y) :=
      fun w hw hwmax ↦ hψ ▸ ⟨hw, hwmax⟩
    -- `F^ψ = {x}`
    have hxuniq : ∀ z ∈ (F : Set E), ψ x ≤ ψ z → z = x := fun z hz hxz ↦
      (eq_of_mem_segment_neg hφx hφy (hmem z (hFQ hz) fun v hv ↦ (hxmax v hv).trans hxz)).1
        (hF1 z hz)
    -- `F^(-ψ) = {y}`
    have hymin : ∀ w ∈ (F : Set E), ψ y ≤ ψ w := fun w hw ↦ by
      have := hymax (-w) (hc.neg_mem (hFQ hw))
      simp only [map_neg, neg_le_neg_iff] at this
      exact this
    have hyuniq : ∀ z ∈ (F : Set E), ψ z ≤ ψ y → z = y := fun z hz hzy ↦ by
      have hseg := hmem (-z) (hc.neg_mem (hFQ hz)) fun v hv ↦ by
        have := hymax v hv
        rw [map_neg] at this ⊢
        linarith
      have := (eq_of_mem_segment_neg hφx hφy hseg).2 (by rw [map_neg, hF1 z hz])
      exact neg_injective this
    refine ⟨fun hxy ↦ ?_, ψ, argmax_eq_singleton_iff.2 ⟨hx, fun w hw ↦ hxmax w (hFQ hw), hxuniq⟩,
      ?_⟩
    · -- if `x = y`, `ψ` is constant on `F`, so `F = {x}`, against `rk F = finrank E ≥ 2`
      subst hxy
      have hFx : (F : Set E) = {x} := Subset.antisymm
        (fun z hz ↦ hxuniq z hz (hymin z hz)) (singleton_subset_iff.2 hx)
      have := hF.1
      rw [Face.rank_eq_finrank_vectorSpan_add_one F ⟨x, hx⟩, hFx, vectorSpan_singleton,
        finrank_bot] at this
      omega
    · have h := (argmax_eq_singleton_iff (F := (F : Set E)) (g := fun z ↦ -ψ z) (x := y)).2
        ⟨hy, fun w hw ↦ neg_le_neg (hymin w hw), fun z hz hz' ↦ hyuniq z hz (neg_le_neg_iff.1 hz')⟩
      simpa only [neg_le_neg_iff] using h

/-! ### Part (b) -/

/-- Splitting a finite count by a second predicate. -/
private theorem natCard_subtype_split {α : Type*} (p q : α → Prop) [Finite {x // p x}] :
    Nat.card {x // p x} = Nat.card {x // p x ∧ q x} + Nat.card {x // p x ∧ ¬ q x} := by
  classical
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p fun x ↦ ¬ q x), ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl fun x : {x // p x} ↦ q x.val).symm

/-- **The edges of a face across a full facet**: for a full
facet `F` of a full-dimensional polytope `Q` centred at `0`, with `finrank E ≥ 2`, and any face `G`
of `Q`, `f_1(G) = f_1(F ∩ G) + f_1(F ∩ -G) + m(G)`, where `m(G)` is the number of ordered strictly
antipodal pairs `(x, y)` of `F` with `x ∈ F ∩ G` and `y ∈ F ∩ -G`. The edges of `G` inside `F` are
those of `F ∩ G`, the edges inside `-F` those of `-(F ∩ -G)`, and the others are the segments
`[x, -y]` for these pairs (part (a)). -/
theorem CentralAt.natCard_edges_eq_add_mixed_of_isFullFacet {Q : Set E} (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F)
    (h2 : 2 ≤ finrank ℝ E) (G : Face Q) :
    f[(G : Set E), 2] = f[(F : Set E) ∩ G, 2] + f[(F : Set E) ∩ -(G : Set E), 2] +
      Nat.card {p : E × E // p.1 ∈ (F : Set E) ∩ G ∧ p.2 ∈ (F : Set E) ∩ -(G : Set E) ∧
        IsStrictlyAntipodal (F : Set E) p.1 p.2} := by
  obtain ⟨φ, -, hFφ⟩ := hc.exists_dual_of_isFullFacet hQ hfull hF
  have hF1 : ∀ z ∈ (F : Set E), φ z = 1 := fun z hz ↦ by rw [hFφ] at hz; exact hz.2
  -- `F` and `-F` are disjoint
  have hFn : ∀ z ∈ (F : Set E), -z ∉ (F : Set E) := fun z hz hz' ↦ by
    have := hF1 (-z) hz'
    rw [map_neg, hF1 z hz] at this
    norm_num at this
  have := hQ.finite_face
  -- the edges of `G`, of `F ∩ G` and of `-(F ∩ -G) = -F ∩ G`, counted among the faces of `Q`
  have hG : f[(G : Set E), 2] = Nat.card {K : Face Q // (K : Set E) ⊆ G ∧ K.rank = 2} :=
    Face.natCard_rank_eq G 2
  have hR : f[(F : Set E) ∩ G, 2] =
      Nat.card {K : Face Q // (K : Set E) ⊆ (F : Set E) ∩ G ∧ K.rank = 2} :=
    Face.natCard_rank_eq ⟨(F : Set E) ∩ G, F.isFaceOf.inter G.isFaceOf⟩ 2
  have hT : f[(F : Set E) ∩ -(G : Set E), 2] =
      Nat.card {K : Face Q // (K : Set E) ⊆ -(F : Set E) ∩ G ∧ K.rank = 2} := by
    rw [← natCard_rank_neg, Set.inter_neg, neg_neg]
    exact Face.natCard_rank_eq ⟨-(F : Set E) ∩ G, (hc.isFaceOf_neg F.isFaceOf).inter G.isFaceOf⟩ 2
  -- the three classes of edges of `G`
  have hsplit₁ : Nat.card {K : Face Q // (K : Set E) ⊆ G ∧ K.rank = 2} =
      Nat.card {K : Face Q // ((K : Set E) ⊆ G ∧ K.rank = 2) ∧ (K : Set E) ⊆ F} +
        Nat.card {K : Face Q // ((K : Set E) ⊆ G ∧ K.rank = 2) ∧ ¬ (K : Set E) ⊆ F} :=
    natCard_subtype_split (fun K : Face Q ↦ (K : Set E) ⊆ G ∧ K.rank = 2)
      fun K ↦ (K : Set E) ⊆ F
  have hsplit₂ :
      Nat.card {K : Face Q // ((K : Set E) ⊆ G ∧ K.rank = 2) ∧ ¬ (K : Set E) ⊆ F} =
        Nat.card {K : Face Q // (((K : Set E) ⊆ G ∧ K.rank = 2) ∧ ¬ (K : Set E) ⊆ F) ∧
          (K : Set E) ⊆ -(F : Set E)} +
        Nat.card {K : Face Q // (((K : Set E) ⊆ G ∧ K.rank = 2) ∧ ¬ (K : Set E) ⊆ F) ∧
          ¬ (K : Set E) ⊆ -(F : Set E)} :=
    natCard_subtype_split
      (fun K : Face Q ↦ ((K : Set E) ⊆ G ∧ K.rank = 2) ∧ ¬ (K : Set E) ⊆ F)
      fun K ↦ (K : Set E) ⊆ -(F : Set E)
  -- edges inside `F`
  have hA : Nat.card {K : Face Q // ((K : Set E) ⊆ G ∧ K.rank = 2) ∧ (K : Set E) ⊆ F} =
      Nat.card {K : Face Q // (K : Set E) ⊆ (F : Set E) ∩ G ∧ K.rank = 2} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ by rw [subset_inter_iff]; tauto)
  -- edges inside `-F`
  have hB : Nat.card {K : Face Q // (((K : Set E) ⊆ G ∧ K.rank = 2) ∧ ¬ (K : Set E) ⊆ F) ∧
        (K : Set E) ⊆ -(F : Set E)} =
      Nat.card {K : Face Q // (K : Set E) ⊆ -(F : Set E) ∩ G ∧ K.rank = 2} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ ?_)
    rw [subset_inter_iff]
    refine ⟨fun ⟨⟨⟨hKG, hK2⟩, _⟩, hKF⟩ ↦ ⟨⟨hKF, hKG⟩, hK2⟩,
      fun ⟨⟨hKF, hKG⟩, hK2⟩ ↦ ⟨⟨⟨hKG, hK2⟩, fun hKF' ↦ ?_⟩, hKF⟩⟩
    obtain ⟨z, hz⟩ := ne_empty_iff_nonempty.1 fun h ↦ by
      rw [(Face.rank_eq_zero_iff K).2 h] at hK2
      exact absurd hK2 (by norm_num)
    exact hFn (-z) (hKF hz) (by rw [neg_neg]; exact hKF' hz)
  -- mixed edges: the segments `[x, -y]` for the strictly antipodal pairs `(x, y)`
  have hseg : ∀ p : {p : E × E // p.1 ∈ (F : Set E) ∩ G ∧ p.2 ∈ (F : Set E) ∩ -(G : Set E) ∧
      IsStrictlyAntipodal (F : Set E) p.1 p.2},
      p.val.1 ≠ -p.val.2 ∧ IsFaceOf (segment ℝ p.val.1 (-p.val.2)) Q := fun p ↦
    isEdge_iff_isFaceOf_segment.1
      ((hc.isStrictlyAntipodal_iff_isEdge_neg_of_isFullFacet hQ hfull hF h2 p.property.1.1
        p.property.2.1.1).1 p.property.2.2)
  let Φ : {p : E × E // p.1 ∈ (F : Set E) ∩ G ∧ p.2 ∈ (F : Set E) ∩ -(G : Set E) ∧
      IsStrictlyAntipodal (F : Set E) p.1 p.2} →
      {K : Face Q // (((K : Set E) ⊆ G ∧ K.rank = 2) ∧ ¬ (K : Set E) ⊆ F) ∧
        ¬ (K : Set E) ⊆ -(F : Set E)} := fun p ↦
    ⟨⟨segment ℝ p.val.1 (-p.val.2), (hseg p).2⟩,
      ⟨⟨G.isFaceOf.convex.segment_subset p.property.1.2 p.property.2.1.2,
        (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 (hseg p).1⟩,
        fun h ↦ hFn _ p.property.2.1.1 (h (right_mem_segment ℝ _ _))⟩,
      fun h ↦ hFn _ p.property.1.1 (h (left_mem_segment ℝ _ _))⟩
  have hinj : Function.Injective Φ := by
    intro p q h
    have hs : segment ℝ p.val.1 (-p.val.2) = segment ℝ q.val.1 (-q.val.2) :=
      congrArg (fun K : Face Q ↦ (K : Set E)) (congrArg Subtype.val h)
    have e₁ := (eq_of_mem_segment_neg (hF1 _ q.property.1.1) (hF1 _ q.property.2.1.1)
      (hs ▸ left_mem_segment ℝ _ _)).1 (hF1 _ p.property.1.1)
    have e₂ := (eq_of_mem_segment_neg (hF1 _ q.property.1.1) (hF1 _ q.property.2.1.1)
      (hs ▸ right_mem_segment ℝ _ _)).2 (by rw [map_neg, hF1 _ p.property.2.1.1])
    exact Subtype.ext (Prod.ext e₁ (neg_injective e₂))
  have hsurj : Function.Surjective Φ := by
    rintro ⟨K, ⟨⟨hKG, hK2⟩, hKF⟩, hKF'⟩
    -- an edge `K = [a, b]` with `a ∈ F` and `b ∈ -F` comes from the pair `(a, -b)`
    have key : ∀ a b, a ∈ (F : Set E) → -b ∈ (F : Set E) → (K : Set E) = segment ℝ a b →
        ∃ p, Φ p = ⟨K, ⟨⟨hKG, hK2⟩, hKF⟩, hKF'⟩ := by
      intro a b ha hb hKab
      have haG : a ∈ (G : Set E) := hKG (hKab ▸ left_mem_segment ℝ a b)
      have hbG : b ∈ (G : Set E) := hKG (hKab ▸ right_mem_segment ℝ a b)
      have hedge : IsEdge Q a (-(-b)) := by rw [neg_neg]; exact ⟨K, hK2, hKab⟩
      refine ⟨⟨(a, -b), ⟨ha, haG⟩, ⟨hb, by rwa [mem_neg, neg_neg]⟩,
        (hc.isStrictlyAntipodal_iff_isEdge_neg_of_isFullFacet hQ hfull hF h2 ha hb).2 hedge⟩, ?_⟩
      refine Subtype.ext (SetLike.coe_injective ?_)
      change segment ℝ a (-(-b)) = (K : Set E)
      rw [neg_neg, hKab]
    obtain ⟨v, hv, w, hw, -, hK⟩ := (Face.rank_eq_two_iff hQ K).1 hK2
    rcases hF.2 hv with hvF | hvF <;> rcases hF.2 hw with hwF | hwF
    · exact (hKF (by rw [hK]; exact F.isFaceOf.convex.segment_subset hvF hwF)).elim
    · exact key v w hvF hwF hK
    · exact key w v hwF hvF (hK.trans (segment_symm ℝ v w))
    · exact (hKF' (by rw [hK]; exact F.isFaceOf.convex.neg.segment_subset hvF hwF)).elim
  have hC : Nat.card {K : Face Q // (((K : Set E) ⊆ G ∧ K.rank = 2) ∧ ¬ (K : Set E) ⊆ F) ∧
        ¬ (K : Set E) ⊆ -(F : Set E)} =
      Nat.card {p : E × E // p.1 ∈ (F : Set E) ∩ G ∧ p.2 ∈ (F : Set E) ∩ -(G : Set E) ∧
        IsStrictlyAntipodal (F : Set E) p.1 p.2} :=
    (Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩).symm
  rw [hG, hR, hT, hsplit₁, hsplit₂, hA, hB, hC, add_assoc]

end KalaiD5
