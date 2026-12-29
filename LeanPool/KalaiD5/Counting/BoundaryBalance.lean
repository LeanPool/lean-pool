/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import LeanPool.KalaiD5.Geometry.VertexCut
public import LeanPool.KalaiD5.Counting.VertexDegree

/-!
# Boundary balance of a three-polytope

* `PolytopeSet.ncard_extremePoints_diff_le_natCard_add_one`: the vertices outside a face `C`
  (`∅` allowed) induce a connected subgraph of the edge graph (`reflTransGen_isEdge_of_lt`, applied
  to `-ψ` for `C = X^ψ`), so there are at least as many edges disjoint from `C` as vertices outside
  `C` minus one: `η_C ≥ 0`.
* `PolytopeSet.natCard_rank_three_sub_four_eq`: for a `2`-face `C` of a `3`-polytope, `f_1` splits
  as `p + a + b` (edges inside `C`, edges meeting `C` in one endpoint, edges disjoint from `C`),
  with `p = f_0(C)` (`ncard_extremePoints_eq_natCard_edges`) and `∑_{x ∈ C} deg x = 2p + a`;
  Euler's relation `euler_three` then gives the identity.

Edges are the rank-`2` faces; "edge disjoint from `C`" and "edge with no endpoint in `C`" agree
because `C` is extreme.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Edges and a face -/

/-- A segment with endpoints in `X` misses a face `C` of `X` iff neither endpoint is in `C`. -/
theorem IsFaceOf.disjoint_segment_iff {C : Set E} (hC : IsFaceOf C X) {a b : E} (haX : a ∈ X)
    (hbX : b ∈ X) : Disjoint (segment ℝ a b) C ↔ a ∉ C ∧ b ∉ C := by
  refine ⟨fun h ↦ ⟨fun ha ↦ Set.disjoint_left.1 h (left_mem_segment ℝ a b) ha,
    fun hb ↦ Set.disjoint_left.1 h (right_mem_segment ℝ a b) hb⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  refine Set.disjoint_left.2 fun x hx hxC ↦ ?_
  rw [← insert_endpoints_openSegment] at hx
  rcases hx with rfl | rfl | hx
  · exact ha hxC
  · exact hb hxC
  · exact ha (hC.isExtreme.left_mem_of_mem_openSegment haX hbX hxC hx)

/-- A segment with endpoints in `X` lies in a face `C` of `X` iff both endpoints do. -/
theorem IsFaceOf.segment_subset_iff {C : Set E} (hC : IsFaceOf C X) {a b : E} :
    segment ℝ a b ⊆ C ↔ a ∈ C ∧ b ∈ C :=
  ⟨fun h ↦ ⟨h (left_mem_segment ℝ a b), h (right_mem_segment ℝ a b)⟩,
    fun ⟨ha, hb⟩ ↦ hC.convex.segment_subset ha hb⟩

/-! ### The cycle rank outside a face is nonnegative -/

namespace PolytopeSet

/-- The graph on the vertices of `X` outside a face `C`, with `[a, b]` an edge of `X`. -/
private def outsideGraph (X : Set E) (C : Set E) : SimpleGraph ↥(Set.extremePoints ℝ X \ C) where
  Adj a b := IsEdge X a b
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (isEdge_iff_isFaceOf_segment.1 h).1 rfl⟩

/-- If a face `C` of `X` is cut out of the vertices by `t < μ`, then there are at least as many
edges disjoint from `C` as vertices outside `C`, minus one. -/
private theorem ncard_diff_le_of_cut (hX : PolytopeSet X) (C : Face X) (μ : Module.Dual ℝ E)
    (t : ℝ) (hcut : ∀ v ∈ Set.extremePoints ℝ X, v ∉ (C : Set E) ↔ t < μ v) :
    ((Set.extremePoints ℝ X) \ (C : Set E)).ncard ≤
      Nat.card {G : Face X // G.rank = 2 ∧ Disjoint (G : Set E) (C : Set E)} + 1 := by
  classical
  set W := Set.extremePoints ℝ X \ (C : Set E) with hW
  let G := outsideGraph X C
  have hpath : ∀ x y : E, Relation.ReflTransGen (fun a b ↦ IsEdge X a b ∧ t < μ a ∧ t < μ b) x y →
      ∀ (hx : x ∈ W) (hy : y ∈ W), G.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y h
    induction h with
    | refl => exact fun hx hy ↦ SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      intro hx hc
      have hbV : b ∈ Set.extremePoints ℝ X := hbc.1.symm.mem_extremePoints_right
      have hb : b ∈ W := ⟨hbV, (hcut b hbV).2 hbc.2.1⟩
      exact (ih hx hb).trans (SimpleGraph.Adj.reachable (G := G) (u := ⟨b, hb⟩) (v := ⟨c, hc⟩)
        hbc.1)
  rcases W.eq_empty_or_nonempty with h0 | ⟨w, hw⟩
  · rw [h0, ncard_empty]
    exact Nat.zero_le _
  have hconn : G.Connected := by
    have : Nonempty W := ⟨⟨w, hw⟩⟩
    exact ⟨fun a b ↦ hpath a b (hX.reflTransGen_isEdge_of_lt μ t a.property.1 b.property.1
      ((hcut a a.property.1).1 a.property.2) ((hcut b b.property.1).1 b.property.2)) a.property
          b.property⟩
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  -- each edge of the graph is an edge of `X` disjoint from `C`, and different edges differ
  have hex : ∀ e : G.edgeSet, ∃ F : Face X, F.rank = 2 ∧ Disjoint (F : Set E) (C : Set E) ∧
      ∀ a b : W, s(a, b) = e.val → (F : Set E) = segment ℝ (a : E) b := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hne, hface⟩ := isEdge_iff_isFaceOf_segment.1 ((SimpleGraph.mem_edgeSet G).1 he)
      refine ⟨⟨_, hface⟩, (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 hne,
        (C.isFaceOf.disjoint_segment_iff (extremePoints_subset a.property.1)
          (extremePoints_subset b.property.1)).2 ⟨a.property.2, b.property.2⟩, fun a' b' h ↦ ?_⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact segment_symm ℝ _ _
  choose f hf1 hf2 hf3 using hex
  have hinj : Function.Injective fun e : G.edgeSet ↦
      (⟨f e, hf1 e, hf2 e⟩ : {F : Face X // F.rank = 2 ∧ Disjoint (F : Set E) (C : Set E)}) := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ h
    have h' : f ⟨e, he⟩ = f ⟨e', he'⟩ := congrArg (fun F ↦ (F.val : Face X)) h
    induction e using Sym2.ind with
    | _ a b =>
    induction e' using Sym2.ind with
    | _ a' b' =>
    have h1 := hf3 ⟨s(a, b), he⟩ a b rfl
    have h2 := hf3 ⟨s(a', b'), he'⟩ a' b' rfl
    have h3 : segment ℝ a.val b.val = segment ℝ a'.val b'.val := by
      rw [← h1, ← h2, h']
    have h4 := congrArg (Set.extremePoints ℝ) h3
    rw [extremePoints_segment, extremePoints_segment] at h4
    refine Subtype.ext ?_
    rw [Sym2.eq_iff]
    rcases Set.pair_eq_pair_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact Or.inl ⟨Subtype.ext h5, Subtype.ext h6⟩
    · exact Or.inr ⟨Subtype.ext h5, Subtype.ext h6⟩
  have hfin := hX.finite_face
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_coe_set_eq] at hcard
  rw [hW]
  omega

/-- **The cycle rank outside a face is nonnegative** (`η_C ≥ 0`): for every face `C` of a polytope
`X`, including `∅`, the number of vertices outside `C` is at most one more than the number of edges
(faces of rank `2`) disjoint from `C`. The vertices outside `C = X^ψ` are those with `-ψ` above
`-max ψ`, so they induce a connected graph by `reflTransGen_isEdge_of_lt`, and a connected graph on
`q` vertices has at least `q - 1` edges. -/
theorem ncard_extremePoints_diff_le_natCard_add_one (hX : PolytopeSet X) (C : Face X) :
    ((Set.extremePoints ℝ X) \ (C : Set E)).ncard ≤
      Nat.card {G : Face X // G.rank = 2 ∧ Disjoint (G : Set E) (C : Set E)} + 1 := by
  rcases (C : Set E).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · refine hX.ncard_diff_le_of_cut C 0 (-1) fun v _ ↦ ?_
    simp [h0]
  obtain ⟨ψ, hψ⟩ := C.isFaceOf.exists_eq_argmax hX ⟨x₀, hx₀⟩
  have hx₀' : x₀ ∈ {x ∈ X | ∀ y ∈ X, ψ y ≤ ψ x} := hψ ▸ hx₀
  refine hX.ncard_diff_le_of_cut C (-ψ) (-ψ x₀) fun v hv ↦ ?_
  have hvX : v ∈ X := extremePoints_subset hv
  rw [show (-ψ) v = -ψ v from rfl, neg_lt_neg_iff]
  have hC : (C : Set E) = {x ∈ X | ∀ y ∈ X, ψ y ≤ ψ x} := hψ
  rw [hC]
  refine ⟨fun h ↦ ?_, fun h hv' ↦ ?_⟩
  · refine lt_of_le_of_ne (hx₀'.2 v hvX) fun heq ↦ h ⟨hvX, fun y hy ↦ ?_⟩
    rw [heq]
    exact hx₀'.2 y hy
  · exact h.not_ge (hv'.2 x₀ hx₀'.1)

/-! ### The facet balance -/

open Classical in
/-- An edge `K` of `X` has `2`, `1` or `0` vertices in a face `C`, according to whether `K ⊆ C`,
`K` meets `C` without lying in it, or `K` is disjoint from `C`. -/
private theorem ncard_extremePoints_inter_edge_face (hX : PolytopeSet X) (C K : Face X)
    (hK : K.rank = 2) :
    (Set.extremePoints ℝ (C : Set E) ∩ (K : Set E)).ncard =
      (if (K : Set E) ⊆ C then 2 else 0) +
        (if ¬ (K : Set E) ⊆ C ∧ ¬ Disjoint (K : Set E) (C : Set E) then 1 else 0) := by
  obtain ⟨v, hv, w, hw, hvw, hKvw⟩ := (Face.rank_eq_two_iff hX K).1 hK
  have hCv : Set.extremePoints ℝ (C : Set E) = (C : Set E) ∩ Set.extremePoints ℝ X :=
    C.isFaceOf.extremePoints_eq
  have hKv : Set.extremePoints ℝ (K : Set E) = (K : Set E) ∩ Set.extremePoints ℝ X :=
    K.isFaceOf.extremePoints_eq
  have hKV : (K : Set E) ∩ Set.extremePoints ℝ X = {v, w} := by
    rw [← hKv, hKvw, extremePoints_segment]
  have hset : Set.extremePoints ℝ (C : Set E) ∩ (K : Set E) =
      {x | x ∈ ({v, w} : Set E) ∧ x ∈ (C : Set E)} := by
    ext x
    have hx : x ∈ (K : Set E) ∩ Set.extremePoints ℝ X ↔ x ∈ ({v, w} : Set E) := by rw [hKV]
    rw [hCv]
    constructor
    · rintro ⟨⟨hxC, hxV⟩, hxK⟩
      exact ⟨hx.1 ⟨hxK, hxV⟩, hxC⟩
    · rintro ⟨hxvw, hxC⟩
      obtain ⟨hxK, hxV⟩ := hx.2 hxvw
      exact ⟨⟨hxC, hxV⟩, hxK⟩
  have hsub : segment ℝ v w ⊆ (C : Set E) ↔ v ∈ (C : Set E) ∧ w ∈ (C : Set E) :=
    C.isFaceOf.segment_subset_iff
  have hdis : Disjoint (segment ℝ v w) (C : Set E) ↔ v ∉ (C : Set E) ∧ w ∉ (C : Set E) :=
    C.isFaceOf.disjoint_segment_iff (extremePoints_subset hv) (extremePoints_subset hw)
  rw [hset, hKvw]
  by_cases hvC : v ∈ (C : Set E) <;> by_cases hwC : w ∈ (C : Set E)
  · have hs : {x | x ∈ ({v, w} : Set E) ∧ x ∈ (C : Set E)} = {v, w} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      aesop
    have h1 := hsub.2 ⟨hvC, hwC⟩
    rw [hs, Set.ncard_pair hvw]
    simp [h1]
  · have hs : {x | x ∈ ({v, w} : Set E) ∧ x ∈ (C : Set E)} = {v} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      aesop
    have h1 : ¬ segment ℝ v w ⊆ (C : Set E) := fun h ↦ hwC (hsub.1 h).2
    have h2 : ¬ Disjoint (segment ℝ v w) (C : Set E) := fun h ↦ (hdis.1 h).1 hvC
    rw [hs, Set.ncard_singleton]
    simp [h1, h2]
  · have hs : {x | x ∈ ({v, w} : Set E) ∧ x ∈ (C : Set E)} = {w} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      aesop
    have h1 : ¬ segment ℝ v w ⊆ (C : Set E) := fun h ↦ hvC (hsub.1 h).1
    have h2 : ¬ Disjoint (segment ℝ v w) (C : Set E) := fun h ↦ (hdis.1 h).2 hwC
    rw [hs, Set.ncard_singleton]
    simp [h1, h2]
  · have hs : {x | x ∈ ({v, w} : Set E) ∧ x ∈ (C : Set E)} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      aesop
    have h1 : ¬ segment ℝ v w ⊆ (C : Set E) := fun h ↦ hvC (hsub.1 h).1
    have h2 := hdis.2 ⟨hvC, hwC⟩
    rw [hs, Set.ncard_empty]
    simp [h1, h2]

open Classical in
/-- The edges of `X` split into those inside a face `C`, those with exactly one vertex in `C`, and
those disjoint from `C`; and the degrees of the vertices of `C` add up to `2p + a`, with `p` the
number of edges inside `C` and `a` the number of crossing edges. -/
private theorem natCard_edges_face_decomp (hX : PolytopeSet X) (C : Face X) :
    Nat.card {K : Face X // K.rank = 2} =
        Nat.card {K : Face X // K.rank = 2 ∧ (K : Set E) ⊆ C} +
          Nat.card {K : Face X // K.rank = 2 ∧ ¬ (K : Set E) ⊆ C ∧ ¬ Disjoint (K : Set E) C} +
          Nat.card {K : Face X // K.rank = 2 ∧ Disjoint (K : Set E) C} ∧
      ∑ x ∈ (C.isFaceOf.polytopeSet hX).extremePoints_finite.toFinset,
          Nat.card {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)} =
        2 * Nat.card {K : Face X // K.rank = 2 ∧ (K : Set E) ⊆ C} +
          Nat.card {K : Face X // K.rank = 2 ∧ ¬ (K : Set E) ⊆ C ∧ ¬ Disjoint (K : Set E) C} := by
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  set T2 : Finset (Face X) := Finset.univ.filter fun K ↦ K.rank = 2 with hT2
  have hcard : ∀ P : Face X → Prop, Nat.card {K : Face X // K.rank = 2 ∧ P K} =
      (T2.filter P).card := fun P ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun K ↦ ?_)
    simp [T2]
  have hne : ∀ K ∈ T2, (K : Set E).Nonempty := fun K hK ↦ by
    refine ne_empty_iff_nonempty.1 fun h0 ↦ ?_
    have := (Finset.mem_filter.1 hK).2
    rw [(Face.rank_eq_zero_iff K).2 h0] at this
    omega
  have hn1 : Nat.card {K : Face X // K.rank = 2} = T2.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hrk : ∀ K ∈ T2, K.rank = 2 := fun K hK ↦ by
    rw [hT2] at hK
    exact (Finset.mem_filter.1 hK).2
  clear_value T2
  refine ⟨?_, ?_⟩
  · rw [hcard, hcard, hcard, hn1, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    by_cases h1 : (K : Set E) ⊆ C
    · have h2 : ¬ Disjoint (K : Set E) C := fun h ↦ by
        have := h.eq_bot_of_le h1
        exact (hne K hK).ne_empty (by simpa using this)
      simp [h1, h2]
    · by_cases h2 : Disjoint (K : Set E) C <;> simp [h1, h2]
  · have hdeg : ∀ x : E, Nat.card {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)} =
        (T2.filter fun K : Face X ↦ x ∈ (K : Set E)).card := fun x ↦ hcard _
    set Cv := (C.isFaceOf.polytopeSet hX).extremePoints_finite.toFinset with hCv
    have hn : ∀ K ∈ T2, (Cv.filter fun x ↦ x ∈ (K : Set E)).card =
        (if (K : Set E) ⊆ C then 2 else 0) +
          (if ¬ (K : Set E) ⊆ C ∧ ¬ Disjoint (K : Set E) (C : Set E) then 1 else 0) := fun K hK ↦ by
      rw [← hX.ncard_extremePoints_inter_edge_face C K (hrk K hK),
        ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [SetLike.mem_coe, Finset.coe_filter, mem_ofPred_eq, mem_inter_iff,
        and_congr_left_iff]
      exact fun _ ↦ Set.Finite.mem_toFinset _
    calc ∑ x ∈ Cv, Nat.card {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)}
        = ∑ x ∈ Cv, (T2.filter fun K : Face X ↦ x ∈ (K : Set E)).card :=
          Finset.sum_congr rfl fun x _ ↦ hdeg x
      _ = ∑ K ∈ T2, (Cv.filter fun x ↦ x ∈ (K : Set E)).card :=
          Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (fun (x : E) (K : Face X) ↦ x ∈ (K : Set E))
      _ = _ := by
        rw [Finset.sum_congr rfl hn, Finset.sum_add_distrib, hcard, hcard, Finset.card_filter,
          Finset.card_filter, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> simp
        · exact Finset.sum_congr rfl fun K _ ↦ by congr

/-- **The facet balance of a three-polytope** (`β = λ_C + ∑_{x ∈ C} σ_x + η_C`): for a `2`-face `C`
of a `3`-polytope `X`, `β = f_2(X) - 4` equals `λ_C = f_0(C) - 3`, plus the degree excesses
`deg x - 3` of the vertices `x` of `C`, plus the cycle rank `η_C = b - q + 1` of the graph induced
outside `C` (`b` edges disjoint from `C`, `q` vertices outside `C`). Here `f_i` counts faces of
rank `i + 1`, and the degree `deg x` is the number of faces of rank `2` through `x`. The last
summand is nonnegative by `ncard_extremePoints_diff_le_natCard_add_one`. With `p = f_0(C)` edges
inside `C`, `a` edges crossing, `f_1 = p + a + b`, `∑_{x ∈ C} deg x = 2p + a`, `f_0 = p + q`, the
identity is Euler's relation `euler_three`. -/
theorem natCard_rank_three_sub_four_eq (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (C : Face X) (hC : C.rank = 3) :
    (Nat.card {G : Face X // G.rank = 3} : ℤ) - 4 =
      (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) +
        ∑ᶠ x ∈ Set.extremePoints ℝ (C : Set E),
          ((Nat.card {G : Face X // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ) - 3) +
      ((Nat.card {G : Face X // G.rank = 2 ∧ Disjoint (G : Set E) (C : Set E)} : ℤ) -
        ((Set.extremePoints ℝ X) \ (C : Set E)).ncard + 1) := by
  classical
  obtain ⟨hf1, hdeg⟩ := hX.natCard_edges_face_decomp C
  have hCpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have hCfin := hCpoly.extremePoints_finite
  have hp : Nat.card {K : Face X // K.rank = 2 ∧ (K : Set E) ⊆ C} =
      (Set.extremePoints ℝ (C : Set E)).ncard := by
    rw [hX.ncard_extremePoints_eq_natCard_edges hC]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ and_comm)
  have hV : (Set.extremePoints ℝ (C : Set E)).ncard +
      ((Set.extremePoints ℝ X) \ (C : Set E)).ncard = (Set.extremePoints ℝ X).ncard := by
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.extremePoints ℝ X) (C : Set E)
      hX.extremePoints_finite
    have hCv : Set.extremePoints ℝ (C : Set E) = (C : Set E) ∩ Set.extremePoints ℝ X :=
      C.isFaceOf.extremePoints_eq
    rwa [Set.inter_comm, ← hCv] at this
  have hsum : ∑ᶠ x ∈ Set.extremePoints ℝ (C : Set E),
      ((Nat.card {G : Face X // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ) - 3) =
        (2 * Nat.card {K : Face X // K.rank = 2 ∧ (K : Set E) ⊆ C} : ℕ) +
          (Nat.card {K : Face X // K.rank = 2 ∧ ¬ (K : Set E) ⊆ C ∧
            ¬ Disjoint (K : Set E) C} : ℕ) - 3 * (Set.extremePoints ℝ (C : Set E)).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hCfin, Finset.sum_sub_distrib, Finset.sum_const,
      ← Set.ncard_eq_toFinset_card _ hCfin]
    have : (∑ x ∈ hCfin.toFinset, (Nat.card {G : Face X // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ)) =
        ((2 * Nat.card {K : Face X // K.rank = 2 ∧ (K : Set E) ⊆ C} +
          Nat.card {K : Face X // K.rank = 2 ∧ ¬ (K : Set E) ⊆ C ∧
            ¬ Disjoint (K : Set E) C} : ℕ) : ℤ) := by
      rw [← hdeg]
      push_cast
      rfl
    rw [this]
    push_cast
    simp only [nsmul_eq_mul]
    ring
  have hE := hX.euler_three h3
  rw [hX.natCard_rank_eq_one] at hE
  rw [hsum]
  push_cast
  have hf1' : (Nat.card {K : Face X // K.rank = 2} : ℤ) =
      Nat.card {K : Face X // K.rank = 2 ∧ (K : Set E) ⊆ C} +
        Nat.card {K : Face X // K.rank = 2 ∧ ¬ (K : Set E) ⊆ C ∧ ¬ Disjoint (K : Set E) C} +
        Nat.card {K : Face X // K.rank = 2 ∧ Disjoint (K : Set E) C} := by exact_mod_cast hf1
  rw [hp] at hf1' ⊢
  have hV' : ((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) +
      ((Set.extremePoints ℝ X) \ (C : Set E)).ncard = (Set.extremePoints ℝ X).ncard := by
    exact_mod_cast hV
  linarith

end PolytopeSet

end KalaiD5
