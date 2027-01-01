/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import LeanPool.KalaiD5.Geometry.Exposed
public import LeanPool.KalaiD5.Geometry.FaceStructure
public import LeanPool.KalaiD5.LocalGeometry.PolarCubeSection

/-!
# Five pairs with a full-support dependency have at least 32 edges

Let `Q ⊆ E` be a full-dimensional polytope with `dim E = 4` and antipodal representatives
`v₁, …, v₅` whose dependency has full support (`J_v = ∅`). Then `Q` has at least `32` edges.

* `six_le_card_filter_add_lt_half` (step (6)): positive weights `c : Fin 5 → ℝ` of sum `1` have at
  least six *light* pairs `{i, j}`, `c i + c j < 1/2`. A finite statement, no geometry.
  The bound on pairwise intersecting families of `2`-subsets is mathlib's Erdős–Ko–Rado theorem.
* `PolytopeSet.exists_face_rank_two_of_lt`, `PolytopeSet.mem_pair_of_segment_eq`: a functional
  maximal exactly at two vertices exposes the edge between them, and an edge between vertices
  determines its endpoints.
* `IsAntipodalReps.signFlip`: flipping the signs of representatives gives representatives.
* `IsAntipodalReps.lt_half_of_sum_smul_eq_zero` (step (2)): irredundancy gives `c i < 1/2`.
* `IsAntipodalReps.exists_edge`, `IsAntipodalReps.exists_edge_of_weights` (steps (3)–(5)): a
  functional taking the values `±1` exactly at two vertices and values in `(-1, 1)` at the others
  exposes the edge between them; the functionals come from the realization property of step (3).
* `IsAntipodalReps.thirty_two_le_natCard_edges_of_weights` (step (7)): the count, from weights
  and the realization property of step (3). The edges `[w i, -w j]` and `[±w i, ±w j]` are
  injectively indexed by canonical pairs of vertex labels.
* `IsAntipodalReps.exists_dep_ne_zero`, `IsAntipodalReps.exists_sign_weights` (steps (1)–(3)):
  the normalization, stated for any finite index type `ι` with `dim E = |ι| - 1`; it is reused for
  six pairs in `LocalGeometry/SixPairs.lean`.
* `IsAntipodalReps.thirty_two_le_natCard_edges`: the main theorem; steps (1) and (3) from the
  linear algebra of `CubeSection`.

The binder `CentralAt 0 Q` is not needed: the proof needs
only the vertex description `IsAntipodalReps.extremePoints_eq` and `IsAntipodalReps.ne_zero`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

/-! ### Step (6): at least six light pairs -/

/-- Two disjoint pairs of indices carry total weight `< 1`: the fifth weight is positive. -/
private theorem sum_four_lt_one {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1)
    {p q : Fin 5 × Fin 5} (hpq : Disjoint ({p.1, p.2} : Finset (Fin 5)) {q.1, q.2})
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) : c p.1 + c p.2 + (c q.1 + c q.2) < 1 := by
  set s : Finset (Fin 5) := {p.1, p.2} ∪ {q.1, q.2} with hsdef
  have hcard : s.card < (Finset.univ : Finset (Fin 5)).card := by
    rw [hsdef, Finset.card_union_of_disjoint hpq, Finset.card_pair hp, Finset.card_pair hq]
    simp
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hlt : ∑ i ∈ s, c i < ∑ i, c i :=
    Finset.sum_lt_sum_of_subset (Finset.subset_univ s) (Finset.mem_univ m) hm (hc m)
      fun i _ _ ↦ (hc i).le
  rwa [hsdef, Finset.sum_union hpq, Finset.sum_pair hp, Finset.sum_pair hq, hs] at hlt

/-- A pairwise intersecting family of `2`-subsets of a `5`-set has at most `4` members
(Erdős–Ko–Rado). Pairs `p` with `p.1 < p.2` are identified with their underlying `2`-subsets. -/
private theorem card_le_four_of_intersecting (S : Finset (Fin 5 × Fin 5))
    (hS : ∀ p ∈ S, p.1 < p.2)
    (h : ∀ p ∈ S, ∀ q ∈ S, ¬ Disjoint ({p.1, p.2} : Finset (Fin 5)) {q.1, q.2}) :
    S.card ≤ 4 := by
  have hinj : Set.InjOn (fun p : Fin 5 × Fin 5 ↦ ({p.1, p.2} : Finset (Fin 5))) S := by
    intro p hp q hq hpq
    have hp' := hS p hp
    have hq' := hS q hq
    have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin 5)) := by
      rw [← show ({p.1, p.2} : Finset (Fin 5)) = {q.1, q.2} from hpq]; simp
    have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin 5)) := by
      rw [← show ({p.1, p.2} : Finset (Fin 5)) = {q.1, q.2} from hpq]; simp
    have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin 5)) := by
      rw [show ({p.1, p.2} : Finset (Fin 5)) = {q.1, q.2} from hpq]; simp
    have h4 : q.2 ∈ ({p.1, p.2} : Finset (Fin 5)) := by
      rw [show ({p.1, p.2} : Finset (Fin 5)) = {q.1, q.2} from hpq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2 h3 h4
    rw [Fin.lt_def] at hp' hq'
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4 <;> omega
  have hcard := Finset.card_image_of_injOn hinj
  have hint : ((S.image fun p : Fin 5 × Fin 5 ↦ ({p.1, p.2} : Finset (Fin 5))) :
      Set (Finset (Fin 5))).Intersecting := by
    intro a ha b hb
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    exact h p hp q hq
  have hsized : ((S.image fun p : Fin 5 × Fin 5 ↦ ({p.1, p.2} : Finset (Fin 5))) :
      Set (Finset (Fin 5))).Sized 2 := by
    intro a ha
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact Finset.card_pair (hS p hp).ne
  have := Finset.erdos_ko_rado hint hsized (by norm_num)
  rw [hcard] at this
  simpa using this

/-- Part (6): five positive weights of sum `1` have at least six light pairs
`{i, j}` with `c i + c j < 1/2`. Two disjoint heavy pairs would leave a nonpositive fifth weight, so
the heavy pairs pairwise intersect, and such a family has at most four members. -/
theorem six_le_card_filter_add_lt_half {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1) :
    6 ≤ (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 < p.2 ∧ c p.1 + c p.2 < 1 / 2).card := by
  set T : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ p.1 < p.2 with hT
  have hTcard : T.card = 10 := by decide
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun p : Fin 5 × Fin 5 ↦
    c p.1 + c p.2 < 1 / 2)
  have hheavy : (T.filter fun p ↦ ¬ c p.1 + c p.2 < 1 / 2).card ≤ 4 := by
    refine card_le_four_of_intersecting _
      (fun p hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2) fun p hp q hq hdisj ↦ ?_
    have hp' := Finset.mem_filter.1 hp
    have hq' := Finset.mem_filter.1 hq
    have h1 := sum_four_lt_one hc hs hdisj (Finset.mem_filter.1 hp'.1).2.ne
      (Finset.mem_filter.1 hq'.1).2.ne
    linarith [not_lt.1 hp'.2, not_lt.1 hq'.2]
  have hfilt : (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 < p.2 ∧ c p.1 + c p.2 < 1 / 2) =
      T.filter fun p ↦ c p.1 + c p.2 < 1 / 2 := by
    rw [hT, Finset.filter_filter]
  rw [hfilt]
  omega

/-! ### Steps (3)–(5): edges from functionals -/

section Edges

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Set E}

/-- A functional whose maximum on the vertices of the polytope `Q` is attained exactly at two
distinct vertices `x`, `y` exposes the edge `[x, y]`. -/
theorem PolytopeSet.exists_face_rank_two_of_lt (hQ : PolytopeSet Q) {x y : E}
    (hx : x ∈ Set.extremePoints ℝ Q) (hy : y ∈ Set.extremePoints ℝ Q) (hxy : x ≠ y)
    (φ : Module.Dual ℝ E) (hφ : φ x = φ y)
    (hlt : ∀ u ∈ Set.extremePoints ℝ Q, u ≠ x → u ≠ y → φ u < φ x) :
    ∃ K : Face Q, K.rank = 2 ∧ (K : Set E) = segment ℝ x y := by
  have hmax : ∀ z ∈ Q, φ z ≤ φ x := by
    intro z hz
    rw [← hQ.convexHull_extremePoints] at hz
    refine convexHull_min (t := {z | φ z ≤ φ x}) (fun u hu ↦ ?_)
      (convex_halfSpace_le φ.isLinear _) hz
    by_cases hux : u = x
    · subst hux; simp
    by_cases huy : u = y
    · subst huy; exact hφ.ge
    exact (hlt u hu hux huy).le
  have hseg : ((⟨_, isFaceOf_argmax hQ.convex φ⟩ : Face Q) : Set E) = segment ℝ x y := by
    change {z ∈ Q | ∀ y ∈ Q, φ y ≤ φ z} = _
    rw [hQ.argmax_eq_convexHull, ← convexHull_pair]
    congr 1
    ext u
    constructor
    · rintro ⟨hu, hmaxu⟩
      by_contra hne
      exact (hlt u hu (fun h ↦ hne (Or.inl h)) (fun h ↦ hne (Or.inr h))).not_ge
        (hmaxu x (extremePoints_subset hx))
    · rintro (rfl | rfl)
      · exact ⟨hx, fun z hz ↦ hmax z hz⟩
      · exact ⟨hy, fun z hz ↦ hφ ▸ hmax z hz⟩
  exact ⟨_, (Face.rank_eq_two_iff_of_coe_eq_segment _ hseg).2 hxy, hseg⟩

/-- The endpoints of a segment between vertices of `Q` are determined by the segment. -/
theorem PolytopeSet.mem_pair_of_segment_eq (hQ : PolytopeSet Q) {x y x' y' : E}
    (hx : x ∈ Set.extremePoints ℝ Q) (hy : y ∈ Set.extremePoints ℝ Q)
    (h : segment ℝ x y = segment ℝ x' y') : x ∈ ({x', y'} : Set E) := by
  have hsub : segment ℝ x y ⊆ Q :=
    hQ.convex.segment_subset (extremePoints_subset hx) (extremePoints_subset hy)
  have hx' : x ∈ Set.extremePoints ℝ (segment ℝ x y) :=
    inter_extremePoints_subset_extremePoints_of_subset hsub ⟨left_mem_segment ℝ x y, hx⟩
  rw [h, ← convexHull_pair] at hx'
  exact extremePoints_convexHull_subset hx'

end Edges

/-! ### Sign changes of representatives -/

namespace IsAntipodalReps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} {Q : Set E} {v : ι → E}

/-- Representatives are never negatives of each other. -/
theorem ne_neg (h : IsAntipodalReps Q v) (i j : ι) : v i ≠ -v j := fun hij ↦
  Set.disjoint_left.1 h.disjoint (Set.mem_range_self i) ⟨j, by rw [hij, neg_neg]⟩

/-- Replacing each representative `v i` by `ε i • v i` with `ε i = ±1` gives representatives. -/
theorem signFlip (h : IsAntipodalReps Q v) {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsAntipodalReps Q (fun i ↦ ε i • v i) := by
  have key : ∀ (a b : ι → E), (∀ i, a i = b i ∨ a i = -b i) →
      Set.range a ∪ -Set.range a ⊆ Set.range b ∪ -Set.range b := by
    rintro a b hab x (⟨i, rfl⟩ | ⟨i, hi⟩)
    · rcases hab i with h1 | h1
      · exact Or.inl ⟨i, h1.symm⟩
      · exact Or.inr ⟨i, by rw [h1, neg_neg]⟩
    · rcases hab i with h1 | h1
      · exact Or.inr ⟨i, by rw [← h1]; exact hi⟩
      · exact Or.inl ⟨i, neg_injective (h1.symm.trans hi)⟩
  have hw : ∀ i, ε i • v i = v i ∨ ε i • v i = -v i := fun i ↦ by
    rcases hε i with h1 | h1 <;> simp [h1]
  have hv : ∀ i, v i = ε i • v i ∨ v i = -(ε i • v i) := fun i ↦ by
    rcases hε i with h1 | h1 <;> simp [h1]
  refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
  · rcases hε i with h1 | h1 <;> rcases hε j with h2 | h2 <;>
      simp only [h1, h2, one_smul, neg_one_smul, neg_inj] at hij
    · exact h.injective hij
    · exact absurd hij (h.ne_neg i j)
    · exact absurd hij.symm (h.ne_neg j i)
    · exact h.injective hij
  · rw [h.extremePoints_eq]
    exact (key _ _ hv).antisymm (key _ _ hw)
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    rcases hε i with h1 | h1 <;> rcases hε j with h2 | h2 <;>
      simp only [h1, h2, one_smul, neg_one_smul, neg_neg, neg_inj] at hj
    · exact h.ne_neg j i hj
    · obtain rfl := h.injective hj
      rw [h1] at h2; norm_num at h2
    · obtain rfl := h.injective hj
      rw [h1] at h2; norm_num at h2
    · exact h.ne_neg i j hj.symm

/-- Part (2): if `∑ c i • v i = 0` with positive weights of sum `1`, then every
`c i < 1/2`. Otherwise `v i` is a convex combination of `0` and the points `-v j` (`j ≠ i`) of `Q`;
an extreme point of `Q` in such a hull would be one of these points, which is absurd. -/
theorem lt_half_of_sum_smul_eq_zero [Fintype ι] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1)
    (h0 : ∑ i, c i • v i = 0) (i : ι) : c i < 1 / 2 := by
  classical
  by_contra hge
  replace hge := not_lt.1 hge
  have hci := hc i
  set p : ι → E := fun j ↦ if j = i then 0 else -v j with hpdef
  set lam : ι → ℝ := fun j ↦ c j / c i - if j = i then (1 - c i) / c i else 0 with hlam
  have h0Q : (0 : E) ∈ Q := by
    have := hQ.convex (h.mem i) (h.neg_mem i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [smul_neg, add_neg_cancel] at this
  have hp : ∀ j, p j ∈ Q := fun j ↦ by
    by_cases hj : j = i
    · simpa [hpdef, hj] using h0Q
    · simpa [hpdef, hj] using h.neg_mem j
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ by
    by_cases hj : j = i
    · simp only [hlam, hj, ite_true]
      rw [← sub_div]
      exact div_nonneg (by linarith) hci.le
    · simp only [hlam, hj, ite_false, sub_zero]
      exact div_nonneg (hc j).le hci.le
  have hlam_sum : ∑ j, lam j = 1 := by
    simp only [hlam, Finset.sum_sub_distrib, ← Finset.sum_div, hs, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    field_simp
    ring
  have hlam_pt : ∑ j, lam j • p j = v i := by
    have hterm : ∀ j, lam j • p j = (c j / c i) • (-v j) + if j = i then v i else 0 := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp [hlam, hpdef, div_self hci.ne']
      · simp [hlam, hpdef, hj]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have : ∑ j, (c j / c i) • (-v j) = 0 := by
      simp only [div_eq_inv_mul, mul_smul, smul_neg, Finset.sum_neg_distrib, ← Finset.smul_sum, h0,
        smul_zero, neg_zero]
    rw [this, zero_add]
  have hmem : v i ∈ convexHull ℝ (Set.range p) := by
    rw [← hlam_pt]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hlam_nn j) hlam_sum fun j _ ↦
      subset_convexHull ℝ _ ⟨j, rfl⟩
  have hsub : convexHull ℝ (Set.range p) ⊆ Q :=
    convexHull_min (Set.range_subset_iff.2 hp) hQ.convex
  have hext : v i ∈ Set.extremePoints ℝ Q := by
    rw [h.extremePoints_eq]; exact Or.inl ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hmem, hext⟩)
  by_cases hji : j = i
  · simp only [hpdef, hji, ite_true] at hj
    exact h.ne_zero i hj.symm
  · simp only [hpdef, hji, ite_false] at hj
    exact h.ne_neg i j hj.symm

/-- Signed representatives coincide only for the same index and sign. -/
theorem smul_eq_smul_iff (h : IsAntipodalReps Q v) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) {i j : ι} : s • v i = t • v j ↔ i = j ∧ s = t := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp [h.injective.eq_iff]
  · simp only [one_smul, neg_smul]
    exact ⟨fun hh ↦ absurd hh (h.ne_neg i j), fun hh ↦ absurd hh.2 (by norm_num)⟩
  · simp only [one_smul, neg_smul]
    exact ⟨fun hh ↦ absurd hh.symm (h.ne_neg j i), fun hh ↦ absurd hh.2 (by norm_num)⟩
  · simp [h.injective.eq_iff]

/-- Each `s • v i` with `s = ±1` is a vertex of `Q`. -/
theorem smul_mem_extremePoints (h : IsAntipodalReps Q v) {s : ℝ} (hs : s = 1 ∨ s = -1) (i : ι) :
    s • v i ∈ Set.extremePoints ℝ Q := by
  rw [h.extremePoints_eq]
  rcases hs with rfl | rfl
  · exact Or.inl ⟨i, by simp⟩
  · exact Or.inr ⟨i, by simp⟩

/-- Part (3)–(5): a functional with `φ (v i) = s`, `φ (v j) = t` for signs
`s, t = ±1` and `|φ (v k)| < 1` for the other indices exposes the edge `[s • v i, t • v j]`. -/
theorem exists_edge (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) {φ : Module.Dual ℝ E}
    {i j : ι} (hij : i ≠ j) {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hi : φ (v i) = s) (hj : φ (v j) = t) (hk : ∀ k, k ≠ i → k ≠ j → |φ (v k)| < 1) :
    ∃ K : Face Q, K.rank = 2 ∧ (K : Set E) = segment ℝ (s • v i) (t • v j) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have htt : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  refine hQ.exists_face_rank_two_of_lt (h.smul_mem_extremePoints hs i)
    (h.smul_mem_extremePoints ht j) ?_ φ ?_ ?_
  · intro hxy
    exact hij ((h.smul_eq_smul_iff hs ht).1 hxy).1
  · simp [map_smul, hi, hj, hss, htt]
  · intro u hu hux huy
    have hφx : φ (s • v i) = 1 := by simp [map_smul, hi, hss]
    rw [hφx]
    rw [h.extremePoints_eq] at hu
    rcases hu with ⟨k, rfl⟩ | ⟨k, hk'⟩
    · by_cases hki : k = i
      · subst hki
        have : s = -1 := by
          rcases hs with rfl | rfl
          · exact absurd (one_smul ℝ (v k)).symm hux
          · rfl
        rw [hi, this]; norm_num
      by_cases hkj : k = j
      · subst hkj
        have : t = -1 := by
          rcases ht with rfl | rfl
          · exact absurd (one_smul ℝ (v k)).symm huy
          · rfl
        rw [hj, this]; norm_num
      exact (abs_lt.1 (hk k hki hkj)).2
    · have hu' : -v k = u := by rw [hk', neg_neg]
      subst hu'
      by_cases hki : k = i
      · subst hki
        have : s = 1 := by
          rcases hs with rfl | rfl
          · rfl
          · exact absurd (neg_one_smul ℝ (v k)).symm hux
        rw [map_neg, hi, this]; norm_num
      by_cases hkj : k = j
      · subst hkj
        have : t = 1 := by
          rcases ht with rfl | rfl
          · rfl
          · exact absurd (neg_one_smul ℝ (v k)).symm huy
        rw [map_neg, hj, this]; norm_num
      rw [map_neg]
      linarith [(abs_lt.1 (hk k hki hkj)).1]

end IsAntipodalReps

/-! ### Step (7): the count -/

namespace IsAntipodalReps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Set E} {v : Fin 5 → E}

/-- A pair of vertex labels `(i, b), (j, d)` is *canonical* (one orientation of an unordered pair of
the edges considered in (4), (5)): either a mixed pair `(i, +), (j, -)` with `i ≠ j`, or a
same-sign pair with `i < j`. -/
private def Canon (q : (Fin 5 × Bool) × (Fin 5 × Bool)) : Prop :=
  (q.1.2 = true ∧ q.2.2 = false ∧ q.1.1 ≠ q.2.1) ∨ (q.1.2 = q.2.2 ∧ q.1.1 < q.2.1)

/-- A canonical pair is determined by the set of its two labels. -/
private theorem Canon.eq_of_mem {q q' : (Fin 5 × Bool) × (Fin 5 × Bool)} (hq : Canon q)
    (hq' : Canon q') (m1 : q.1 = q'.1 ∨ q.1 = q'.2) (m2 : q.2 = q'.1 ∨ q.2 = q'.2) : q = q' := by
  obtain ⟨⟨i, b⟩, ⟨j, d⟩⟩ := q
  obtain ⟨⟨i', b'⟩, ⟨j', d'⟩⟩ := q'
  simp only [Canon, Prod.mk.injEq, Fin.ext_iff, Fin.lt_def] at *
  cases b <;> cases d <;> cases b' <;> cases d' <;> simp at * <;> omega

/-- A vector `z` with `z i = s`, `z j = t` and all other entries equal to a number `u`; the weighted
sum `∑ c k * z k` is computed when `∑ c k = 1`. -/
private def pairVec (i j : Fin 5) (s t u : ℝ) : Fin 5 → ℝ := fun k ↦
  u + (if k = i then s - u else 0) + if k = j then t - u else 0

private theorem sum_mul_pairVec {c : Fin 5 → ℝ} (hs : ∑ i, c i = 1) (i j : Fin 5) (s t u : ℝ) :
    ∑ k, c k * pairVec i j s t u k = u * (1 - c i - c j) + s * c i + t * c j := by
  simp only [pairVec, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Part (4)–(5): with positive weights `c` of sum `1`, a vertex pair `i ≠ j`
with signs `s, t` such that `|s c i + t c j| < 1 - c i - c j` spans an edge `[s • v i, t • v j]`.
The functional is given by the realization property (3) of the values
`z i = s`, `z j = t`, and `z k = -(s c i + t c j) / (1 - c i - c j)` otherwise. -/
theorem exists_edge_of_weights (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    {c : Fin 5 → ℝ} (hc : ∑ i, c i = 1)
    (hreal : ∀ z : Fin 5 → ℝ, ∑ i, c i * z i = 0 → ∃ φ : Module.Dual ℝ E, ∀ i, φ (v i) = z i)
    {i j : Fin 5} (hij : i ≠ j) {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hb : |s * c i + t * c j| < 1 - c i - c j) :
    ∃ K : Face Q, K.rank = 2 ∧ (K : Set E) = segment ℝ (s • v i) (t • v j) := by
  have hd : 0 < 1 - c i - c j := lt_of_le_of_lt (abs_nonneg _) hb
  set u : ℝ := -(s * c i + t * c j) / (1 - c i - c j) with hu
  have hsum : ∑ k, c k * pairVec i j s t u k = 0 := by
    rw [sum_mul_pairVec hc, hu]
    field_simp
    ring
  obtain ⟨φ, hφ⟩ := hreal _ hsum
  have hu1 : |u| < 1 := by
    rw [hu, abs_div, abs_neg, abs_of_pos hd, div_lt_one hd]
    exact hb
  refine h.exists_edge hQ (φ := φ) hij hs ht ?_ ?_ fun k hki hkj ↦ ?_
  · rw [hφ]; simp [pairVec, hij]
  · rw [hφ]; simp [pairVec, hij.symm]
  · rw [hφ]; simpa [pairVec, hki, hkj] using hu1

/-- Part (7): from positive weights `c i < 1/2` of sum `1` and the
realization property (3), the polytope has at least `20 + 2 · 6 = 32` edges. The edges are the
segments `[w i, -w j]` (`i ≠ j`) and `[w i, w j]`, `[-w i, -w j]` for light pairs `i < j`. -/
theorem thirty_two_le_natCard_edges_of_weights (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    {c : Fin 5 → ℝ} (hpos : ∀ i, 0 < c i) (hc : ∑ i, c i = 1) (hlt : ∀ i, c i < 1 / 2)
    (hreal : ∀ z : Fin 5 → ℝ, ∑ i, c i * z i = 0 → ∃ φ : Module.Dual ℝ E, ∀ i, φ (v i) = z i) :
    32 ≤ Nat.card {K : Face Q // K.rank = 2} := by
  classical
  have := hQ.finite_face
  set sg : Bool → ℝ := fun b ↦ if b then 1 else -1 with hsgdef
  have hsg : ∀ b, sg b = 1 ∨ sg b = -1 := fun b ↦ by cases b <;> simp [hsgdef]
  set pt : Fin 5 × Bool → E := fun a ↦ sg a.2 • v a.1 with hptdef
  have hpt : ∀ a a', pt a = pt a' ↔ a = a' := by
    rintro ⟨i, b⟩ ⟨j, d⟩
    simp only [hptdef]
    rw [h.smul_eq_smul_iff (hsg b) (hsg d)]
    cases b <;> cases d <;> norm_num [hsgdef, Prod.ext_iff]
  have hptext : ∀ a, pt a ∈ Set.extremePoints ℝ Q := fun a ↦
    h.smul_mem_extremePoints (hsg a.2) a.1
  set L : Finset (Fin 5 × Fin 5) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ c p.1 + c p.2 < 1 / 2 with hL
  set I1 : Finset ((Fin 5 × Bool) × (Fin 5 × Bool)) :=
    (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 ≠ p.2).image
      fun p ↦ ((p.1, true), (p.2, false)) with hI1
  set I2 : Finset ((Fin 5 × Bool) × (Fin 5 × Bool)) :=
    (L ×ˢ (Finset.univ : Finset Bool)).image fun x ↦ ((x.1.1, x.2), (x.1.2, x.2)) with hI2
  have hex : ∀ q ∈ I1 ∪ I2, ∃ K : Face Q, K.rank = 2 ∧ (K : Set E) = segment ℝ (pt q.1) (pt q.2)
    := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      refine h.exists_edge_of_weights hQ hc hreal (Finset.mem_filter.1 hp).2 (hsg true) (hsg
        false) ?_
      rw [abs_lt]
      constructor <;> simp [hsgdef] <;> linarith [hlt p.1, hlt p.2]
    · obtain ⟨⟨p, b⟩, hp, rfl⟩ := Finset.mem_image.1 hq
      have hp' := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
      refine h.exists_edge_of_weights hQ hc hreal hp'.1.ne (hsg b) (hsg b) ?_
      rw [abs_lt]
      cases b <;> constructor <;> simp [hsgdef] <;> linarith [hpos p.1, hpos p.2, hp'.2]
  have : Nonempty (Face Q) := ⟨⟨∅, IsFaceOf.empty⟩⟩
  choose! K hKrank hKseg using hex
  have hcanon : ∀ q ∈ I1 ∪ I2, Canon q := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact Or.inl ⟨rfl, rfl, (Finset.mem_filter.1 hp).2⟩
    · obtain ⟨⟨p, b⟩, hp, rfl⟩ := Finset.mem_image.1 hq
      exact Or.inr ⟨rfl, (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2.1⟩
  have hinj : Function.Injective fun q : (I1 ∪ I2 : Finset _) ↦
      (⟨K q, hKrank q q.property⟩ : {K : Face Q // K.rank = 2}) := by
    intro q q' hF
    have hKK : K q = K q' := congrArg Subtype.val hF
    have hseg : segment ℝ (pt q.val.1) (pt q.val.2) = segment ℝ (pt q'.val.1) (pt q'.val.2) := by
      rw [← hKseg q q.property, ← hKseg q' q'.property, hKK]
    have m1 := hQ.mem_pair_of_segment_eq (hptext _) (hptext _) hseg
    have m2 : pt q.val.2 ∈ ({pt q'.val.1, pt q'.val.2} : Set E) :=
      hQ.mem_pair_of_segment_eq (hptext q.val.2) (hptext q.val.1) (by rw [segment_symm, hseg])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hpt] at m1 m2
    exact Subtype.ext (Canon.eq_of_mem (hcanon _ q.property) (hcanon _ q'.property) m1 m2)
  have hI1card : I1.card = 20 := by
    rw [hI1, Finset.card_image_of_injective _ (fun p p' hpp' ↦ by simpa [Prod.ext_iff] using hpp')]
    decide
  have hI2card : I2.card = 2 * L.card := by
    rw [hI2, Finset.card_image_of_injective, Finset.card_product, Finset.card_univ,
      Fintype.card_bool, mul_comm]
    rintro ⟨⟨a, a'⟩, b⟩ ⟨⟨e, e'⟩, d⟩ hxx'
    simp only [Prod.mk.injEq] at hxx' ⊢
    tauto
  have hdisj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq1
    obtain ⟨⟨p', b⟩, -, hq⟩ := Finset.mem_image.1 hq2
    simp only [Prod.mk.injEq] at hq
    obtain ⟨⟨-, hb1⟩, ⟨-, hb2⟩⟩ := hq
    exact absurd (hb1.symm.trans hb2) (by decide)
  have hL6 : 6 ≤ L.card := six_le_card_filter_add_lt_half hpos hc
  have hcardI : (I1 ∪ I2).card = 20 + 2 * L.card := by
    rw [Finset.card_union_of_disjoint hdisj, hI1card, hI2card]
  calc 32 ≤ (I1 ∪ I2).card := by omega
    _ = Nat.card (I1 ∪ I2 : Finset _) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ _ := Nat.card_le_card_of_injective _ hinj

end IsAntipodalReps

/-! ### Step (1): normalization, and the main theorem -/

namespace IsAntipodalReps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Set E}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → E}

/-- Part (1): representatives `v : ι → E` spanning a space of dimension
`|ι| - 1` with `J_v = ∅` have a dependency `a` with `a i ≠ 0` for all `i` spanning the dependency
space. -/
theorem exists_dep_ne_zero (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hfull : FullDim Q)
    (hd : finrank ℝ E + 1 = Fintype.card ι) (hJ : CubeSection.coordSet v = ∅) :
    ∃ a : ι → ℝ, (∀ i, a i ≠ 0) ∧ ∑ i, a i • v i = 0 ∧
      ∀ l ∈ CubeSection.depSpace v, ∃ r : ℝ, l = r • a := by
  have hdim := CubeSection.finrank_depSpace_add (h.span_eq_top hQ hfull)
  obtain ⟨a, ha0, hmul⟩ := finrank_eq_one_iff'.1 (show finrank ℝ (CubeSection.depSpace v) = 1 by
    omega)
  have hl : ∀ l ∈ CubeSection.depSpace v, ∃ r : ℝ, l = r • (a : ι → ℝ) := fun l hl ↦ by
    obtain ⟨r, hr⟩ := hmul ⟨l, hl⟩
    exact ⟨r, (congrArg Subtype.val hr).symm⟩
  refine ⟨a, fun i hi ↦ ?_, a.property, hl⟩
  have : i ∈ CubeSection.coordSet v := by
    rw [CubeSection.mem_coordSet_iff_forall_depSpace]
    intro l hl'
    obtain ⟨r, rfl⟩ := hl l hl'
    simp [hi]
  rw [hJ] at this
  exact this

/-- Part (1)–(3), for any finite index type: if the representatives
`v : ι → E` span a space of dimension `|ι| - 1` and `J_v = ∅`, there are signs `ε i = ±1` and
weights `c i = |a i| / ∑ j |a j|` (`a` the dependency) with `0 < c i < 1/2` and `∑ c i = 1`, such
that every `z` with `∑ c i * z i = 0` is realized by a functional on the representatives
`ε i • v i`. -/
theorem exists_sign_weights (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hfull : FullDim Q)
    (hd : finrank ℝ E + 1 = Fintype.card ι) (hJ : CubeSection.coordSet v = ∅) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, c i < 1 / 2) ∧
      ∀ z : ι → ℝ, ∑ i, c i * z i = 0 → ∃ φ : Module.Dual ℝ E, ∀ i, φ (ε i • v i) = z i := by
  obtain ⟨a, ha0, hasum, hmul⟩ := h.exists_dep_ne_zero hQ hfull hd hJ
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set ε : ι → ℝ := fun i ↦ if 0 < a i then 1 else -1 with hε
  have hε1 : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by by_cases hi : 0 < a i <;> simp [hε, hi]
  have hεa : ∀ i, |a i| * ε i = a i := fun i ↦ by
    by_cases hi : 0 < a i
    · simp [hε, hi, abs_of_pos hi]
    · simp [hε, hi, abs_of_neg (lt_of_le_of_ne (not_lt.1 hi) (ha0 i))]
  have hεε : ∀ i, ε i * ε i = 1 := fun i ↦ by rcases hε1 i with h1 | h1 <;> simp [h1]
  have hw := h.signFlip hε1
  set S : ℝ := ∑ j, |a j| with hS
  have hSpos : 0 < S := Finset.sum_pos (fun j _ ↦ abs_pos.2 (ha0 j)) Finset.univ_nonempty
  set c : ι → ℝ := fun i ↦ |a i| / S with hc
  have hpos : ∀ i, 0 < c i := fun i ↦ div_pos (abs_pos.2 (ha0 i)) hSpos
  have hcs : ∑ i, c i = 1 := by
    simp only [hc, ← Finset.sum_div]
    exact div_self hSpos.ne'
  have hcw : ∑ i, c i • (ε i • v i) = 0 := by
    have hterm : ∀ i, c i • (ε i • v i) = S⁻¹ • (a i • v i) := fun i ↦ by
      rw [smul_smul, smul_smul, hc]
      congr 1
      change |a i| / S * ε i = S⁻¹ * a i
      rw [div_eq_inv_mul, mul_assoc, hεa]
    simp only [hterm, ← Finset.smul_sum, hasum, smul_zero]
  refine ⟨ε, hε1, c, hpos, hcs, fun i ↦ hw.lt_half_of_sum_smul_eq_zero hQ hpos hcs hcw i, ?_⟩
  intro z hz
  have hmem : (fun i ↦ ε i * z i) ∈ CubeSection.rowSpace v := by
    rw [CubeSection.mem_rowSpace_iff]
    intro l hl
    obtain ⟨r, rfl⟩ := hmul l hl
    have hsum : ∑ i, a i * (ε i * z i) = S * ∑ i, c i * z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i ↦ fun _ ↦ ?_
      have hai : a i * ε i = |a i| :=
        calc a i * ε i = (|a i| * ε i) * ε i := by rw [hεa]
          _ = |a i| := by rw [mul_assoc, hεε, mul_one]
      rw [← mul_assoc, hai, hc]
      field_simp
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hsum, hz, mul_zero, mul_zero]
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨φ, fun i ↦ ?_⟩
  rw [map_smul, smul_eq_mul, show φ (v i) = ε i * z i from congrFun hφ i, ← mul_assoc, hεε, one_mul]

/-- The one dependence edges lemma: a full-dimensional polytope `Q` in a `4`-dimensional space with
antipodal representatives `v₁, …, v₅` whose dependency has full support (`J_v = ∅`) has at least
`32` edges. -/
theorem thirty_two_le_natCard_edges {v : Fin 5 → E} (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hfull : FullDim Q) (h4 : finrank ℝ E = 4)
    (hJ : CubeSection.coordSet v = ∅) : 32 ≤ Nat.card {K : Face Q // K.rank = 2} := by
  obtain ⟨ε, hε1, c, hpos, hcs, hlt, hreal⟩ :=
    h.exists_sign_weights hQ hfull (by rw [h4, Fintype.card_fin]) hJ
  exact (h.signFlip hε1).thirty_two_le_natCard_edges_of_weights hQ hpos hcs hlt hreal

end IsAntipodalReps

end KalaiD5
