/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.CoreDegree
public import Mathlib.Analysis.Convex.Jensen

/-!
Lemma 4.1 (Layers).

(a) is proved here: a point of a layer has a farther point in the previous layer, from
any given point `q`; hence both ends of a pair at a top-`j` distance lie in `B_j`.
(b): the degree bound `coreDeg_lt` is proved in `RareDistances.CoreDegree`; the edge count
`card_pairsAt_le` is deduced from it here. (c) is proved in `RareDistances.ChainCover` and
restated in `RareDistances.Chains`.
-/

@[expose] public section

open Finset

namespace RareDistances

/-! ### Basic facts about layers -/

@[simp] theorem rest_zero (A : Finset ℂ) : rest A 0 = A := rfl

open scoped Classical in
theorem rest_succ (A : Finset ℂ) (i : ℕ) :
    rest A (i + 1) = rest A i \ hullVertices (rest A i) := rfl

@[simp] theorem layer_zero (A : Finset ℂ) : layer A 0 = ∅ := rfl

open scoped Classical in
theorem layer_succ (A : Finset ℂ) (i : ℕ) : layer A (i + 1) = hullVertices (rest A i) := rfl

open scoped Classical in
theorem hullVertices_subset (S : Finset ℂ) : hullVertices S ⊆ S := filter_subset _ _

open scoped Classical in
theorem rest_anti (A : Finset ℂ) {i j : ℕ} (h : i ≤ j) : rest A j ⊆ rest A i := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact (rest_succ A _ ▸ sdiff_subset).trans ih

open scoped Classical in
theorem rest_subset (A : Finset ℂ) (i : ℕ) : rest A i ⊆ A := rest_anti A (Nat.zero_le i)

open scoped Classical in
theorem layer_subset (A : Finset ℂ) (i : ℕ) : layer A i ⊆ A := by
  cases i with
  | zero => simp
  | succ i => exact (hullVertices_subset _).trans (rest_subset A i)

open scoped Classical in
theorem outer_subset (A : Finset ℂ) (i : ℕ) : outer A i ⊆ A := sdiff_subset

open scoped Classical in
theorem outer_mono (A : Finset ℂ) {i j : ℕ} (h : i ≤ j) : outer A i ⊆ outer A j :=
  sdiff_subset_sdiff (Subset.refl _) (rest_anti A h)

open scoped Classical in
theorem mem_outer {A : Finset ℂ} {i : ℕ} {p : ℂ} : p ∈ outer A i ↔ p ∈ A ∧ p ∉ rest A i :=
  mem_sdiff

open scoped Classical in
/-- The outer points are exactly the hull vertices peeled at earlier layers. -/
theorem mem_outer_iff_layer (A : Finset ℂ) (j : ℕ) (p : ℂ) :
    p ∈ outer A j ↔ ∃ l < j, p ∈ hullVertices (rest A l) := by
  induction j with
  | zero => simp [outer]
  | succ j ih =>
    constructor
    · intro hp
      obtain ⟨hpA, hpr⟩ := mem_outer.1 hp
      by_cases h : p ∈ rest A j
      · refine ⟨j, Nat.lt_succ_self j, ?_⟩
        by_contra hv
        exact hpr (by rw [rest_succ]; exact mem_sdiff.2 ⟨h, hv⟩)
      · obtain ⟨l, hl, hpl⟩ := ih.1 (mem_outer.2 ⟨hpA, h⟩)
        exact ⟨l, Nat.lt_succ_of_lt hl, hpl⟩
    · rintro ⟨l, hl, hpl⟩
      have hpl' : p ∈ rest A l := hullVertices_subset _ hpl
      refine mem_outer.2 ⟨rest_subset A l hpl', fun hcon => ?_⟩
      have : p ∈ rest A (l + 1) := rest_anti A (Nat.succ_le_of_lt hl) hcon
      rw [rest_succ] at this
      exact (mem_sdiff.1 this).2 hpl

/-! ### Lemma 4.1(a) -/

open scoped Classical in
/-- A point of the convex hull of `T` that is not in `T` is strictly closer to any given
point `q` than some point of `T` (strict convexity of `z ↦ |z - q|²`). -/
theorem exists_dist_lt_of_mem_convexHull {T : Set ℂ} {z : ℂ} (hz : z ∈ convexHull ℝ T)
    (hzT : z ∉ T) (q : ℂ) : ∃ t ∈ T, dist z q < dist t q := by
  have hconv : ConvexOn ℝ (convexHull ℝ T) fun x : ℂ => inner ℝ (x - z) (z - q) := by
    refine ⟨convex_convexHull ℝ T, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    have : a • x + b • y - z = a • (x - z) + b • (y - z) := by
      rw [smul_sub, smul_sub]
      have : z = a • z + b • z := by rw [← add_smul, hab, one_smul]
      nth_rewrite 1 [this]
      abel
    simp only [this, inner_add_left, real_inner_smul_left, smul_eq_mul]
  obtain ⟨t, ht, hge⟩ := hconv.exists_ge_of_mem_convexHull (subset_convexHull ℝ T) hz
  refine ⟨t, ht, ?_⟩
  have htz : t ≠ z := fun h => hzT (h ▸ ht)
  have hpos : 0 < ‖t - z‖ := norm_pos_iff.2 (sub_ne_zero.2 htz)
  have h0 : (0 : ℝ) ≤ inner ℝ (t - z) (z - q) := by simpa using hge
  have key : ‖t - q‖ ^ 2 = ‖t - z‖ ^ 2 + 2 * inner ℝ (t - z) (z - q) + ‖z - q‖ ^ 2 := by
    rw [← norm_add_sq_real]
    congr 2
    abel
  rw [dist_eq_norm, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  nlinarith [pow_pos hpos 2]

open scoped Classical in
/-- If `p ∈ S` is not a vertex of the convex hull of `S`, some vertex is farther from `q`. -/
theorem exists_farther_hullVertex {S : Finset ℂ} {p : ℂ} (hp : p ∈ S)
    (hpv : p ∉ hullVertices S) (q : ℂ) : ∃ p' ∈ hullVertices S, dist p q < dist p' q := by
  have hpc : p ∈ convexHull ℝ (↑(S.erase p) : Set ℂ) := by
    by_contra h
    exact hpv (mem_filter.2 ⟨hp, h⟩)
  obtain ⟨t, ht, hlt⟩ := exists_dist_lt_of_mem_convexHull hpc (by simp) q
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun s => dist s q) ⟨p, hp⟩
  refine ⟨m, mem_filter.2 ⟨hm, fun hmc => ?_⟩,
    lt_of_lt_of_le hlt (hmax t (mem_of_mem_erase (mem_coe.1 ht)))⟩
  obtain ⟨t', ht', hlt'⟩ := exists_dist_lt_of_mem_convexHull hmc (by simp) q
  exact absurd (hmax t' (mem_of_mem_erase (mem_coe.1 ht'))) (not_le.2 hlt')

open scoped Classical in
/-- **Lemma 4.1(a).** For `p ∈ L_i`, `i ≥ 2`, and any `q`, some `p' ∈ L_{i-1}` is farther
from `q` than `p` is. -/
theorem layer_farther (A : Finset ℂ) (i : ℕ) {p : ℂ} (hp : p ∈ layer A (i + 2)) (q : ℂ) :
    ∃ p' ∈ layer A (i + 1), dist p q < dist p' q := by
  have h1 : p ∈ rest A i \ hullVertices (rest A i) := hullVertices_subset _ hp
  exact exists_farther_hullVertex (mem_sdiff.1 h1).1 (mem_sdiff.1 h1).2 q

open scoped Classical in
/-- A point that survives `i` rounds of peeling has `i` distinct larger distances from `q`,
each realised by a point of `A`. -/
theorem exists_larger_dists (A : Finset ℂ) (q : ℂ) : ∀ (i : ℕ) (p : ℂ), p ∈ rest A i →
    ∃ T : Finset ℝ, #T = i ∧ ∀ δ ∈ T, dist p q < δ ∧ ∃ p' ∈ A, dist p' q = δ := by
  intro i
  induction i with
  | zero => intro p _; exact ⟨∅, rfl, by simp⟩
  | succ i ih =>
    intro p hp
    have hp' := mem_sdiff.1 (show p ∈ rest A i \ hullVertices (rest A i) from hp)
    obtain ⟨p', hp'v, hlt⟩ := exists_farther_hullVertex hp'.1 hp'.2 q
    have hp'r : p' ∈ rest A i := hullVertices_subset _ hp'v
    obtain ⟨T, hT, hTp⟩ := ih p' hp'r
    refine ⟨insert (dist p' q) T, ?_, ?_⟩
    · rw [card_insert_of_notMem, hT]
      intro hmem
      exact lt_irrefl _ (hTp _ hmem).1
    · intro δ hδ
      rcases mem_insert.1 hδ with rfl | hδ
      · exact ⟨hlt, p', rest_subset A i hp'r, rfl⟩
      · exact ⟨hlt.trans (hTp δ hδ).1, (hTp δ hδ).2⟩

open scoped Classical in
theorem not_mem_rest_of_rank_lt {A : Finset ℂ} {j : ℕ} {p q : ℂ} (hq : q ∈ A)
    (h : rank A (dist p q) < j) : p ∉ rest A j := by
  intro hp
  obtain ⟨T, hT, hTp⟩ := exists_larger_dists A q j p hp
  have hsub : T ⊆ (distSet A).filter fun δ => dist p q < δ := by
    intro δ hδ
    obtain ⟨hlt, p', hp', rfl⟩ := hTp δ hδ
    refine mem_filter.2 ⟨mem_distSet.2 ⟨p', hp', q, hq, ?_, rfl⟩, hlt⟩
    rintro rfl
    rw [dist_self] at hlt
    exact absurd dist_nonneg (not_le.2 hlt)
  have := card_le_card hsub
  unfold rank at h
  omega

open scoped Classical in
/-- **Lemma 4.1(a), consequence.** If `|p - q|` is a top-`j` length (`q ∈ A`), then
`p ∈ B_j`: the edges of `G_j` lie within `B_j`. -/
theorem mem_outer_of_rank_lt {A : Finset ℂ} {j : ℕ} {p q : ℂ} (hp : p ∈ A) (hq : q ∈ A)
    (h : rank A (dist p q) < j) : p ∈ outer A j :=
  mem_outer.2 ⟨hp, not_mem_rest_of_rank_lt hq h⟩

/-! ### Lemma 4.1(b) -/

open scoped Classical in
/-- **Lemma 4.1(b), second part.** A top-`j` length is realised by at most `(4 j + 1) n`
unordered pairs. -/
theorem card_pairsAt_le (A : Finset ℂ) {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j) :
    #(pairsAt A d) ≤ 2 * ((4 * j + 1) * #A) := by
  have hd0 : d ≠ 0 := (pos_of_mem_distSet (topSet_subset A j hd)).ne'
  have h1 := card_pairsAt_add_le A d A (Subset.refl _)
  have h2 : #(pairsAt (core A d) d) ≤ #(core A d) * (8 * j) := by
    rw [card_pairsAt_eq_sum hd0, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v hv => (coreDeg_lt A hd hv).le
  have h3 : #(core A d) * (8 * j) ≤ #A * (8 * j) :=
    Nat.mul_le_mul_right _ (card_le_card (core_subset A d))
  have h4 : 2 * ((4 * j + 1) * #A) = #A * (8 * j) + 2 * #A := by ring
  omega

end RareDistances
