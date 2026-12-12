/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic.LinearCombination

/-!
Section 2, "Two counting facts":

* `two_mul_card_distSet_lt`: `#D < n/2 + R(A)` — inequality (1);
* `card_le_two_mul_card_distSet_sq`: a plane set with `t` distances has at most
  `2 t² + 2` points.

Also the basic API for `pairsAt`, `distSet`, `rank` and `topSet`.
-/

@[expose] public section

open Finset

namespace RareDistances

section Metric

variable {α : Type*} [MetricSpace α]

open scoped Classical in
theorem mem_pairsAt {A : Finset α} {d : ℝ} {e : α × α} :
    e ∈ pairsAt A d ↔ e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ e.2 ∧ dist e.1 e.2 = d := by
  simp [pairsAt, mem_offDiag, and_assoc]

open scoped Classical in
theorem mem_distSet {A : Finset α} {d : ℝ} :
    d ∈ distSet A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = d := by
  simp only [distSet, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
    exact ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩

open scoped Classical in
theorem pos_of_mem_distSet {A : Finset α} {d : ℝ} (h : d ∈ distSet A) : 0 < d := by
  obtain ⟨x, -, y, -, hxy, rfl⟩ := mem_distSet.1 h
  exact dist_pos.2 hxy

open scoped Classical in
theorem rareSet_subset (A : Finset α) : rareSet A ⊆ distSet A := filter_subset _ _

open scoped Classical in
theorem mem_rareSet {A : Finset α} {d : ℝ} : d ∈ rareSet A ↔ IsRare A d := mem_filter

open scoped Classical in
theorem topSet_subset (A : Finset α) (j : ℕ) : topSet A j ⊆ distSet A := filter_subset _ _

open scoped Classical in
theorem mem_topSet {A : Finset α} {j : ℕ} {d : ℝ} :
    d ∈ topSet A j ↔ d ∈ distSet A ∧ rank A d < j := mem_filter

open scoped Classical in
theorem topSet_mono (A : Finset α) {i j : ℕ} (h : i ≤ j) : topSet A i ⊆ topSet A j :=
  fun _ hd => mem_topSet.2 ⟨(mem_topSet.1 hd).1, (mem_topSet.1 hd).2.trans_le h⟩

open scoped Classical in
/-- Every ordered pair of distinct points is counted at exactly one distance. -/
theorem sum_card_pairsAt (A : Finset α) :
    ∑ d ∈ distSet A, #(pairsAt A d) = #A * #A - #A := by
  rw [← offDiag_card]
  exact (card_eq_sum_card_fiberwise fun e he => mem_image_of_mem _ he).symm

open scoped Classical in
/-- **Inequality (1).** Each rich distance uses more than `n` of the `n (n - 1) / 2` pairs,
so there are fewer than `n / 2` rich distances: `#D < n / 2 + R(A)`. -/
theorem two_mul_card_distSet_lt {A : Finset α} (hA : A.Nonempty) :
    2 * #(distSet A) < #A + 2 * rareCount A := by
  have hn0 : 0 < #A := card_pos.2 hA
  set rich := (distSet A).filter fun d => ¬ #(pairsAt A d) ≤ 2 * #A with hrich
  have hsplit : #(rareSet A) + #rich = #(distSet A) :=
    card_filter_add_card_filter_not _
  have hsum : #rich * (2 * #A + 1) ≤ #A * #A - #A := by
    calc #rich * (2 * #A + 1) = ∑ _d ∈ rich, (2 * #A + 1) := by simp
      _ ≤ ∑ d ∈ rich, #(pairsAt A d) := sum_le_sum fun d hd => by
          have := (mem_filter.1 hd).2
          omega
      _ ≤ ∑ d ∈ distSet A, #(pairsAt A d) :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = #A * #A - #A := sum_card_pairsAt A
  have hlt : 2 * #rich < #A := by
    by_contra hcon
    rw [not_lt] at hcon
    have h2 : #A * #A - #A ≤ #A * #A := Nat.sub_le _ _
    nlinarith
  unfold rareCount
  omega

/-! ### Ranks and top lengths -/

open scoped Classical in
theorem rank_lt_rank {A : Finset α} {d d' : ℝ} (hd' : d' ∈ distSet A) (h : d < d') :
    rank A d' < rank A d := by
  unfold rank
  refine card_lt_card ⟨fun δ hδ => ?_, fun hsub => ?_⟩
  · exact mem_filter.2 ⟨(mem_filter.1 hδ).1, h.trans (mem_filter.1 hδ).2⟩
  · exact lt_irrefl _ (mem_filter.1 (hsub (mem_filter.2 ⟨hd', h⟩))).2

open scoped Classical in
theorem rank_injOn (A : Finset α) : Set.InjOn (rank A) (distSet A) := by
  intro d hd d' hd' h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd h (ne_of_gt (rank_lt_rank hd' hlt))
  · exact absurd h (ne_of_lt (rank_lt_rank hd hlt))

open scoped Classical in
theorem rank_lt_card {A : Finset α} {d : ℝ} (hd : d ∈ distSet A) : rank A d < #(distSet A) := by
  unfold rank
  refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
  exact lt_irrefl _ (mem_filter.1 (hsub hd)).2

open scoped Classical in
/-- The ranks of the distances of `A` are exactly `0, 1, …, #D - 1`. -/
theorem image_rank (A : Finset α) : (distSet A).image (rank A) = range #(distSet A) := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hk
    exact mem_range.2 (rank_lt_card hd)
  · rw [card_range, card_image_of_injOn (rank_injOn A)]

open scoped Classical in
/-- There are exactly `j` top-`j` lengths, as long as `A` has at least `j` distances. -/
theorem card_topSet (A : Finset α) (j : ℕ) : #(topSet A j) = min j #(distSet A) := by
  have himg : (topSet A j).image (rank A) = (range #(distSet A)).filter (· < j) := by
    rw [← image_rank, filter_image]
    rfl
  have hinj : Set.InjOn (rank A) (topSet A j) :=
    (rank_injOn A).mono (coe_subset.2 (topSet_subset A j))
  rw [← card_image_of_injOn hinj, himg]
  have : (range #(distSet A)).filter (· < j) = range (min j #(distSet A)) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [this, card_range]

open scoped Classical in
/-- At least `j - R(A)` of the `j` largest distances are rich. -/
theorem card_rich_topSet {A : Finset α} {j K : ℕ} (hj : j ≤ #(distSet A))
    (hK : rareCount A ≤ K) : j ≤ #((topSet A j).filter fun d => IsRich A d) + K := by
  have h1 : #((topSet A j).filter fun d => IsRich A d) +
      #((topSet A j).filter fun d => ¬ IsRich A d) = #(topSet A j) :=
    card_filter_add_card_filter_not _
  have h2 : #((topSet A j).filter fun d => ¬ IsRich A d) ≤ rareCount A := by
    refine card_le_card fun d hd => ?_
    have hd' := mem_filter.1 hd
    exact mem_filter.2 ⟨topSet_subset A j hd'.1,
      not_lt.1 (show ¬ 2 * #A < #(pairsAt A d) from hd'.2)⟩
  rw [card_topSet, min_eq_left hj] at h1
  omega

/-! ### The 2-core -/

open scoped Classical in
theorem core_subset (A : Finset α) (d : ℝ) : core A d ⊆ A := filter_subset _ _

open scoped Classical in
theorem exists_neighbor_of_mem_core {A : Finset α} {d : ℝ} {v : α} (hv : v ∈ core A d) :
    ∃ w ∈ A, dist v w = d := by
  obtain ⟨S, hS, hvS, hdeg⟩ := (mem_filter.1 hv).2
  have h2 := hdeg v hvS
  obtain ⟨w, hw⟩ := card_pos.1 (show 0 < #(S.filter fun w => dist v w = d) by omega)
  exact ⟨w, hS (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩

/-! ### Invariance under isometries -/

section Map

variable {β : Type*} [MetricSpace β]

open scoped Classical in
theorem distSet_map (f : α ↪ β) (hf : ∀ x y, dist (f x) (f y) = dist x y) (A : Finset α) :
    distSet (A.map f) = distSet A := by
  ext d
  simp only [mem_distSet, mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩
    exact ⟨x, hx, y, hy, fun h => hne (h ▸ rfl), (hf x y) ▸ hd⟩
  · rintro ⟨x, hx, y, hy, hne, hd⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, fun h => hne (f.injective h), (hf x y).trans hd⟩

open scoped Classical in
theorem card_pairsAt_map (f : α ↪ β) (hf : ∀ x y, dist (f x) (f y) = dist x y)
    (A : Finset α) (d : ℝ) : #(pairsAt (A.map f) d) = #(pairsAt A d) := by
  have : pairsAt (A.map f) d = (pairsAt A d).map (f.prodMap f) := by
    ext e
    simp only [mem_pairsAt, mem_map, Function.Embedding.coe_prodMap, Prod.exists, Prod.map_apply]
    constructor
    · rintro ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, hne, hd⟩
      refine ⟨x, y, ⟨hx, hy, fun h => hne (by rw [← hx', ← hy', h]), ?_⟩, Prod.ext hx' hy'⟩
      rw [← hf x y, hx', hy']
      exact hd
    · rintro ⟨x, y, ⟨hx, hy, hne, hd⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h => hne (f.injective h), (hf x y).trans hd⟩
  rw [this, card_map]

open scoped Classical in
/-- The number of rare distances is invariant under isometric embeddings. -/
theorem rareCount_map (f : α ↪ β) (hf : ∀ x y, dist (f x) (f y) = dist x y) (A : Finset α) :
    rareCount (A.map f) = rareCount A := by
  unfold rareCount rareSet
  rw [distSet_map f hf]
  congr 1
  refine filter_congr fun d _ => ?_
  rw [card_pairsAt_map f hf, card_map]

open scoped Classical in
/-- The main statement transfers along an isometric bijection. -/
theorem RareDistancesDiverge.of_isometryEquiv (e : α ≃ᵢ β) (h : RareDistancesDiverge α) :
    RareDistancesDiverge β := by
  intro K
  obtain ⟨n₀, hn₀⟩ := h K
  refine ⟨n₀, fun B hB => ?_⟩
  have h1 := hn₀ (B.map e.symm.toEquiv.toEmbedding) (by rwa [card_map])
  rwa [rareCount_map _ (fun x y => e.symm.dist_eq x y)] at h1

end Map

end Metric

/-! ### Two circles meet at most twice -/

open scoped Classical in
theorem dist_sq_eq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

open scoped Classical in
private theorem coord_eq {c d x y x' y' : ℝ} (hcd : c ^ 2 + d ^ 2 ≠ 0)
    (hL : c * x + d * y = c * x' + d * y') (hq : c * y - d * x = c * y' - d * x') :
    x = x' ∧ y = y' := by
  have hx : (c ^ 2 + d ^ 2) * (x - x') = 0 := by linear_combination c * hL - d * hq
  have hy : (c ^ 2 + d ^ 2) * (y - y') = 0 := by linear_combination d * hL + c * hq
  exact ⟨by linarith [(mul_eq_zero.1 hx).resolve_left hcd],
    by linarith [(mul_eq_zero.1 hy).resolve_left hcd]⟩

open scoped Classical in
/-- Three points at the same distances from two distinct centres are not distinct:
two circles with distinct centres meet in at most two points. -/
theorem eq_or_eq_or_eq_of_dist_eq {a b z₁ z₂ z₃ : ℂ} (hab : a ≠ b)
    (h12a : dist z₁ a = dist z₂ a) (h13a : dist z₁ a = dist z₃ a)
    (h12b : dist z₁ b = dist z₂ b) (h13b : dist z₁ b = dist z₃ b) :
    z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃ := by
  have e12a := congrArg (· ^ 2) h12a
  have e13a := congrArg (· ^ 2) h13a
  have e12b := congrArg (· ^ 2) h12b
  have e13b := congrArg (· ^ 2) h13b
  simp only [dist_sq_eq] at e12a e13a e12b e13b
  set c := b.re - a.re with hc
  set d := b.im - a.im with hd
  have hcd : c ^ 2 + d ^ 2 ≠ 0 := by
    intro h0
    obtain ⟨hc0, hd0⟩ := sq_add_sq_eq_zero.mp h0
    exact hab (Complex.ext (sub_eq_zero.mp (hc ▸ hc0)).symm
      (sub_eq_zero.mp (hd ▸ hd0)).symm)
  -- coordinates relative to `a`
  set x₁ := z₁.re - a.re with hx₁
  set y₁ := z₁.im - a.im with hy₁
  set x₂ := z₂.re - a.re with hx₂
  set y₂ := z₂.im - a.im with hy₂
  set x₃ := z₃.re - a.re with hx₃
  set y₃ := z₃.im - a.im with hy₃
  have f12b : (x₁ - c) ^ 2 + (y₁ - d) ^ 2 = (x₂ - c) ^ 2 + (y₂ - d) ^ 2 := by
    have : z₁.re - b.re = x₁ - c ∧ z₁.im - b.im = y₁ - d ∧
        z₂.re - b.re = x₂ - c ∧ z₂.im - b.im = y₂ - d := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hx₁, hy₁, hx₂, hy₂, hc, hd] <;> ring
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2] at e12b
    exact e12b
  have f13b : (x₁ - c) ^ 2 + (y₁ - d) ^ 2 = (x₃ - c) ^ 2 + (y₃ - d) ^ 2 := by
    have : z₁.re - b.re = x₁ - c ∧ z₁.im - b.im = y₁ - d ∧
        z₃.re - b.re = x₃ - c ∧ z₃.im - b.im = y₃ - d := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hx₁, hy₁, hx₃, hy₃, hc, hd] <;> ring
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2] at e13b
    exact e13b
  -- the radical line
  have L12 : c * x₁ + d * y₁ = c * x₂ + d * y₂ := by linear_combination (e12a - f12b) / 2
  have L13 : c * x₁ + d * y₁ = c * x₃ + d * y₃ := by linear_combination (e13a - f13b) / 2
  -- the coordinate along the line is determined up to sign
  have q12 : (c * y₁ - d * x₁) ^ 2 = (c * y₂ - d * x₂) ^ 2 := by
    linear_combination (c ^ 2 + d ^ 2) * e12a - (c * x₁ + d * y₁ + c * x₂ + d * y₂) * L12
  have q13 : (c * y₁ - d * x₁) ^ 2 = (c * y₃ - d * x₃) ^ 2 := by
    linear_combination (c ^ 2 + d ^ 2) * e13a - (c * x₁ + d * y₁ + c * x₃ + d * y₃) * L13
  have ext_of {z w : ℂ} (h : z.re - a.re = w.re - a.re ∧ z.im - a.im = w.im - a.im) : z = w :=
    Complex.ext (by linarith [h.1]) (by linarith [h.2])
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 q12 with h12 | h12
  · exact Or.inl (ext_of (coord_eq hcd L12 h12))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 q13 with h13 | h13
    · exact Or.inr (Or.inl (ext_of (coord_eq hcd L13 h13)))
    · exact Or.inr (Or.inr (ext_of (coord_eq hcd (L12.symm.trans L13) (by linarith))))

open scoped Classical in
/-- A set of points of the plane determining `t` distances has at most `2 t² + 2`
elements: all but two of them lie on intersections of circles about those two. -/
theorem card_le_two_mul_card_distSet_sq (A : Finset ℂ) : #A ≤ 2 * #(distSet A) ^ 2 + 2 := by
  by_cases h : ∃ a ∈ A, ∃ b ∈ A, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    set A' := (A.erase a).erase b with hA'
    have hcard : #A = #A' + 2 := by
      have hb' : b ∈ A.erase a := mem_erase.2 ⟨hab.symm, hb⟩
      rw [hA', card_erase_of_mem hb', card_erase_of_mem ha]
      have : 2 ≤ #A := by
        have := card_le_card (show ({a, b} : Finset ℂ) ⊆ A by
          intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · exact ha
          · rw [mem_singleton.1 hz]; exact hb)
        rwa [card_pair hab] at this
      omega
    set f : ℂ → ℝ × ℝ := fun z => (dist z a, dist z b) with hf
    have himg : A'.image f ⊆ distSet A ×ˢ distSet A := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := mem_image.1 ht
      have hzb : z ≠ b := (mem_erase.1 hz).1
      have hza : z ≠ a := (mem_erase.1 (mem_erase.1 hz).2).1
      have hzA : z ∈ A := (mem_erase.1 (mem_erase.1 hz).2).2
      exact mem_product.2 ⟨mem_distSet.2 ⟨z, hzA, a, ha, hza, rfl⟩,
        mem_distSet.2 ⟨z, hzA, b, hb, hzb, rfl⟩⟩
    have hfib : ∀ t ∈ A'.image f, #(A'.filter fun z => f z = t) ≤ 2 := by
      intro t _
      by_contra hcon
      obtain ⟨z₁, h₁, z₂, h₂, z₃, h₃, h12, h13, h23⟩ := two_lt_card.1 (not_le.1 hcon)
      have e₁ := (mem_filter.1 h₁).2
      have e₂ := (mem_filter.1 h₂).2
      have e₃ := (mem_filter.1 h₃).2
      have e12 : f z₁ = f z₂ := e₁.trans e₂.symm
      have e13 : f z₁ = f z₃ := e₁.trans e₃.symm
      rcases eq_or_eq_or_eq_of_dist_eq hab (congrArg Prod.fst e12) (congrArg Prod.fst e13)
        (congrArg Prod.snd e12) (congrArg Prod.snd e13) with h | h | h
      · exact h12 h
      · exact h13 h
      · exact h23 h
    have h1 : #A' ≤ 2 * #(A'.image f) := card_le_mul_card_image _ 2 hfib
    have h2 : #(A'.image f) ≤ #(distSet A) ^ 2 := by
      have := card_le_card himg
      rwa [card_product, ← sq] at this
    omega
  · have : #A ≤ 1 := card_le_one.2 fun a ha b hb => by
      by_contra hne
      exact h ⟨a, ha, b, hb, hne⟩
    omega

end RareDistances
