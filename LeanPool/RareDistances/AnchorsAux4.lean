/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.AnchorsAux3

/-!
Lemma 3.2 (Sparse anchors), part 4: heavy bins, good pairs and types.

* `card_heavy_mul_le`: there are at most `#D / (T + 1)` heavy bins;
* `card_good_ge`: all but `(2 + 3 (4 B + 1) #heavy) m` pairs of chain points are good;
* `card_image_typ_le`: good pairs have at most `9 T #D` types;
* `sq_card_le_card_image_mul`: the Cauchy–Schwarz count of pairs with the same image.
-/

@[expose] public section

open Finset

namespace RareDistances.AnchorsAux

open scoped Real

/-! ### Heavy bins -/

open scoped Classical in
/-- The number of elements of `D` in the bin `k`. -/
noncomputable def cnt (D : Finset ℝ) (s : ℝ) (k : ℕ) : ℕ := #(D.filter fun d => bin s d = k)

open scoped Classical in
/-- The heavy bins: those containing more than `T` elements of `D`. -/
noncomputable def heavy (D : Finset ℝ) (s : ℝ) (T : ℕ) : Finset ℕ :=
  (D.image (bin s)).filter fun k => T < cnt D s k

open scoped Classical in
theorem mem_heavy {D : Finset ℝ} {s : ℝ} {T k : ℕ} : k ∈ heavy D s T ↔ T < cnt D s k := by
  unfold heavy
  rw [mem_filter, and_iff_right_iff_imp]
  intro h
  have hpos : 0 < cnt D s k := by omega
  obtain ⟨d, hd⟩ := card_pos.1 hpos
  exact mem_image.2 ⟨d, (mem_filter.1 hd).1, (mem_filter.1 hd).2⟩

open scoped Classical in
/-- There are at most `#D / (T + 1)` heavy bins. -/
theorem card_heavy_mul_le (D : Finset ℝ) (s : ℝ) (T : ℕ) : #(heavy D s T) * (T + 1) ≤ #D := by
  calc #(heavy D s T) * (T + 1) = ∑ _k ∈ heavy D s T, (T + 1) := by simp
    _ ≤ ∑ k ∈ heavy D s T, cnt D s k := sum_le_sum fun k hk => mem_heavy.1 hk
    _ ≤ ∑ k ∈ D.image (bin s), cnt D s k := sum_le_sum_of_subset (filter_subset _ _)
    _ = #D := (card_eq_sum_card_image (bin s) D).symm

open scoped Classical in
/-- A bin is fine if it is neither heavy nor adjacent to a heavy bin. -/
def OKbin (D : Finset ℝ) (s : ℝ) (T : ℕ) (k : ℕ) : Prop :=
  cnt D s (k - 1) ≤ T ∧ cnt D s k ≤ T ∧ cnt D s (k + 1) ≤ T

open scoped Classical in
/-- The bins that are heavy or adjacent to a heavy bin. -/
noncomputable def badBins (D : Finset ℝ) (s : ℝ) (T : ℕ) : Finset ℕ :=
  heavy D s T ∪ (heavy D s T).image (· + 1) ∪ (heavy D s T).image (· - 1)

open scoped Classical in
theorem mem_badBins_of_not_OKbin {D : Finset ℝ} {s : ℝ} {T k : ℕ} (h : ¬ OKbin D s T k) :
    k ∈ badBins D s T := by
  unfold OKbin at h
  unfold badBins
  simp only [mem_union, mem_image]
  by_cases h1 : cnt D s k ≤ T
  · by_cases h2 : cnt D s (k + 1) ≤ T
    · have h3 : T < cnt D s (k - 1) := by
        by_contra h3
        exact h ⟨not_lt.1 h3, h1, h2⟩
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        exact Or.inl (Or.inl (mem_heavy.2 h3))
      · exact Or.inl (Or.inr ⟨k - 1, mem_heavy.2 h3, by omega⟩)
    · exact Or.inr ⟨k + 1, mem_heavy.2 (not_le.1 h2), by omega⟩
  · exact Or.inl (Or.inl (mem_heavy.2 (not_le.1 h1)))

open scoped Classical in
theorem card_badBins_le (D : Finset ℝ) (s : ℝ) (T : ℕ) :
    #(badBins D s T) ≤ 3 * #(heavy D s T) := by
  unfold badBins
  have h1 := card_union_le (heavy D s T ∪ (heavy D s T).image (· + 1))
    ((heavy D s T).image (· - 1))
  have h2 := card_union_le (heavy D s T) ((heavy D s T).image (· + 1))
  have h3 : #((heavy D s T).image (· + 1)) ≤ #(heavy D s T) := card_image_le
  have h4 : #((heavy D s T).image (· - 1)) ≤ #(heavy D s T) := card_image_le
  omega

/-! ### Good pairs -/

open scoped Classical in
/-- The good pairs `(i, j)` of indices: `x j` is neither `x i` nor `y i`, and the bin of
`dist (x i) (x j)` is neither heavy nor adjacent to a heavy bin. -/
noncomputable def good (D : Finset ℝ) (s : ℝ) (T m : ℕ) (x y : ℕ → ℂ) : Finset (ℕ × ℕ) :=
  (range m ×ˢ range m).filter fun p =>
    p.2 ≠ p.1 ∧ x p.2 ≠ y p.1 ∧ OKbin D s T (bin s (dist (x p.1) (x p.2)))

open scoped Classical in
theorem mem_good {D : Finset ℝ} {s : ℝ} {T m : ℕ} {x y : ℕ → ℂ} {p : ℕ × ℕ} :
    p ∈ good D s T m x y ↔ (p.1 < m ∧ p.2 < m) ∧
      p.2 ≠ p.1 ∧ x p.2 ≠ y p.1 ∧ OKbin D s T (bin s (dist (x p.1) (x p.2))) := by
  unfold good
  rw [mem_filter, mem_product, mem_range, mem_range]

open scoped Classical in
/-- For each `i`, few `j` have the distance from `x i` to `x j` in a bad bin. -/
theorem card_badBin_le {m B T : ℕ} {x : ℕ → ℂ} {s : ℝ} (D : Finset ℝ) (hs : 0 < s)
    (hx : IsChain m x)
    (hB : ∀ i j, i ≤ j → j < m → chainLength x i j ≤ s → j - i + 1 ≤ B) {i : ℕ} (hi : i < m) :
    #((range m).filter fun j => bin s (dist (x i) (x j)) ∈ badBins D s T) ≤
      (4 * B + 1) * #(badBins D s T) := by
  refine card_le_mul_card_image_of_maps_to (f := fun j => bin s (dist (x i) (x j)))
    (t := badBins D s T) (fun j hj => (mem_filter.1 hj).2) (4 * B + 1) fun k _ => ?_
  refine le_trans (card_le_card ?_) (card_bin_le hs hx hB hi k)
  intro j hj
  rw [mem_filter] at hj ⊢
  exact ⟨(mem_filter.1 hj.1).1, hj.2⟩

open scoped Classical in
/-- For each `i`, few `j` fail to give a good pair `(i, j)`. -/
theorem card_not_good_le {m B T : ℕ} {x y : ℕ → ℂ} {s : ℝ} (D : Finset ℝ) (hs : 0 < s)
    (hx : IsChain m x)
    (hB : ∀ i j, i ≤ j → j < m → chainLength x i j ≤ s → j - i + 1 ≤ B) {i : ℕ} (hi : i < m) :
    #((range m).filter fun j =>
      ¬ (j ≠ i ∧ x j ≠ y i ∧ OKbin D s T (bin s (dist (x i) (x j))))) ≤
      2 + (4 * B + 1) * (3 * #(heavy D s T)) := by
  have hsub : ((range m).filter fun j =>
      ¬ (j ≠ i ∧ x j ≠ y i ∧ OKbin D s T (bin s (dist (x i) (x j))))) ⊆
      ({i} ∪ (range m).filter fun j => x j = y i) ∪
        (range m).filter fun j => bin s (dist (x i) (x j)) ∈ badBins D s T := by
    intro j hj
    rw [mem_filter] at hj
    simp only [mem_union, mem_singleton, mem_filter]
    by_cases h1 : j = i
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x j = y i
      · exact Or.inl (Or.inr ⟨hj.1, h2⟩)
      · refine Or.inr ⟨hj.1, mem_badBins_of_not_OKbin fun h3 => hj.2 ⟨h1, h2, h3⟩⟩
  have h1 : #((range m).filter fun j => x j = y i) ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter, mem_range] at ha hb
    exact hx.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
  have h2 := card_badBin_le (T := T) D hs hx hB hi
  have h3 := card_badBins_le D s T
  have h4 := card_le_card hsub
  have h5 := card_union_le ({i} ∪ (range m).filter fun j => x j = y i)
    ((range m).filter fun j => bin s (dist (x i) (x j)) ∈ badBins D s T)
  have h6 := card_union_le ({i} : Finset ℕ) ((range m).filter fun j => x j = y i)
  rw [card_singleton] at h6
  have h7 : (4 * B + 1) * #(badBins D s T) ≤ (4 * B + 1) * (3 * #(heavy D s T)) :=
    Nat.mul_le_mul_left _ h3
  omega

open scoped Classical in
/-- All but `(2 + 3 (4 B + 1) #heavy) m` of the `m ^ 2` pairs are good. -/
theorem card_good_ge {m B T : ℕ} {x y : ℕ → ℂ} {s : ℝ} (D : Finset ℝ) (hs : 0 < s)
    (hx : IsChain m x)
    (hB : ∀ i j, i ≤ j → j < m → chainLength x i j ≤ s → j - i + 1 ≤ B) :
    m * m ≤ #(good D s T m x y) + (2 + (4 * B + 1) * (3 * #(heavy D s T))) * m := by
  have hsplit := card_filter_add_card_filter_not (s := range m ×ˢ range m)
    (fun p : ℕ × ℕ => p.2 ≠ p.1 ∧ x p.2 ≠ y p.1 ∧ OKbin D s T (bin s (dist (x p.1) (x p.2))))
  rw [card_product, card_range] at hsplit
  have hbad : #((range m ×ˢ range m).filter fun p : ℕ × ℕ =>
      ¬ (p.2 ≠ p.1 ∧ x p.2 ≠ y p.1 ∧ OKbin D s T (bin s (dist (x p.1) (x p.2))))) ≤
      (2 + (4 * B + 1) * (3 * #(heavy D s T))) * #(range m) := by
    refine card_le_mul_card_image_of_maps_to (f := fun p : ℕ × ℕ => p.1) (t := range m)
      (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1) _ fun i hi => ?_
    refine le_trans (card_le_card_of_injOn (fun p : ℕ × ℕ => p.2) ?_ ?_)
      (card_not_good_le (y := y) (T := T) D hs hx hB (mem_range.1 hi))
    · intro p hp
      rw [mem_coe, mem_filter, mem_filter] at hp
      rw [mem_coe, mem_filter]
      obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
      subst hp3
      exact ⟨(mem_product.1 hp1).2, hp2⟩
    · intro p hp p' hp' hpp
      rw [mem_coe, mem_filter] at hp hp'
      exact Prod.ext (hp.2.trans hp'.2.symm) hpp
  rw [card_range] at hbad
  unfold good
  omega

/-! ### Types -/

open scoped Classical in
/-- The type of a pair `(i, j)`: the distances from `x j` to `x i` and to `y i`, and the side
of the directed line from `x i` to `y i` on which `x j` lies. -/
noncomputable def typ (x y : ℕ → ℂ) (p : ℕ × ℕ) : (ℝ × ℝ) × Fin 3 :=
  ((dist (x p.1) (x p.2), dist (y p.1) (x p.2)), sgn (cross (y p.1 - x p.1) (x p.2 - x p.1)))

open scoped Classical in
/-- The possible pairs of distances in a type. -/
noncomputable def typDists (D : Finset ℝ) (s : ℝ) (T : ℕ) : Finset (ℝ × ℝ) :=
  (D ×ˢ D).filter fun q =>
    OKbin D s T (bin s q.1) ∧ bin s q.2 ≤ bin s q.1 + 1 ∧ bin s q.1 ≤ bin s q.2 + 1

open scoped Classical in
theorem card_typDists_le (D : Finset ℝ) (s : ℝ) (T : ℕ) :
    #(typDists D s T) ≤ 3 * T * #D := by
  refine card_le_mul_card_image_of_maps_to (f := fun q : ℝ × ℝ => q.1) (t := D)
    (fun q hq => (mem_product.1 (mem_filter.1 hq).1).1) _ fun d _ => ?_
  change #((typDists D s T).filter fun q : ℝ × ℝ => q.1 = d) ≤ 3 * T
  by_cases hOK : OKbin D s T (bin s d)
  · have hsub : ((typDists D s T).filter fun q : ℝ × ℝ => q.1 = d).image (fun q => q.2) ⊆
        ((D.filter fun d' => bin s d' = bin s d - 1) ∪ (D.filter fun d' => bin s d' = bin s d)) ∪
          (D.filter fun d' => bin s d' = bin s d + 1) := by
      intro d' hd'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hd'
      rw [mem_filter] at hq
      obtain ⟨hq1, rfl⟩ := hq
      unfold typDists at hq1
      rw [mem_filter, mem_product] at hq1
      obtain ⟨⟨_, hq2⟩, _, h1, h2⟩ := hq1
      simp only [mem_union, mem_filter]
      have : bin s q.2 = bin s q.1 - 1 ∨ bin s q.2 = bin s q.1 ∨ bin s q.2 = bin s q.1 + 1 := by
        omega
      rcases this with h | h | h
      · exact Or.inl (Or.inl ⟨hq2, h⟩)
      · exact Or.inl (Or.inr ⟨hq2, h⟩)
      · exact Or.inr ⟨hq2, h⟩
    have hinj : Set.InjOn (fun q : ℝ × ℝ => q.2)
        ((typDists D s T).filter fun q : ℝ × ℝ => q.1 = d) := by
      intro q hq q' hq' hqq
      rw [mem_coe, mem_filter] at hq hq'
      exact Prod.ext (hq.2.trans hq'.2.symm) hqq
    rw [← card_image_of_injOn hinj]
    have h1 := card_le_card hsub
    have h2 := card_union_le
      ((D.filter fun d' => bin s d' = bin s d - 1) ∪ (D.filter fun d' => bin s d' = bin s d))
      (D.filter fun d' => bin s d' = bin s d + 1)
    have h3 := card_union_le (D.filter fun d' => bin s d' = bin s d - 1)
      (D.filter fun d' => bin s d' = bin s d)
    obtain ⟨o1, o2, o3⟩ := hOK
    unfold cnt at o1 o2 o3
    omega
  · have : ((typDists D s T).filter fun q : ℝ × ℝ => q.1 = d) = ∅ := by
      apply filter_eq_empty_iff.2
      intro q hq hqd
      unfold typDists at hq
      exact hOK (hqd ▸ (mem_filter.1 hq).2.1)
    rw [this]
    simp

open scoped Classical in
/-- Good pairs have at most `9 T #D` types. -/
theorem card_image_typ_le {A : Finset ℂ} {m : ℕ} (T : ℕ) {x y : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (hinj : Set.InjOn x (Set.Iio m)) (hxA : ∀ i < m, x i ∈ A) (hyA : ∀ i < m, y i ∈ A)
    (hy : ∀ i < m, dist (x i) (y i) = s) :
    #((good (distSet A) s T m x y).image (typ x y)) ≤ 9 * T * #(distSet A) := by
  have hsub : (good (distSet A) s T m x y).image (typ x y) ⊆
      typDists (distSet A) s T ×ˢ (univ : Finset (Fin 3)) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
    obtain ⟨⟨hp1, hp2⟩, hne, hny, hOK⟩ := mem_good.1 hp
    rw [mem_product]
    refine ⟨?_, mem_univ _⟩
    unfold typDists typ
    rw [mem_filter, mem_product]
    have hd1 : dist (x p.1) (x p.2) ∈ distSet A :=
      mem_distSet.2 ⟨x p.1, hxA _ hp1, x p.2, hxA _ hp2, fun e => hne (hinj hp2 hp1 e.symm), rfl⟩
    have hd2 : dist (y p.1) (x p.2) ∈ distSet A :=
      mem_distSet.2 ⟨y p.1, hyA _ hp1, x p.2, hxA _ hp2, fun e => hny e.symm, rfl⟩
    have hs1 := hy p.1 hp1
    refine ⟨⟨hd1, hd2⟩, hOK, ?_, ?_⟩
    · refine bin_le_bin_add_one hs dist_nonneg dist_nonneg ?_
      have := dist_triangle (y p.1) (x p.1) (x p.2)
      rw [dist_comm (y p.1) (x p.1), hs1] at this
      linarith
    · refine bin_le_bin_add_one hs dist_nonneg dist_nonneg ?_
      have := dist_triangle (x p.1) (y p.1) (x p.2)
      rw [hs1] at this
      linarith
  have h1 := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_fin] at h1
  have h2 := card_typDists_le (distSet A) s T
  calc #((good (distSet A) s T m x y).image (typ x y))
      ≤ #(typDists (distSet A) s T) * 3 := h1
    _ ≤ 3 * T * #(distSet A) * 3 := Nat.mul_le_mul_right 3 h2
    _ = 9 * T * #(distSet A) := by ring

/-! ### Cauchy–Schwarz -/

open scoped Classical in
/-- If `τ` takes few values on `G`, many pairs of elements of `G` have the same value. -/
theorem sq_card_le_card_image_mul {α β : Type*} [DecidableEq β] (G : Finset α)
    (τ : α → β) : #G ^ 2 ≤ #(G.image τ) * #((G ×ˢ G).filter fun q => τ q.1 = τ q.2) := by
  have h1 : #G = ∑ t ∈ G.image τ, #(G.filter fun a => τ a = t) * 1 := by
    simp only [mul_one]
    exact card_eq_sum_card_image τ G
  have h2 : #((G ×ˢ G).filter fun q => τ q.1 = τ q.2) =
      ∑ t ∈ G.image τ, #(G.filter fun a => τ a = t) ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun q : α × α => τ q.1) (t := G.image τ)
      (fun q hq => mem_image_of_mem τ (mem_product.1 (mem_filter.1 hq).1).1)]
    refine sum_congr rfl fun t _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext q
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, ⟨h2, h3 ▸ h4⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨⟨h1, h2⟩, h3.trans h4.symm⟩, h3⟩
  have h3 := sum_mul_sq_le_sq_mul_sq (R := ℕ) (G.image τ)
    (fun t => #(G.filter fun a => τ a = t)) (fun _ => 1)
  rw [← h1, ← h2] at h3
  simp only [one_pow, sum_const, smul_eq_mul, mul_one] at h3
  rw [mul_comm]
  exact h3

end RareDistances.AnchorsAux
