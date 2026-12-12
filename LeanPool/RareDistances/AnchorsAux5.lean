/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.AnchorsAux4

/-!
Lemma 3.2 (Sparse anchors), part 5: rich isometries.

* `card_same_type_le`: two good pairs `(i, j)`, `(i', j')` of the same type give a point
  `x j'` of `g C ∩ C`, where `g` is the direct isometry taking `(x i, y i)` to `(x i', y i')`;
* `exists_rich`: if these intersections have `≥ δ m ^ 3` points in all, at least `δ m / 2`
  distinct direct isometries `g` have `#(g C ∩ C) ≥ δ m / 2`.
-/

@[expose] public section

open Finset

namespace RareDistances.AnchorsAux

open scoped Real

open scoped Classical in
/-- The points of `C` that are images of points of `C` under `z ↦ g.1 * z + g.2`. -/
noncomputable def hits (C : Finset ℂ) (g : ℂ × ℂ) : Finset ℂ :=
  C.filter fun z => ∃ w ∈ C, g.1 * w + g.2 = z

open scoped Classical in
/-- The direct isometry taking `(x i, y i)` to `(x i', y i')`, for `p = (i, i')`. -/
noncomputable def isoAt (x y : ℕ → ℂ) (p : ℕ × ℕ) : ℂ × ℂ :=
  iso (x p.1) (y p.1) (x p.2) (y p.2)

open scoped Classical in
theorem card_hits_le (m : ℕ) (x : ℕ → ℂ) (g : ℂ × ℂ) : #(hits ((range m).image x) g) ≤ m :=
  calc #(hits ((range m).image x) g) ≤ #((range m).image x) := card_filter_le _ _
    _ ≤ #(range m) := card_image_le
    _ = m := card_range m

open scoped Classical in
/-- The pairs of good pairs of the same type are counted by the intersections `g C ∩ C`. -/
theorem card_same_type_le {m : ℕ} (T : ℕ) {x y : ℕ → ℂ} {s : ℝ} (D : Finset ℝ) (hs : 0 < s)
    (hinj : Set.InjOn x (Set.Iio m)) (hy : ∀ i < m, dist (x i) (y i) = s) :
    #((good D s T m x y ×ˢ good D s T m x y).filter fun q => typ x y q.1 = typ x y q.2) ≤
      ∑ p ∈ range m ×ˢ range m, #(hits ((range m).image x) (isoAt x y p)) := by
  rw [card_eq_sum_card_fiberwise (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1))
    (t := range m ×ˢ range m)]
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    rw [mem_range] at hp1 hp2
    have ha := iso_norm hs (hy p.1 hp1) (hy p.2 hp2)
    refine card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => x q.2.2) ?_ ?_
    · intro q hq
      rw [mem_coe, mem_filter, mem_filter, mem_product] at hq
      obtain ⟨⟨⟨hq1, hq2⟩, hty⟩, hqp⟩ := hq
      obtain ⟨⟨_, hj⟩, _⟩ := mem_good.1 hq1
      obtain ⟨⟨_, hj'⟩, _⟩ := mem_good.1 hq2
      unfold typ at hty
      simp only [Prod.mk.injEq] at hty
      replace hqp : q.1.1 = p.1 ∧ q.2.1 = p.2 := Prod.ext_iff.1 hqp
      obtain ⟨⟨h1, h2⟩, h3⟩ := hty
      have hmap := iso_maps hs (hy p.1 hp1) (hy p.2 hp2) (z := x q.1.2) (z' := x q.2.2)
        (by rw [← hqp.1, ← hqp.2]; exact h1) (by rw [← hqp.1, ← hqp.2]; exact h2)
        (by rw [← hqp.1, ← hqp.2]; exact h3)
      unfold hits isoAt
      rw [mem_coe, mem_filter]
      exact ⟨mem_image_of_mem x (mem_range.2 hj'),
        x q.1.2, mem_image_of_mem x (mem_range.2 hj), hmap⟩
    · intro q hq q' hq' hqq
      rw [mem_coe, mem_filter, mem_filter, mem_product] at hq hq'
      obtain ⟨⟨⟨hq1, hq2⟩, hty⟩, hqp⟩ := hq
      obtain ⟨⟨⟨hq1', hq2'⟩, hty'⟩, hqp'⟩ := hq'
      obtain ⟨⟨_, hj⟩, _⟩ := mem_good.1 hq1
      obtain ⟨⟨_, hj'⟩, _⟩ := mem_good.1 hq2
      obtain ⟨⟨_, hk⟩, _⟩ := mem_good.1 hq1'
      obtain ⟨⟨_, hk'⟩, _⟩ := mem_good.1 hq2'
      unfold typ at hty hty'
      simp only [Prod.mk.injEq] at hty hty'
      replace hqp : q.1.1 = p.1 ∧ q.2.1 = p.2 := Prod.ext_iff.1 hqp
      replace hqp' : q'.1.1 = p.1 ∧ q'.2.1 = p.2 := Prod.ext_iff.1 hqp'
      obtain ⟨⟨h1, h2⟩, h3⟩ := hty
      obtain ⟨⟨h1', h2'⟩, h3'⟩ := hty'
      have hmap := iso_maps hs (hy p.1 hp1) (hy p.2 hp2) (z := x q.1.2) (z' := x q.2.2)
        (by rw [← hqp.1, ← hqp.2]; exact h1) (by rw [← hqp.1, ← hqp.2]; exact h2)
        (by rw [← hqp.1, ← hqp.2]; exact h3)
      have hmap' := iso_maps hs (hy p.1 hp1) (hy p.2 hp2) (z := x q'.1.2) (z' := x q'.2.2)
        (by rw [← hqp'.1, ← hqp'.2]; exact h1') (by rw [← hqp'.1, ← hqp'.2]; exact h2')
        (by rw [← hqp'.1, ← hqp'.2]; exact h3')
      have e22 : q.2.2 = q'.2.2 := hinj hj' hk' hqq
      have hxx : x q.1.2 = x q'.1.2 := by
        have hd := dist_mul_add ha (iso (x p.1) (y p.1) (x p.2) (y p.2)).2 (x q.1.2) (x q'.1.2)
        rw [hmap, hmap', show x q.2.2 = x q'.2.2 from hqq, dist_self] at hd
        exact dist_eq_zero.1 hd.symm
      have e12 : q.1.2 = q'.1.2 := hinj hj hk hxx
      exact Prod.ext (Prod.ext (hqp.1.trans hqp'.1.symm) e12)
        (Prod.ext (hqp.2.trans hqp'.2.symm) e22)
  · intro q hq
    rw [mem_coe, mem_filter, mem_product] at hq
    obtain ⟨⟨hq1, hq2⟩, _⟩ := hq
    obtain ⟨⟨hi, _⟩, _⟩ := mem_good.1 hq1
    obtain ⟨⟨hi', _⟩, _⟩ := mem_good.1 hq2
    exact mem_coe.2 (mem_product.2 ⟨mem_range.2 hi, mem_range.2 hi'⟩)

open scoped Classical in
/-- For a fixed isometry `g`, at most `m` pairs `(i, i')` have `isoAt x y (i, i') = g`. -/
theorem card_fiber_isoAt_le {m : ℕ} {x y : ℕ → ℂ} (hinj : Set.InjOn x (Set.Iio m))
    (R : Finset (ℕ × ℕ)) (hR : R ⊆ range m ×ˢ range m) (g : ℂ × ℂ) :
    #(R.filter fun p => isoAt x y p = g) ≤ m := by
  refine le_trans (card_le_card_of_injOn (t := range m) (fun p : ℕ × ℕ => p.1) ?_ ?_)
    (card_range m).le
  · intro p hp
    exact mem_coe.2 (mem_product.1 (hR (mem_filter.1 (mem_coe.1 hp)).1)).1
  · intro p hp p' hp' hpp
    rw [mem_coe, mem_filter] at hp hp'
    have hp2 := mem_range.1 (mem_product.1 (hR hp.1)).2
    have hp2' := mem_range.1 (mem_product.1 (hR hp'.1)).2
    have e1 := iso_apply_fst (x p.1) (y p.1) (x p.2) (y p.2)
    have e2 := iso_apply_fst (x p'.1) (y p'.1) (x p'.2) (y p'.2)
    have hg : isoAt x y p = isoAt x y p' := hp.2.trans hp'.2.symm
    unfold isoAt at hg
    have hpp' : p.1 = p'.1 := hpp
    rw [hg, hpp', e2] at e1
    exact Prod.ext hpp (hinj hp2 hp2' e1.symm)

open scoped Classical in
/-- If the intersections `g C ∩ C`, over the isometries `g = isoAt x y (i, i')`, have at least
`δ m ^ 3` points in all, then at least `δ m / 2` distinct direct isometries `g` have
`#(g C ∩ C) ≥ δ m / 2`. -/
theorem exists_rich {m : ℕ} {x y : ℕ → ℂ} {s : ℝ} (hs : 0 < s) (hinj : Set.InjOn x (Set.Iio m))
    (hy : ∀ i < m, dist (x i) (y i) = s) {δ : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hsum : δ * (m : ℝ) ^ 3 ≤
      ∑ p ∈ range m ×ˢ range m, (#(hits ((range m).image x) (isoAt x y p)) : ℝ)) :
    ∃ S : Finset (ℂ × ℂ), (∀ g ∈ S, ‖g.1‖ = 1) ∧ δ / 2 * m ≤ #S ∧
      ∀ g ∈ S, δ / 2 * m ≤ #(hits ((range m).image x) g) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ × ℕ → ℝ,
      f = fun p => (#(hits ((range m).image x) (isoAt x y p)) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Rich, hRich⟩ : ∃ Rich : Finset (ℕ × ℕ),
      Rich = (range m ×ˢ range m).filter fun p => δ / 2 * m ≤ f p := ⟨_, rfl⟩
  have hsub : Rich ⊆ range m ×ˢ range m := by
    rw [hRich]
    exact filter_subset _ _
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨Rich.image (isoAt x y), ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hg
    obtain ⟨hp1, hp2⟩ := mem_product.1 (hsub hp)
    exact iso_norm hs (hy _ (mem_range.1 hp1)) (hy _ (mem_range.1 hp2))
  · have h1 : ∑ p ∈ range m ×ˢ range m, f p = ∑ p ∈ Rich, f p +
        ∑ p ∈ (range m ×ˢ range m).filter (fun p => ¬ δ / 2 * m ≤ f p), f p := by
      rw [hRich]
      exact (sum_filter_add_sum_filter_not _ _ f).symm
    have h2 : ∑ p ∈ Rich, f p ≤ #Rich * m := by
      calc ∑ p ∈ Rich, f p ≤ ∑ _p ∈ Rich, (m : ℝ) := sum_le_sum fun p _ => by
            rw [hf]
            exact Nat.cast_le.2 (card_hits_le m x _)
        _ = #Rich * m := by simp
    have h3 : ∑ p ∈ (range m ×ˢ range m).filter (fun p => ¬ δ / 2 * m ≤ f p), f p ≤
        (m * m : ℝ) * (δ / 2 * m) := by
      have hc : (#((range m ×ˢ range m).filter fun p => ¬ δ / 2 * m ≤ f p) : ℝ) ≤ m * m := by
        have := card_filter_le (range m ×ˢ range m) fun p => ¬ δ / 2 * m ≤ f p
        rw [card_product, card_range] at this
        exact_mod_cast this
      calc ∑ p ∈ (range m ×ˢ range m).filter (fun p => ¬ δ / 2 * m ≤ f p), f p
          ≤ ∑ _p ∈ (range m ×ˢ range m).filter (fun p => ¬ δ / 2 * m ≤ f p), (δ / 2 * m) :=
            sum_le_sum fun p hp => (not_le.1 (mem_filter.1 hp).2).le
        _ = #((range m ×ˢ range m).filter fun p => ¬ δ / 2 * m ≤ f p) * (δ / 2 * m) := by simp
        _ ≤ (m * m : ℝ) * (δ / 2 * m) := mul_le_mul_of_nonneg_right hc (by positivity)
    have h4 : (#Rich : ℝ) ≤ m * #(Rich.image (isoAt x y)) := by
      have := card_le_mul_card_image (f := isoAt x y) Rich m
        fun g _ => card_fiber_isoAt_le hinj Rich hsub g
      exact_mod_cast this
    rw [hf] at h1
    rw [h1] at hsum
    rw [hf] at h2 h3
    have h5 : δ / 2 * m * (m * m) ≤ #(Rich.image (isoAt x y)) * (m * m) := by
      have h6 : (#Rich : ℝ) * m ≤ m * #(Rich.image (isoAt x y)) * m :=
        mul_le_mul_of_nonneg_right h4 hmR.le
      have e : δ * (m : ℝ) ^ 3 = δ / 2 * m * (m * m) + (m * m : ℝ) * (δ / 2 * m) := by ring
      linarith
    exact le_of_mul_le_mul_right h5 (by positivity)
  · intro g hg
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hg
    rw [hRich, mem_filter, hf] at hp
    exact hp.2

end RareDistances.AnchorsAux
