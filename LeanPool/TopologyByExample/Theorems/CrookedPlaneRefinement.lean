/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.RectangleChains
public import LeanPool.TopologyByExample.Theorems.CrookedWalkRealization
public import LeanPool.TopologyByExample.Theorems.MetricCrookedChains

/-!
# Quantitative crooked plane chains

A finite crooked walk is drawn by a thin plane chart. The estimates separate
the horizontal integer-level error from the vertical chart thickness, allowing
both closure refinement and arbitrarily small metric crookedness.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set NNReal

namespace TopologyByExample.PseudoArcChains

/-- Draw a crooked integer walk as an open chain in a thin plane strip. -/
def CrookedWalk.planeChain {n : ℕ} (w : CrookedWalk n) (hn : 0 < n)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) : OpenChain (ℝ × ℝ) :=
  (rectangleChain w.length (1 / (w.length : ℝ)) η
    (by have := w.length_pos hn; positivity) hη).map
    (traversalChart w.normalized w.continuous_normalized ε hε.ne')

/-- Every closed link lies in a small rectangle about its normalized integer height. -/
theorem CrookedWalk.planeChain_closure_bounds {n : ℕ} (w : CrookedWalk n) (hn : 0 < n)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (i : Fin (w.length + 1)) {z : ℝ × ℝ}
    (hz : z ∈ closure ((w.planeChain hn ε η hε hη).link i)) :
    |z.1 - (w.value i.val : ℝ) / n| ≤ 1 / (n : ℝ) + η ∧
      |z.2| ≤ ε * (2 + η) := by
  have hL : (0 : ℝ) < w.length := by exact_mod_cast w.length_pos hn
  have hL₁ : (1 : ℝ) ≤ w.length := by exact_mod_cast w.length_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let δ := 1 / (w.length : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδL : δ * w.length = 1 := by dsimp [δ]; field_simp
  have hLδ : (w.length : ℝ) * δ = 1 := by nlinarith
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; exact (div_le_one hL).mpr hL₁
  have hi : i.val ≤ w.length := by omega
  have hi' : (i.val : ℝ) ≤ w.length := by exact_mod_cast hi
  change z ∈ closure ((traversalChart w.normalized w.continuous_normalized ε hε.ne') ''
    rectangleLink δ η i.val) at hz
  rw [← Homeomorph.image_closure, closure_rectangleLink hδ hη] at hz
  obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := hz
  have hcenter : 0 ≤ δ * i.val ∧ δ * i.val ≤ 1 :=
    ⟨by positivity, (mul_le_mul_of_nonneg_left hi' hδ.le).trans_eq hδL⟩
  have ht₁ := mul_le_mul_of_nonneg_left ht.1 hL.le
  have ht₂ := mul_le_mul_of_nonneg_left ht.2 hL.le
  have hLi : (w.length : ℝ) * (δ * i.val) = i.val := by
    rw [← mul_assoc, hLδ, one_mul]
  have hparameter : |(w.length : ℝ) * t - i.val| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> dsimp at ht₁ ht₂ ⊢ <;> nlinarith
  have hhorizontal := (w.normalized_vertex_bound hn i.val hi t).trans
    (div_le_div_of_nonneg_right hparameter hn'.le)
  have hhorizontal' := abs_le.mp hhorizontal
  have hp := w.normalized_mem hn t
  have htbound : -1 ≤ t ∧ t ≤ 2 := by
    dsimp at ht
    constructor <;> nlinarith [ht.1, ht.2, hcenter.1, hcenter.2]
  dsimp only [traversalChart]
  constructor
  · apply abs_le.mpr
    constructor <;> dsimp at hs ⊢ <;> linarith [hhorizontal'.1, hhorizontal'.2, hs.1, hs.2]
  · change |ε * (t - w.normalized t - s)| ≤ ε * (2 + η)
    rw [abs_mul, abs_of_pos hε]
    apply mul_le_mul_of_nonneg_left _ hε.le
    apply abs_le.mpr
    constructor <;> dsimp at hs ⊢ <;> linarith [htbound.1, htbound.2, hp.1, hp.2, hs.1, hs.2]

/-- Links at nearly equal integer levels are uniformly close in the plane. -/
theorem CrookedWalk.planeChain_dist_bound {n : ℕ} (w : CrookedWalk n) (hn : 0 < n)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (i j : Fin (w.length + 1))
    (hij : |w.value i.val - w.value j.val| ≤ 2) {x y : ℝ × ℝ}
    (hx : x ∈ (w.planeChain hn ε η hε hη).link i)
    (hy : y ∈ (w.planeChain hn ε η hε hη).link j) :
    dist x y ≤ max (4 / (n : ℝ) + 2 * η) (2 * ε * (2 + η)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hxi := w.planeChain_closure_bounds hn hε hη i (subset_closure hx)
  have hyj := w.planeChain_closure_bounds hn hε hη j (subset_closure hy)
  have hlevels : |(w.value i.val : ℝ) / n - (w.value j.val : ℝ) / n| ≤ 2 / (n : ℝ) := by
    rw [div_sub_div_same, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    exact_mod_cast hij
  have hx₁ := abs_le.mp hxi.1
  have hy₁ := abs_le.mp hyj.1
  have hlev := abs_le.mp hlevels
  have hx₂ := abs_le.mp hxi.2
  have hy₂ := abs_le.mp hyj.2
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  apply max_le_max
  · apply abs_le.mpr
    simp only [div_eq_mul_inv, one_mul] at hx₁ hy₁ hlev ⊢
    constructor <;> linarith [hx₁.1, hx₁.2, hy₁.1, hy₁.2, hlev.1, hlev.2]
  · apply abs_le.mpr
    constructor <;> nlinarith [hx₂.1, hx₂.2, hy₂.1, hy₂.2]

/-- A sufficiently fine and thin drawn walk is metrically crooked. -/
theorem CrookedWalk.metricCrooked_planeChain {n : ℕ} (w : CrookedWalk n) (hn : 0 < n)
    {ε η ρ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hsmall : max (4 / (n : ℝ) + 2 * η) (2 * ε * (2 + η)) < ρ) :
    (w.planeChain hn ε η hε hη).MetricCrooked ρ := by
  intro i j hij
  have hjL : j.val < w.length + 1 := j.isLt
  obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := w.return_levels
    (show i.val ≤ j.val from hij) (show j.val ≤ w.length by omega)
  have hkL : k < w.length + 1 := by omega
  have hlL : l < w.length + 1 := by omega
  refine ⟨⟨k, hkL⟩, ⟨l, hlL⟩, hik, hkl, hlj, ?_, ?_⟩
  · intro x hx y hy
    exact (w.planeChain_dist_bound hn hε hη ⟨k, hkL⟩ j hk hx hy).trans_lt hsmall
  · intro x hx y hy
    exact (w.planeChain_dist_bound hn hε hη ⟨l, hlL⟩ i hl hx hy).trans_lt hsmall

/-- A fine drawn walk closure-refines any sufficiently wide straight chain. -/
theorem CrookedWalk.planeChain_closureRefines {n : ℕ} (w : CrookedWalk n) (hn : 0 < n)
    (N : ℕ) (hN : 0 < N) {ε η H : ℝ} (hε : 0 < ε) (hη : 0 < η) (hH : 0 < H)
    (hwide : 1 / (n : ℝ) + η < (1 / (N : ℝ)) / 4)
    (hthin : ε * (2 + η) < H) :
    (w.planeChain hn ε η hε hη).ClosureRefines
      (rectangleChain N (1 / (N : ℝ)) H (by positivity) hH) := by
  intro i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : i.val ≤ w.length := by have hil : i.val < w.length + 1 := i.isLt; omega
  have hb := w.bounds i.val hi
  have hheight : (w.value i.val : ℝ) / n ∈ Icc (0 : ℝ) ((1 / (N : ℝ)) * N) := by
    rw [one_div_mul_cancel hN'.ne']
    exact ⟨div_nonneg (by exact_mod_cast hb.1) hn'.le,
      (div_le_one hn').mpr (by exact_mod_cast hb.2)⟩
  obtain ⟨j, hj⟩ := exists_nearby_rectangle_center N (one_div_pos.mpr hN') hheight
  refine ⟨j, ?_⟩
  intro z hz
  obtain ⟨hx, hy⟩ := w.planeChain_closure_bounds hn hε hη i hz
  have hx' := abs_le.mp hx
  have hj' := abs_le.mp hj
  have hy' := abs_le.mp hy
  change z ∈ rectangleLink (1 / (N : ℝ)) H j.val
  constructor
  · constructor <;> linarith [hx'.1, hx'.2, hj'.1, hj'.2]
  · constructor <;> linarith [hy'.1, hy'.2]

/-- The drawn walk retains the origin. -/
theorem CrookedWalk.zero_mem_planeChain {n : ℕ} (w : CrookedWalk n) (hn : 0 < n)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    (0, 0) ∈ (w.planeChain hn ε η hε hη).support := by
  rw [planeChain, OpenChain.support_map]
  refine ⟨(0, 0), zero_mem_rectangleChain w.length _ hη, ?_⟩
  exact traversalChart_zero w.normalized w.continuous_normalized hε.ne' w.normalized_zero

/-- The drawn walk retains the other endpoint of the unit interval. -/
theorem CrookedWalk.one_mem_planeChain {n : ℕ} (w : CrookedWalk n) (hn : 0 < n)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    (1, 0) ∈ (w.planeChain hn ε η hε hη).support := by
  have hL : (w.length : ℝ) ≠ 0 := by exact_mod_cast (w.length_pos hn).ne'
  rw [planeChain, OpenChain.support_map]
  refine ⟨(1, 0), ?_, ?_⟩
  · simpa only [one_div_mul_cancel hL] using end_mem_rectangleChain w.length
      (show 0 < 1 / (w.length : ℝ) by have := w.length_pos hn; positivity) hη
  · exact traversalChart_one w.normalized w.continuous_normalized hε.ne' (w.normalized_one hn)

/-- Every straight chain has arbitrarily crooked closure refinements obtained from actual walks. -/
theorem exists_crooked_plane_refinement (N : ℕ) (hN : 0 < N) {H ρ : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) :
    ∃ (n : ℕ) (hn : 0 < n) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η),
      let D := (crookedWalk n).planeChain hn ε η hε hη
      D.ClosureRefines (rectangleChain N (1 / (N : ℝ)) H (by positivity) hH) ∧
        D.MetricCrooked ρ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let q := min ((1 / (N : ℝ)) / 16) (ρ / 16)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqN : q ≤ (1 / (N : ℝ)) / 16 := min_le_left _ _
  have hqρ : q ≤ ρ / 16 := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hq
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hnsmall : 1 / (n : ℝ) < q := by simpa [n] using hm
  let ε := min H ρ / (4 * (2 + q))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heq : ε * (2 + q) = min H ρ / 4 := by
    dsimp [ε]
    field_simp
  have hthin : ε * (2 + q) < H := by
    rw [heq]
    have h := min_le_left H ρ
    linarith
  refine ⟨n, hn, ε, q, hε, hq, ?_, ?_⟩
  · exact (crookedWalk n).planeChain_closureRefines hn N hN hε hq hH
      (by linarith) hthin
  · apply (crookedWalk n).metricCrooked_planeChain hn hε hq
    apply max_lt
    · have he : 4 / (n : ℝ) = 4 * (1 / (n : ℝ)) := by ring
      rw [he]
      linarith
    · rw [mul_assoc, heq]
      have h := min_le_right H ρ
      linarith

end TopologyByExample.PseudoArcChains
