/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardSelection

/-! # A globally decreasing normalized shot tends to zero -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology
noncomputable section

/-- A shot that stays positive and decreasing to every radius has
    zero limiting matter amplitude. A positive lower bound would make
    the Poisson potential grow quadratically and force positive flux. -/
theorem choquard_decreasing_tends_to_zero (a M t₀ : ℝ) (ha₀ : 0 < a) (hM : 1 ≤ M)
    (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hGlobal : ∀ t : ℝ, choquardShotDecreasing a t₀ t) :
    Tendsto (fun r => (choquardRadialPath a t₀ r).1) atTop (𝓝 0) := by
  let f := choquardRadialPath a t₀
  let u := fun r => (f r).1
  let w := fun r => (f r).2.1
  let p := fun r => (f r).2.2.1
  let q := fun r => (f r).2.2.2
  have H (R : ℝ) : ChoquardRadialSegment R u w p q :=
    choquard_maximal_radial_segment a M t₀ R hM haM h₀ (hGlobal (Real.log R)).1
  have hSign (r : ℝ) (hr : 0 < r) : 0 < u r ∧ p r < 0 := by
    obtain ⟨_, hu, hp⟩ := hGlobal (Real.log r)
    change 0 < (choquardRadialPath a t₀ r).1 ∧ (choquardRadialPath a t₀ r).2.2.1 < 0
    simp only [choquardRadialPath, ite_eq_right (not_le_of_gt hr)]
    exact ⟨hu, mul_neg_of_pos_of_neg hr hp⟩
  have hU (r : ℝ) (hr : 0 ≤ r) : 0 ≤ u r := by
    rcases eq_or_lt_of_le hr with h | h
    · subst r
      simpa [u, f, choquardRadialPath] using ha₀.le
    · exact (hSign r h).1.le
  have hAnti (R : ℝ) : AntitoneOn u (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => p r / r ^ 2)
      (convex_Icc _ _) (H R).uContinuous ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => ((H R).uRate r hr).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun r hr => div_nonpos_of_nonpos_of_nonneg (hSign r hr.1).2.le (sq_nonneg r)
  have hSmall (δ : ℝ) (hδ : 0 < δ) : ∃ r > 0, u r < δ := by
    by_contra! hLower
    let r₀ := 4 / δ
    have hr₀ : 0 < r₀ := div_pos (by norm_num) hδ
    have hScale : δ ^ 2 * r₀ ^ 2 = 16 := by
      dsimp only [r₀]
      field_simp [hδ.ne']
      ring
    let C := δ * r₀ ^ 2
    have hC : 0 < C := mul_pos hδ (sq_pos_of_pos hr₀)
    let L := r₀ + (1 - p r₀) / C
    have hp₀ : p r₀ < 0 := (hSign r₀ hr₀).2
    have hrL : r₀ < L := by
      dsimp only [L]
      linarith only [div_pos (show 0 < 1 - p r₀ by linarith) hC]
    have hL : 0 < L := hr₀.trans hrL
    have hMono : MonotoneOn (fun r => p r - C * (r - r₀)) (Icc r₀ L) := by
      have hSubset : Icc r₀ L ⊆ Icc 0 L := Icc_subset_Icc_left hr₀.le
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun r => r ^ 2 * (w r - 1) * u r - C) (convex_Icc _ _)
        (((H L).pContinuous.mono hSubset).sub
          ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)) ?_ ?_
      · rw [interior_Icc]
        intro r hr
        have hr' : r ∈ Ioo 0 L := ⟨hr₀.trans hr.1, hr.2⟩
        have hl := ((hasDerivAt_id r).sub_const r₀).const_mul C
        change HasDerivAt (fun s : ℝ => C * (s - r₀)) (C * 1) r at hl
        rw [mul_one] at hl
        exact (((H L).pRate r hr').sub hl).hasDerivWithinAt
      · rw [interior_Icc]
        intro r hr
        have hrPos := hr₀.trans hr.1
        have hr' : r ∈ Icc 0 L := ⟨hrPos.le, hr.2.le⟩
        have hUδ := hLower r hrPos
        have hw := (H L).potential_lower_decreasing (fun s hs => hU s hs.1) (hAnti L) hr'
        have hpp := mul_le_mul (pow_le_pow_left₀ hδ.le hUδ 2)
          (pow_le_pow_left₀ hr₀.le hr.1.le 2) (sq_nonneg _) (sq_nonneg _)
        rw [hScale] at hpp
        have hW : 1 ≤ w r - 1 := by linarith only [hw, hpp]
        apply sub_nonneg.mpr
        calc
          C = r₀ ^ 2 * 1 * δ := by dsimp only [C]; ring
          _ ≤ r ^ 2 * (w r - 1) * u r := by
            exact mul_le_mul
              (mul_le_mul (pow_le_pow_left₀ hr₀.le hr.1.le 2) hW zero_le_one (sq_nonneg _))
              hUδ hδ.le (mul_nonneg (sq_nonneg _) (zero_le_one.trans hW))
    have h := hMono ⟨le_rfl, hrL.le⟩ ⟨hrL.le, le_rfl⟩ hrL.le
    change p r₀ - C * (r₀ - r₀) ≤ p L - C * (L - r₀) at h
    have hEq : C * (L - r₀) = 1 - p r₀ := by
      dsimp only [L]
      rw [add_sub_cancel_left]
      field_simp [hC.ne']
    rw [sub_self, mul_zero, sub_zero, hEq] at h
    linarith only [h, (hSign L hL).2]
  refine Metric.tendsto_nhds.2 (fun δ hδ => ?_)
  obtain ⟨r, hr, hu⟩ := hSmall δ hδ
  refine eventually_atTop.2 ⟨r, fun s hs => ?_⟩
  have hs₀ := hr.le.trans hs
  have huBound : u s ≤ u r := hAnti s ⟨hr.le, hs⟩ ⟨hs₀, le_rfl⟩ hs
  change dist (u s) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hU s hs₀)]
  exact huBound.trans_lt hu

/-- A regular positive normalized radial solution exists globally,
    decreases, and tends to zero. The potential normalization at
    infinity and quantitative derivative decay are separate bounds. -/
theorem choquard_exists_positive_radial_decay :
    ∃ a ∈ Icc (1 / 2 : ℝ) 501, ∃ t₀ : ℝ, (2 * (2 * (501 : ℝ) ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1 ∧
      (∀ t : ℝ, choquardShotDecreasing a t₀ t) ∧
      Tendsto (fun r => (choquardRadialPath a t₀ r).1) atTop (𝓝 0) := by
  obtain ⟨a, ha, t₀, h₀, hG⟩ := choquard_exists_global_decreasing
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha.1
  have haM : |a| ≤ 501 := by rw [abs_of_pos ha₀]; exact ha.2
  exact ⟨a, ha, t₀, h₀, hG, choquard_decreasing_tends_to_zero a 501 t₀ ha₀
    (by norm_num) haM h₀ hG⟩

end
end C19SchrodingerPoisson
