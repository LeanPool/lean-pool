/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardDecay

/-! # The normalized potential eventually exceeds one -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set
noncomputable section

/-- A positive globally decreasing shot generates a strictly positive
    exterior potential gap. If the potential stayed below one, negative
    matter flux forces a (1/r) matter lower bound, and the resulting
    Poisson potential grows at least logarithmically. -/
theorem choquard_global_eventual_potential_gap (a M t₀ : ℝ) (_ha₀ : 0 < a)
    (hM : 1 ≤ M) (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hGlobal : ∀ t : ℝ, choquardShotDecreasing a t₀ t) :
    ∃ R > 0, ∃ γ > 0, ∀ r ≥ R, 1 + γ ≤ (choquardRadialPath a t₀ r).2.1 := by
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
  have hW : ∃ R > 0, 1 < w R := by
    by_contra! hBad
    let C := -p 1
    have hC : 0 < C := neg_pos.mpr (hSign 1 (by norm_num)).2
    have hpAnti (R : ℝ) : AntitoneOn p (Icc 0 R) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => r ^ 2 * (w r - 1) * u r)
        (convex_Icc _ _) (H R).pContinuous ?_ ?_
      · rw [interior_Icc]
        exact fun r hr => ((H R).pRate r hr).hasDerivWithinAt
      · rw [interior_Icc]
        intro r hr
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (hBad r hr.1)))
          (hSign r hr.1).1.le
    have hU (r : ℝ) (hr : 1 ≤ r) : C / (2 * r) ≤ u r := by
      have hr₀ : 0 < r := zero_lt_one.trans_le hr
      have hrr : r ≤ 2 * r := by linarith
      have hSub : Icc r (2 * r) ⊆ Icc 0 (2 * r) := Icc_subset_Icc_left hr₀.le
      have hSubC : ContinuousOn (fun s => C / s) (Icc r (2 * r)) :=
        continuousOn_const.div continuous_id.continuousOn
          (fun s hs => (hr₀.trans_le hs.1).ne')
      have hf : AntitoneOn (fun s => u s - C / s) (Icc r (2 * r)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => (p s + C) / s ^ 2)
          (convex_Icc _ _) (((H (2 * r)).uContinuous.mono hSub).sub hSubC) ?_ ?_
        · rw [interior_Icc]
          intro s hs
          have hs₀ := hr₀.trans hs.1
          have h := ((H (2 * r)).uRate s ⟨hs₀, hs.2⟩).sub
            ((hasDerivAt_const s C).div (hasDerivAt_id s) hs₀.ne')
          change HasDerivAt (fun v => u v - C / v)
            (p s / s ^ 2 - (0 * s - C * 1) / s ^ 2) s at h
          have heq : p s / s ^ 2 - (0 * s - C * 1) / s ^ 2 = (p s + C) / s ^ 2 := by ring
          exact (heq ▸ h).hasDerivWithinAt
        · rw [interior_Icc]
          intro s hs
          have h1s : 1 ≤ s := hr.trans hs.1.le
          have hp := hpAnti (2 * r) ⟨by norm_num, h1s.trans hs.2.le⟩
            ⟨(hr₀.trans hs.1).le, hs.2.le⟩ h1s
          apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
          dsimp only [C]
          linarith only [hp]
      have h := hf ⟨le_rfl, hrr⟩ ⟨hrr, le_rfl⟩ hrr
      change u (2 * r) - C / (2 * r) ≤ u r - C / r at h
      have heq : C / r - C / (2 * r) = C / (2 * r) := by
        field_simp [hr₀.ne']
        ring
      have hu := (hSign (2 * r) (by positivity)).1
      linarith only [h, heq, hu]
    let K := (C / 2) ^ 2
    have hK : 0 < K := sq_pos_of_pos (by positivity)
    have hQ (r : ℝ) (hr : 1 ≤ r) : K * (r - 1) ≤ q r := by
      have hSub : Icc 1 r ⊆ Icc 0 r := Icc_subset_Icc_left zero_le_one
      have hf : MonotoneOn (fun s => q s - K * (s - 1)) (Icc 1 r) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => s ^ 2 * (u s) ^ 2 - K)
          (convex_Icc _ _) (((H r).qContinuous.mono hSub).sub
            ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)) ?_ ?_
        · rw [interior_Icc]
          intro s hs
          have hl := ((hasDerivAt_id s).sub_const 1).const_mul K
          change HasDerivAt (fun t : ℝ => K * (t - 1)) (K * 1) s at hl
          rw [mul_one] at hl
          exact (((H r).qRate s ⟨zero_lt_one.trans hs.1, hs.2⟩).sub hl).hasDerivWithinAt
        · rw [interior_Icc]
          intro s hs
          have hs₀ := zero_lt_one.trans hs.1
          have hu := (div_le_iff₀ (show 0 < 2 * s by positivity)).mp (hU s hs.1.le)
          have hh : C / 2 ≤ s * u s := by linarith only [hu]
          have hl := pow_le_pow_left₀ (show 0 ≤ C / 2 by positivity) hh 2
          rw [mul_pow] at hl
          exact sub_nonneg.mpr hl
      have ht := hf ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
      change q 1 - K * ((1 : ℝ) - 1) ≤ q r - K * (r - 1) at ht
      have hp := (H r).potential_flux_nonneg ⟨zero_le_one, hr⟩
      linarith only [ht, hp]
    let D := K / 2
    have hD : 0 < D := by positivity
    have hBad₂ : w 2 ≤ 1 := hBad 2 (by norm_num)
    let L := Real.exp (Real.log 2 + (2 - w 2) / D)
    have hL : 2 < L := by
      rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ))]
      apply Real.exp_lt_exp.mpr
      have hPos := div_pos (show 0 < 2 - w 2 by linarith) hD
      linarith only [hPos]
    have hMon : MonotoneOn (fun s => w s - D * Real.log s) (Icc 2 L) := by
      have hSub : Icc 2 L ⊆ Icc 0 L := Icc_subset_Icc_left (by norm_num)
      have hLog : ContinuousOn Real.log (Icc 2 L) :=
        fun s hs => (Real.continuousAt_log (by linarith only [hs.1])).continuousWithinAt
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => q s / s ^ 2 - D / s)
        (convex_Icc _ _) (((H L).wContinuous.mono hSub).sub
          (continuousOn_const.mul hLog)) ?_ ?_
      · rw [interior_Icc]
        intro s hs
        have hs₀ : 0 < s := (by norm_num : (0 : ℝ) < 2).trans hs.1
        have hl := (Real.hasDerivAt_log hs₀.ne').const_mul D
        rw [← div_eq_mul_inv] at hl
        exact (((H L).wRate s ⟨hs₀, hs.2⟩).sub hl).hasDerivWithinAt
      · rw [interior_Icc]
        intro s hs
        have hs₀ : 0 < s := (by norm_num : (0 : ℝ) < 2).trans hs.1
        have hBounds := hQ s (by linarith only [hs.1])
        have hLower : D * s ≤ q s := by
          have hh := mul_le_mul_of_nonneg_left (show s / 2 ≤ s - 1 by linarith only [hs.1]) hK.le
          dsimp only [D]
          linarith only [hBounds, hh]
        apply sub_nonneg.mpr
        apply (le_div_iff₀ (sq_pos_of_pos hs₀)).mpr
        convert hLower using 1
        field_simp [hs₀.ne']
    have hw := hMon ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩ hL.le
    change w 2 - D * Real.log 2 ≤ w L - D * Real.log L at hw
    have hEq : D * Real.log L = D * Real.log 2 + (2 - w 2) := by
      dsimp only [L]
      rw [Real.log_exp, mul_add]
      field_simp [hD.ne']
    rw [hEq] at hw
    have hBadL := hBad L (by linarith only [hL])
    linarith only [hw, hBadL]
  obtain ⟨R, hR, hw⟩ := hW
  refine ⟨R, hR, w R - 1, sub_pos.mpr hw, fun r hr => ?_⟩
  have h := (H r).potential_monotone ⟨hR.le, hr⟩ ⟨hR.le.trans hr, le_rfl⟩ hr
  change 1 + (w R - 1) ≤ w r
  linarith only [h]

end
end C19SchrodingerPoisson
