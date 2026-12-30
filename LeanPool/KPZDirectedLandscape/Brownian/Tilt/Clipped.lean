/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment
import all LeanPool.KPZDirectedLandscape.Brownian.Tilt.CellDensity

/-! The full-path endpoint tilt with separate outward drifts up to the clipping radius. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

/-- Add separate outward drifts up to radius `R` and keep each added height constant beyond `R`. -/
@[expose] def addClippedDrifts (R : ℝ≥0) (mLeft mRight : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => f t + (mLeft * min (R : ℝ) (max 0 (-t)) + mRight * min (R : ℝ) (max 0 t)), by
    apply f.continuous.add
    exact (continuous_const.mul (continuous_const.min (continuous_const.max continuous_neg))).add
      (continuous_const.mul (continuous_const.min (continuous_const.max continuous_id)))⟩

theorem measurable_addClippedDrifts (R : ℝ≥0) (mLeft mRight : ℝ) :
    Measurable (addClippedDrifts R mLeft mRight) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (ContinuousMap.measurable_eval t).add measurable_const

private def clippedSlope {n : ℕ} (l z r : Fin (n + 1)) (mLeft mRight : ℝ) (i : Fin n) : ℝ :=
  if l.val ≤ i.val ∧ i.val < z.val then -mLeft
  else if z.val ≤ i.val ∧ i.val < r.val then mRight
  else 0

private theorem clipped_increment {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : Monotone p)
    {R : ℝ≥0} {l z r : Fin (n + 1)} (hl : p l = -(R : ℝ)) (hz : p z = 0)
    (hr : p r = R) (hlz : l ≤ z) (mLeft mRight : ℝ) (f : C(ℝ, ℝ)) (i : Fin n) :
    tiltIncrements p (addClippedDrifts R mLeft mRight f) i =
      tiltIncrements p f i + clippedSlope l z r mLeft mRight i * tiltGap p i := by
  let shift (t : ℝ) : ℝ :=
    mLeft * min (R : ℝ) (max 0 (-t)) + mRight * min (R : ℝ) (max 0 t)
  have hextLeft (t : ℝ) (ht : t ≤ -(R : ℝ)) : shift t = mLeft * R := by
    have ht₀ : t ≤ 0 := ht.trans (neg_nonpos.mpr R.val_nonneg)
    have hRt : (R : ℝ) ≤ -t := le_neg_of_le_neg ht
    simp [shift, max_eq_right (neg_nonneg.mpr ht₀), min_eq_left hRt, max_eq_left ht₀]
  have hintLeft (t : ℝ) (h₁ : -(R : ℝ) ≤ t) (h₂ : t ≤ 0) : shift t = mLeft * (-t) := by
    have htR : -t ≤ (R : ℝ) := by linarith only [h₁]
    simp [shift, max_eq_right (neg_nonneg.mpr h₂), min_eq_right htR, max_eq_left h₂]
  have hintRight (t : ℝ) (h₁ : 0 ≤ t) (h₂ : t ≤ R) : shift t = mRight * t := by
    simp [shift, max_eq_left (neg_nonpos.mpr h₁), max_eq_right h₁,
      min_eq_right h₂]
  have hextRight (t : ℝ) (ht : (R : ℝ) ≤ t) : shift t = mRight * R := by
    have ht₀ := R.val_nonneg.trans ht
    simp [shift, max_eq_left (neg_nonpos.mpr ht₀), max_eq_right ht₀,
      min_eq_left ht]
  change f (p i.succ) + shift (p i.succ) - (f (p i.castSucc) + shift (p i.castSucc)) =
    f (p i.succ) - f (p i.castSucc) + clippedSlope l z r mLeft mRight i * tiltGap p i
  rw [coe_tiltGap hp]
  by_cases hiL : i.val < l.val
  · have hs : p i.succ ≤ -(R : ℝ) := hl ▸ hp (show i.succ ≤ l from hiL)
    have hc : p i.castSucc ≤ -(R : ℝ) := hl ▸ hp (show i.castSucc ≤ l from hiL.le)
    have hiZ : i.val < z.val := hiL.trans_le hlz
    rw [hextLeft _ hs, hextLeft _ hc]
    simp [clippedSlope, Nat.not_le.mpr hiL, Nat.not_le.mpr hiZ]
  · have hL : l.val ≤ i.val := Nat.le_of_not_gt hiL
    by_cases hiZ : i.val < z.val
    · have hcs : -(R : ℝ) ≤ p i.castSucc := hl ▸ hp (show l ≤ i.castSucc from hL)
      have hsc : p i.succ ≤ 0 := hz ▸ hp (show i.succ ≤ z from hiZ)
      have hcc : p i.castSucc ≤ 0 := hz ▸ hp (show i.castSucc ≤ z from hiZ.le)
      have hss : -(R : ℝ) ≤ p i.succ := hl ▸ hp (show l ≤ i.succ from hL.trans (Nat.le_succ _))
      rw [hintLeft _ hss hsc, hintLeft _ hcs hcc]
      simp only [clippedSlope, hL, hiZ, and_self, ite_true]
      ring
    · have hZ : z.val ≤ i.val := Nat.le_of_not_gt hiZ
      by_cases hiR : i.val < r.val
      · have hcs : 0 ≤ p i.castSucc := hz ▸ hp (show z ≤ i.castSucc from hZ)
        have hsc : p i.succ ≤ R := hr ▸ hp (show i.succ ≤ r from hiR)
        have hcc : p i.castSucc ≤ R := hr ▸ hp (show i.castSucc ≤ r from hiR.le)
        have hss : 0 ≤ p i.succ := hz ▸ hp (show z ≤ i.succ from hZ.trans (Nat.le_succ _))
        rw [hintRight _ hss hsc, hintRight _ hcs hcc]
        simp only [clippedSlope, hiZ, and_false, ite_false, hZ, hiR, and_self, ite_true]
        ring
      · have hR : r.val ≤ i.val := Nat.le_of_not_gt hiR
        have hc : (R : ℝ) ≤ p i.castSucc := hr ▸ hp (show r ≤ i.castSucc from hR)
        have hs : (R : ℝ) ≤ p i.succ := hr ▸ hp (show r ≤ i.succ from hR.trans (Nat.le_succ _))
        rw [hextRight _ hs, hextRight _ hc]
        simp [clippedSlope, hiZ, hiR]

private theorem map_clipped_cells {W : PathLaw} (hW : isTwoSidedWiener₂ W)
    {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : Monotone p)
    {R : ℝ≥0} {l z r : Fin (n + 1)} (hl : p l = -(R : ℝ)) (hz : p z = 0)
    (hr : p r = R) (hlz : l ≤ z) (mLeft mRight : ℝ) :
    (W : Measure C(ℝ, ℝ)).map (tiltIncrements p ∘ addClippedDrifts R mLeft mRight) =
      Measure.pi (fun i => gaussianReal
        (clippedSlope l z r mLeft mRight i * tiltGap p i) (2 * tiltGap p i)) := by
  let d (i : Fin n) := clippedSlope l z r mLeft mRight i * tiltGap p i
  let translate (i : Fin n) (x : ℝ) := x + d i
  let shift (w : Fin n → ℝ) (i : Fin n) := translate i (w i)
  have ht (i : Fin n) : Measurable (translate i) := measurable_id.add measurable_const
  have hs : Measurable shift := Measurable.of_eval fun i => (ht i).comp (measurable_pi_apply i)
  have he : tiltIncrements p ∘ addClippedDrifts R mLeft mRight = shift ∘ tiltIncrements p :=
    funext fun f => funext (clipped_increment hp hl hz hr hlz mLeft mRight f)
  have hc := map_tiltIncrements hW p hp
  simp only [zero_mul] at hc
  rw [he, ← Measure.map_map hs (measurable_tiltIncrements p), hc]
  change (Measure.pi (fun i => gaussianReal 0 (2 * tiltGap p i))).map
    (fun w i => translate i (w i)) = _
  rw [Measure.pi_map_pi (fun i => (ht i).aemeasurable)]
  congr 1
  funext i
  simp only [translate, gaussianReal_map_add_const, zero_add, d]

private theorem clipped_exponent {n : ℕ} {l z r : Fin (n + 1)}
    (hlz : l ≤ z) (hzr : z ≤ r) (mLeft mRight : ℝ) (w g : Fin n → ℝ) :
    (∑ i, (clippedSlope l z r mLeft mRight i / 2 * w i -
      clippedSlope l z r mLeft mRight i ^ 2 * g i / 4)) =
      (-mLeft / 2 * (tiltPrefix w z - tiltPrefix w l) -
        mLeft ^ 2 / 4 * (tiltPrefix g z - tiltPrefix g l)) +
      (mRight / 2 * (tiltPrefix w r - tiltPrefix w z) -
        mRight ^ 2 / 4 * (tiltPrefix g r - tiltPrefix g z)) := by
  simp only [← tiltPrefix_interval w l z hlz, ← tiltPrefix_interval w z r hzr,
    ← tiltPrefix_interval g l z hlz, ← tiltPrefix_interval g z r hzr, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hiL : l.val ≤ i.val ∧ i.val < z.val
  · have hiR : ¬(z.val ≤ i.val ∧ i.val < r.val) := fun h => hiL.2.not_ge h.1
    simp only [clippedSlope, hiL, hiR, and_self, ite_true, ite_false, mul_zero, sub_self, add_zero]
    ring
  · by_cases hiR : z.val ≤ i.val ∧ i.val < r.val
    · simp only [clippedSlope, hiL, hiR, and_self, ite_false, ite_true, mul_zero, sub_self,
      zero_add]
      ring
    · simp [clippedSlope, hiL, hiR]

private theorem clipped_cell_weights {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : Monotone p)
    {R : ℝ≥0} {l z r : Fin (n + 1)} (hl : p l = -(R : ℝ)) (hz : p z = 0)
    (hr : p r = R) (hlz : l ≤ z) (hzr : z ≤ r) (mLeft mRight : ℝ)
    (f : C(ℝ, ℝ)) (hf : f 0 = 0) :
    (∏ i, cellWeight (tiltGap p i) (clippedSlope l z r mLeft mRight i) (tiltIncrements p f i)) =
      ENNReal.ofReal (Real.exp (mLeft / 2 * f (-(R : ℝ)) + mRight / 2 * f R -
        (mLeft ^ 2 + mRight ^ 2) * R / 4)) := by
  simp only [cellWeight, tiltIncrements, coe_tiltGap hp]
  rw [ofReal_exp_sum_cells, clipped_exponent hlz hzr]
  have hprefix (j : Fin (n + 1)) :
      tiltPrefix (fun i => f (p i.succ) - f (p i.castSucc)) j = f (p j) - f (p 0) :=
    tiltPrefix_sub (f ∘ p) j
  simp only [hprefix, tiltPrefix_sub, hl, hz, hr, hf]
  congr 2
  ring

theorem map_addClippedDrifts_eq_withDensity {W : PathLaw} (hW : isTwoSidedWiener₂ W)
    (R : ℝ≥0) (mLeft mRight : ℝ) :
    (W : Measure C(ℝ, ℝ)).map (addClippedDrifts R mLeft mRight) =
      (W : Measure C(ℝ, ℝ)).withDensity (fun f =>
        ENNReal.ofReal (Real.exp (mLeft / 2 * f (-(R : ℝ)) + mRight / 2 * f R -
          (mLeft ^ 2 + mRight ^ 2) * R / 4))) := by
  classical
  let d (f : C(ℝ, ℝ)) := ENNReal.ofReal (Real.exp
    (mLeft / 2 * f (-(R : ℝ)) + mRight / 2 * f R - (mLeft ^ 2 + mRight ^ 2) * R / 4))
  have hd : Measurable d :=
    (((measurable_const.mul (ContinuousMap.measurable_eval _)).add
      (measurable_const.mul (ContinuousMap.measurable_eval _))).sub
      measurable_const).exp.ennreal_ofReal
  let F := addClippedDrifts R mLeft mRight
  have hF : Measurable F := measurable_addClippedDrifts R mLeft mRight
  have : IsProbabilityMeasure ((W : Measure C(ℝ, ℝ)).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  change _ = (W : Measure C(ℝ, ℝ)).withDensity d
  apply eq_of_tilt_lintegrals
  intro k a g hg
  let J := insert (-(R : ℝ)) (insert 0 (insert (R : ℝ) (Finset.univ.image a)))
  obtain ⟨n, p, hp⟩ := exists_tilt_partition J (Finset.insert_nonempty _ _)
  have hindex (x : ℝ) (hx : x ∈ J) : ∃ i, p i = x :=
    show x ∈ range p from hp.symm ▸ hx
  obtain ⟨l, hl⟩ := hindex _ (Finset.mem_insert_self _ _)
  obtain ⟨z, hz⟩ := hindex _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨r, hr⟩ := hindex _ (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hlz : l ≤ z := p.le_iff_le.mp (by rw [hl, hz]; exact neg_nonpos.mpr R.val_nonneg)
  have hzr : z ≤ r := p.le_iff_le.mp (by rw [hz, hr]; exact R.val_nonneg)
  have ha (i : Fin k) : ∃ j, p j = a i :=
    hindex _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
  choose ix hix using ha
  let read (w : Fin n → ℝ) (i : Fin k) := tiltPrefix w (ix i) - tiltPrefix w z
  have hread : Measurable read := Measurable.of_eval fun i =>
    (measurable_tiltPrefix (ix i)).sub (measurable_tiltPrefix z)
  have hcoords (f : C(ℝ, ℝ)) (hf : f 0 = 0) :
      read (tiltIncrements p f) = fun i => f (a i) := by
    funext i
    change tiltPrefix (fun j => (f ∘ p) j.succ - (f ∘ p) j.castSucc) (ix i) -
      tiltPrefix (fun j => (f ∘ p) j.succ - (f ∘ p) j.castSucc) z = f (a i)
    rw [tiltPrefix_sub, tiltPrefix_sub]
    simp only [Function.comp_apply, hix, hz, hf, zero_sub, sub_neg_eq_add,
      sub_add_cancel]
  let test (f : C(ℝ, ℝ)) := g (fun i => f (a i))
  have ht : Measurable test := hg.comp (Measurable.of_eval fun i => ContinuousMap.measurable_eval _)
  change (∫⁻ f, test f ∂(W : Measure C(ℝ, ℝ)).map F) =
    ∫⁻ f, test f ∂((W : Measure C(ℝ, ℝ)).withDensity d)
  rw [lintegral_map ht hF, lintegral_withDensity_eq_lintegral_mul _ hd ht]
  have he := lintegral_tilt_cells hW p p.monotone (clippedSlope l z r mLeft mRight)
    ((measurable_tiltIncrements p).comp hF)
    (map_clipped_cells hW p.monotone hl hz hr hlz mLeft mRight) (hg.comp hread)
  refine (lintegral_congr_ae ?_).trans (he.trans (lintegral_congr_ae ?_))
  · filter_upwards [hW.1] with f hf
    have hF₀ : F f 0 = 0 := by
      change f 0 + (mLeft * min (R : ℝ) (max 0 (-0)) + mRight * min (R : ℝ) (max 0 0)) = 0
      simp [hf]
    change g (fun i => F f (a i)) = g (read (tiltIncrements p (F f)))
    rw [hcoords _ hF₀]
  · filter_upwards [hW.1] with f hf
    rw [clipped_cell_weights p.monotone hl hz hr hlz hzr mLeft mRight f hf]
    change d f * g (read (tiltIncrements p f)) = d f * g (fun i => f (a i))
    rw [hcoords f hf]

end KPZDirectedLandscape.Brownian
