/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Measure

/-! # Sharp page-count volume comparisons for the Euclidean book -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}

theorem volume_low (x : Point N d) (r : ℝ) :
    volume (ball x.flat r) ≤ 2 * μ N d (ball x r) := by
  have b : ball x.flat r ⊆ fold x.idx ⁻¹' ball x r := by
    intro v h
    rw [mem_preimage,mem_ball]
    simpa [fold] using (pair_bound x.idx x.idx v x.flat).trans_lt (mem_ball.mp h)
  refine (measure_mono b).trans ?_
  rw [← Measure.map_apply (fold_cont x.idx).measurable measurableSet_ball,
    fold_volume,add_apply,two_mul]
  exact add_le_add (sheet_le _ _ _) (sheet_le _ _ _)

theorem volume_high (x : Point N d) (r : ℝ) :
    μ N d (ball x r) ≤ N * volume (ball x.flat r) := by
  have b (i : Fin N) : sheet d i (ball x r) ≤ volume (ball x.flat r) := by
    rw [sheet,Measure.map_apply (fold_cont i).measurable measurableSet_ball,half,
      Measure.restrict_apply' (upper_open d).measurableSet]
    apply measure_mono
    rintro u ⟨h,j⟩
    have e := flat_lip.dist_le_mul (fold i u) x
    rw [fold_mem i (show 0 < u.snd from j).le,NNReal.coe_one,one_mul] at e
    exact e.trans_lt h
  rw [μ,Measure.sum_apply _ measurableSet_ball,tsum_fintype]
  exact (Finset.sum_le_sum (fun i _ => b i)).trans_eq (by simp [nsmul_eq_mul])

instance : IsLocallyFiniteMeasure (μ N d) := by
  constructor
  intro x
  exact ⟨_,ball_mem_nhds x one_pos,(volume_high x 1).trans_lt
    (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)⟩

instance : Measure.IsOpenPosMeasure (μ N d) := by
  constructor
  rintro U o ⟨x,h⟩ e
  obtain ⟨r,p,i⟩ := Metric.isOpen_iff.mp o x h
  have j := (volume_low x r).trans (mul_le_mul_right (measure_mono i) 2)
  rw [e,mul_zero] at j
  exact (isOpen_ball.measure_pos volume ⟨x.flat,mem_ball_self p⟩).not_ge j

theorem rank (d : ℕ) : Module.finrank ℝ (Flat d) = d+1 := by
  rw [(prodContinuousLinearEquiv 2 ℝ (Base d) ℝ).toLinearEquiv.finrank_eq,Module.finrank_prod]
  simp [Base]

theorem ahlfors (x : Point N d) (p : 0 < r) :
    let V := ENNReal.ofReal (r^(d+1)) * volume (ball (0 : Flat d) 1)
    V ≤ 2 * μ N d (ball x r) ∧ μ N d (ball x r) ≤ N * V := by
  have e := volume.addHaar_ball_of_pos x.flat p
  rw [rank] at e
  exact ⟨e.symm.trans_le (volume_low x r),(volume_high x r).trans_eq (by rw [e])⟩

end
end LiYau.Book
