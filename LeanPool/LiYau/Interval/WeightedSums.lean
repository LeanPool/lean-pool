/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Match

/-! # Weighted Riemann identity in local energy -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

theorem weighted_sums {I : Set ℝ} {B : Set X} {u ut : ℝ → X → ℝ} {g : ℝ → F}
    (hi : IsOpen I) (ho : IsOpen B) (hc : ContDiffOn ℝ ∞ g I)
    (hu : ∀ t ∈ I, Matches B (g t) (u t)) (hd : ∀ t ∈ I, Matches B (deriv g t) (ut t))
    (θ s h : ℝ) (hh : 0 < h) (hs : Icc (s - h) s ⊆ I) :
    Tendsto (fun n : ℕ => ∫⁻ y in B, ENNReal.ofReal (gamma (fun y => u s y -
      Real.exp (-(θ * h)) * u (s - h) y - ∑ i ∈ Finset.range n, h / n *
        Real.exp (-(θ * (((i : ℝ) + 1) * h / n))) *
          (ut (s - ((i : ℝ) + 1) * h / n) y + θ * u (s - ((i : ℝ) + 1) * h / n) y)) y) ∂volume)
      atTop (𝓝 0) := by
  let w := fun r => Real.exp (-(θ*r))
  let d := fun r => w r • (deriv g (s-r) + θ • g (s-r))
  let f := fun r => -(w r • g (s-r))
  have hm : MapsTo (fun r => s-r) (Icc 0 h) I :=
    fun r hr => hs ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have H : ∀ r ∈ Icc 0 h, HasDerivAt f (d r) r := by
    intro r hr
    have hg := ((hc.differentiableOn (by simp)).differentiableAt
      (hi.mem_nhds (hm hr))).hasDerivAt
    have hw : HasDerivAt w (w r * (-θ)) r := by
      simpa only [w,mul_one,Pi.neg_apply] using (((hasDerivAt_id' r).const_mul θ).neg.exp)
    refine (hw.fun_smul (hg.comp_const_sub s r)).neg.congr_deriv ?_
    unfold d
    rw [mul_smul,neg_smul,smul_neg,smul_neg,smul_add]
    abel
  have D : ContinuousOn d (Icc 0 h) := by
    have cd := (hc.deriv_of_isOpen hi (m := ∞) (by simp)).continuousOn
    have c : ContinuousOn (fun r => s-r) (Icc 0 h) := by fun_prop
    have cw : Continuous w := by unfold w; fun_prop
    intro r hr
    exact (cw.continuousWithinAt).smul (((cd.comp c hm) r hr).add
      ((continuousWithinAt_const (b := θ)).smul ((hc.continuousOn.comp c hm) r hr)))
  refine Matches.energy_limit ho ?_ (right_sums hh H D)
  intro n
  have he : f h - f 0 = g s - w h • g (s-h) := by simp [f,w]; abel
  rw [he]
  refine ((hu s (hs ⟨by linarith,le_rfl⟩)).sub
    ((hu (s-h) (hs ⟨le_rfl,by linarith⟩)).smul (w h))).sub ?_
  apply Matches.sum
  intro i hi'
  let r := ((i:ℝ)+1)*h/n
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt (Finset.mem_range.mp hi'))
  have hr : r ∈ Icc 0 h := by
    refine ⟨by unfold r; positivity,(div_le_iff₀ hn).mpr ?_⟩
    rw [mul_comm h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hi') hh.le
  have H' := (((hd _ (hm hr)).add ((hu _ (hm hr)).smul θ)).smul (h/n*w r))
  rw [mul_smul] at H'
  exact H'

end LiYau.Interval
