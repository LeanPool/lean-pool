/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileScaledSpringAnchor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Read the joint scaled spring anchor from a genuine shrinking secant -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

/-- If the exact local derivative is (g^2 D(g,k)), its right secant
over the moving interval ([κ,κ+g^2]), divided by (g^4), converges
to the joint continuous anchor. The mean-value point remains on the
same interval. No separate-uniformity assumption is needed. -/
theorem nativeProfile_moving_spring_secant_tendsto (F D : ℝ × ℝ → ℝ) {κ : ℝ}
    (hD : ContinuousAt D (0, κ))
    (hK : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, κ), 0 < p.1 →
      HasDerivAt (fun k ↦ F (p.1, k)) (p.1 ^ 2 * D p) p.2) :
    Tendsto (fun g ↦ (F (g,κ+g^2)-F (g,κ))/g^4) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (D (0,κ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hV := (Metric.tendsto_nhds.mp hD.tendsto ε hε).and hK
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hr zero_lt_one))]
    with g hg hgr
  change 0 < g at hg
  change g < min r 1 at hgr
  have hg2 : 0 < g^2 := pow_pos hg 2
  have gg : g^2 ≤ g := by nlinarith [hgr.trans_le (min_le_right r 1)]
  have hIn (t : ℝ) (ht : t ∈ Icc κ (κ+g^2)) : (g,t) ∈ Metric.ball (0,κ) r := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hg,
      abs_of_nonneg (sub_nonneg.mpr ht.1),max_lt_iff]
    have hgr' := hgr.trans_le (min_le_left _ _)
    exact ⟨hgr', (by linarith [ht.2,gg] : t-κ ≤ g).trans_lt hgr'⟩
  have d (t : ℝ) (ht : t ∈ Icc κ (κ+g^2)) :
      HasDerivAt (fun k ↦ F (g,k)) (g^2*D (g,t)) t := (hB (hIn t ht)).2 hg
  obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope (fun k ↦ F (g,k))
    (lt_add_of_pos_right κ hg2) (fun k hk ↦ (d k hk).continuousAt.continuousWithinAt)
    (fun k hk ↦ (d k ⟨hk.1.le,hk.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(d t ⟨ht.1.le,ht.2.le⟩).deriv,add_sub_cancel_left] at h
  have he : (F (g,κ+g^2)-F (g,κ))/g^4 = D (g,t) := by
    apply (div_eq_iff (pow_ne_zero 4 hg.ne')).2
    have e := (eq_div_iff hg2.ne').1 h
    rw [← e]
    ring
  rw [he]
  exact (hB (hIn t ⟨ht.1.le,ht.2.le⟩)).1

end C173.Call47
