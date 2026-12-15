/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.ComplexDynamics.Basic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-! # Equicontinuous Bounded -/

@[expose] public section

open Set Metric Function Filter
open scoped Topology Uniformity

namespace ComplexDynamics

/-- A uniformly bounded family of entire functions is equicontinuous on a
smaller disc, as a family of maps to the Riemann sphere. -/
theorem equicontinuousOn_spherical_of_bounded_on_ball
    {F : ℕ → ℂ → ℂ} {a : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hf : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ n z, z ∈ ball a r → ‖F n z‖ ≤ M) :
    EquicontinuousOn (fun n z => (F n z : RiemannSphere))
      (closedBall a (r / 2)) := by
  let K := closedBall a (r / 2)
  have hsub : K ⊆ ball a r := closedBall_subset_ball (half_lt_self hr)
  have hbound (n : ℕ) (x y : K) :
      dist (F n y) (F n x) ≤ (4 * M / r) * dist y x := by
    have hx : dist (x : ℂ) a ≤ r / 2 := x.property
    have hy : dist (y : ℂ) a ≤ r / 2 := y.property
    have ht : ball (x : ℂ) (r / 2) ⊆ ball a r := by
      intro z hz
      exact (dist_triangle z x a).trans_lt (by linarith [mem_ball.mp hz])
    have hd : dist (F n y) (F n x) ≤ 2 * M := by
      calc
        dist (F n y) (F n x) ≤ ‖F n y‖ + ‖F n x‖ := by
          simpa only [dist_eq_norm] using norm_sub_le (F n y) (F n x)
        _ ≤ M + M := add_le_add (hb n y (hsub y.property)) (hb n x (hsub x.property))
        _ = 2 * M := by ring
    by_cases hxy : dist (y : ℂ) x < r / 2
    · have hm : MapsTo (F n) (ball (x : ℂ) (r / 2)) (closedBall (F n x) (2 * M)) := by
        intro z hz
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans (by
          have hz' := hb n z (ht hz)
          have hx' := hb n x (hsub x.property)
          linarith)
      have H := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hf n).differentiableOn.mono ht) hm hxy
      have heq : 2 * M / (r / 2) = 4 * M / r := by field_simp; ring
      simpa only [heq, Subtype.dist_eq] using H
    · have hr' : 0 < 4 * M / r := by positivity
      have hd' : r / 2 ≤ dist (y : ℂ) x := le_of_not_gt hxy
      have H := mul_le_mul_of_nonneg_left hd' hr'.le
      have heq : (4 * M / r) * (r / 2) = 2 * M := by field_simp; ring
      rw [heq] at H
      exact hd.trans H
  have he : Equicontinuous (fun n (z : K) => F n z) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (4 * M / r) * t)
      (by simpa only [mul_zero, id_eq] using (tendsto_const_nhds.mul
        (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)))) _
    intro x y n
    exact hbound n y x
  let B : Set ℂ := closedBall 0 M
  have hmap (n : ℕ) (z : K) : F n z ∈ B := by
    simpa only [B, mem_closedBall, dist_zero_right] using hb n z (hsub z.property)
  have hcont : UniformContinuousOn (fun z : ℂ => (z : RiemannSphere)) B :=
    (isCompact_closedBall 0 M).uniformContinuousOn_of_continuous
      OnePoint.continuous_coe.continuousOn
  have hsphere : Equicontinuous (fun n (z : K) => (F n z : RiemannSphere)) := by
    intro z V hV
    obtain ⟨U, hU, T, hT, hUT⟩ := Filter.mem_inf_iff.mp (hcont hV)
    filter_upwards [he z U hU] with w hw n
    change (F n z, F n w) ∈
      (fun x : ℂ × ℂ => ((x.1 : RiemannSphere), (x.2 : RiemannSphere))) ⁻¹' V
    rw [hUT]
    exact ⟨hw n, hT ⟨hmap n z, hmap n w⟩⟩
  exact (equicontinuous_restrict_iff
    (fun n (z : ℂ) => (F n z : RiemannSphere))).mp hsphere

end ComplexDynamics
