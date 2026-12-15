/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofPlane
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Original plane pressure from the rescaled nonnegative roofs -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Pointwise Topology
namespace C181Broader

/-- Centered physical-body version of the squeeze (46). Its limit
input is precisely the original angular pressure in Eq. (16), not
a free abstract limit disconnected from the determinant. The output
serves any witnesses of the actual filled interior roofs. -/
theorem cor3_negative_roof_decompactifies_centered {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (hF : IsCompact F) (cF : Convex ℝ F) {ρ : ℝ} (hρ : 0 < ρ)
    (insideF : Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ F)
    {u P : ℝ} (hu : 0 ≤ u)
    (hP : Tendsto (fun R : ℝ ↦ -Real.log
      (eq10AngularSeries F (R • A) (Real.exp (-(u * R)))) / R^(d + 1)) atTop (𝓝 P)) :
    ∃ s₀ > 0,
      (∀ s ∈ Ioo 0 s₀, ∃ g, Cor3PhysicalRoof A F s u g) ∧
      (∀ g : ℝ → (Fin d → ℝ) → ℝ,
        (∀ s ∈ Ioo 0 s₀, Cor3PhysicalRoof A F s u (g s)) →
        Tendsto (fun s ↦ (2 : ℝ) * (∫ x, g s x ∂volume) / s^(d + 1))
          (𝓝[>] (0 : ℝ)) (𝓝 P)) := by
  let a (R : ℝ) := -Real.log (eq10AngularSeries F (R • A) (Real.exp (-(u * R))))
  have ha (R : ℝ) (hR : 1 ≤ R) :
      IsEq10SpatialAction (eq10PlaneInside F (R • A)) (Real.exp (-(u * R))) (a R) :=
    (cor3_actual_compact_angular_action hd A F hA hF hR
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hu (zero_le_one.trans hR)))⟩).2
  obtain ⟨b, hb, s₁, hs₁, grid⟩ :=
    cor3_negative_field_torus_plane_caps hd A F hA hF cF hρ insideF hu a ha hP
  have zeroF : 0 ∈ F := insideF (Metric.mem_closedBall_self hρ.le)
  obtain ⟨M₀, hM₀⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have body (x : PhysicalSpace d) (hx : x ∈ A) : ‖x‖ ≤ M := by
    have h : ‖x‖ ≤ M₀ := by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hM₀ hx
    exact h.trans (le_max_right _ _)
  let s₀ := min s₁ (min (1 / (2 * b)) (Real.pi / (4 * M)))
  have s₀p : 0 < s₀ := lt_min hs₁ (lt_min (by positivity) (by positivity))
  have piSmall {s : ℝ} (hs : s ∈ Ioo 0 s₀) : s * M ≤ Real.pi / 4 := by
    have hs' : s < Real.pi / (4 * M) :=
      hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h := (lt_div_iff₀ (by positivity : 0 < 4 * M)).mp hs'
    nlinarith only [h]
  refine ⟨s₀, s₀p, ?_, ?_⟩
  · intro s hs
    obtain ⟨g, _, _, h, _⟩ := cor3_negative_fixed_cell_in_physical_chart hd A F hA cA hF cF hs.1 hu
      body (piSmall hs)
    exact ⟨g, h⟩
  · intro g hG
    let B (s : ℝ) := (2 : ℝ) * (∫ x, g s x ∂volume) / s^(d + 1)
    have bridge (s : ℝ) (hs : s ∈ Ioo 0 s₀) :
        P ≤ B s ∧ (1-b * s)^(d + 1) * B s ≤ P := by
      have sb : b * s < 1 := by
        have hs' : s < 1 / (2 * b) := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * b)).mp hs'
        nlinarith only [h]
      have lpos : 0 < 1-b * s := sub_pos.mpr sb
      have lsmall : 1-b * s ≤ 1 := sub_le_self _ (mul_nonneg hb.le hs.1.le)
      let Fm := (1-b * s) • F
      obtain ⟨gm, Km, am, hm, km, actm, lm⟩ := cor3_negative_fixed_cell_in_physical_chart hd A Fm
        hA cA (hF.smul _) (cF.smul _) hs.1 hu body (piSmall hs)
      have bdm := (cor3_negative_physical_roof_dilate_bounds hd A F hA cA hF cF zeroF
        hs.1 hu lpos body (piSmall hs) (hG s hs) hm).1 lsmall
      have bounds (α : ℝ) (hα : 0 < α) :
          (1-b * s)^(d + 1) * B s ≤ P ∧ P ≤ (1 + α)^(d + 1) * B s := by
        let Fp := (1 + α) • F
        have ppos : 0 < 1 + α := by positivity
        have pone : 1 ≤ 1 + α := le_add_of_nonneg_right hα.le
        obtain ⟨gp, Kp, ap, hp, kp, actp, lp⟩ := cor3_negative_fixed_cell_in_physical_chart hd A Fp
          hA cA (hF.smul _) (cF.smul _) hs.1 hu body (piSmall hs)
        have bdp := (cor3_negative_physical_roof_dilate_bounds hd A F hA cA hF cF zeroF
          hs.1 hu ppos body (piSmall hs) (hG s hs) hp).2 pone
        obtain ⟨lo, hi⟩ := grid s hs.1 (hs.2.trans_le (min_le_left _ _)) α hα
          Km Kp am ap km kp actm actp lm lp
        have den : 0 ≤ s^(d + 1) := pow_nonneg hs.1.le _
        have Q (c I : ℝ) : c * ((2 : ℝ) * I / s^(d + 1)) = 2 * (c * I) / s^(d + 1) := by ring
        exact ⟨by
          dsimp only [B]
          rw [Q]
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bdm (by norm_num))
            den).trans lo,
          by
            dsimp only [B]
            rw [Q]
            exact hi.trans
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bdp (by norm_num)) den)⟩
      have R : Tendsto (fun α : ℝ ↦ (1 + α)^(d + 1) * B s) (𝓝[>] (0 : ℝ)) (𝓝 (B s)) := by
        have hc : Tendsto (fun α : ℝ ↦ (1 + α)^(d + 1) * B s) (𝓝 (0 : ℝ)) (𝓝 (B s)) := by
          have hh : Continuous (fun α : ℝ ↦ (1 + α)^(d + 1) * B s) :=
            (((continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ))).add continuous_id).pow
              (d + 1)).mul_const (B s)
          have hh' := hh.continuousAt (x := (0 : ℝ))
          change Tendsto _ (𝓝 (0 : ℝ)) (𝓝 ((1 + (0 : ℝ))^(d + 1) * B s)) at hh'
          simpa only [add_zero, one_pow, one_mul] using hh'
        exact hc.mono_left nhdsWithin_le_nhds
      have αp : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := self_mem_nhdsWithin
      have lo : P ≤ B s :=
        le_of_tendsto_of_tendsto tendsto_const_nhds R (αp.mono (fun α h ↦ (bounds α h).2))
      exact ⟨lo, (bounds 1 zero_lt_one).1⟩
    have at0 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 s₀ := by
      have hp : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
      have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < s₀ :=
        nhdsWithin_le_nhds (Iio_mem_nhds s₀p)
      exact hp.and hsmall
    have a0 : Tendsto (fun s : ℝ ↦ (1-b * s)^(d + 1)) (𝓝 (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ ↦ (1-b * s)^(d + 1)) :=
        (((continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ))).sub
          (continuous_id.const_mul b)).pow (d + 1))
      have hc' := hc.continuousAt (x := (0 : ℝ))
      change Tendsto _ (𝓝 (0 : ℝ)) (𝓝 ((1-b * 0)^(d + 1))) at hc'
      simpa only [mul_zero, sub_zero, one_pow] using hc'
    have up : Tendsto (fun s : ℝ ↦ P / (1-b * s)^(d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 P) := by
      have ht := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ P) (𝓝[>] (0 : ℝ)) (𝓝 P)).div
        (a0.mono_left nhdsWithin_le_nhds) one_ne_zero
      change Tendsto (fun s : ℝ ↦ P / (1-b * s)^(d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (P / 1)) at ht
      simpa only [div_one] using ht
    change Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 P)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    · exact at0.mono (fun s hs ↦ (bridge s hs).1)
    · filter_upwards [at0] with s hs
      have h1 : b * s < 1 := by
        have hs' : s < 1 / (2 * b) := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * b)).mp hs'
        nlinarith only [h]
      apply (le_div_iff₀ (pow_pos (sub_pos.mpr h1) _)).2
      rw [mul_comm]
      exact (bridge s hs).2

end C181Broader
