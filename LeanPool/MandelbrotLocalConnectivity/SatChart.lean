/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CriticalOrbit
public import LeanPool.MandelbrotLocalConnectivity.Chart

/-! # [Jas26b, Theorem 2.1] from its two halves

`theorem_2_1`: if the multiplier charts extend to a disk of radius `r₁` around the root `μ = 1`
(Theorem A.1), they extend to `D(0, 1 + κ)`, injectively on
every `D(ξ, κ)`, `|ξ| = 1`, with `κ` depending on `r₁` only. Away from the root this is [Jas26d,
Theorem 1.3], proved in `MLC/CriticalOrbit.lean` and
`MLC/NoTwins.lean` from the uniformization theorem and Schottky's theorem. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Quad

namespace MLC.SatChart

/-- `ψ` extends holomorphically to `𝔻 ∪ D(ξ, r)`, injectively on `D(ξ, r)` -/
def ExtAt (ψ : ℂ → ℂ) (ξ : ℂ) (r : ℝ) : Prop :=
  ∃ Ψ : ℂ → ℂ,
    DifferentiableOn ℂ Ψ (ball 0 1 ∪ ball ξ r) ∧ EqOn Ψ ψ (ball 0 1) ∧ InjOn Ψ (ball ξ r)

lemma ExtAt.sub {ψ : ℂ → ℂ} {ξ ξ' : ℂ} {r r' : ℝ} (h : ExtAt ψ ξ r)
    (hs : ball ξ' r' ⊆ ball ξ r) : ExtAt ψ ξ' r' :=
  by
  obtain ⟨Ψ, h1, h2, h3⟩ := h
  exact ⟨Ψ, h1.mono (union_subset_union_right _ hs), h2, h3.mono hs⟩

lemma pt_mem {ξ : ℂ} (hξ : ‖ξ‖ = 1) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ((1 - t : ℝ) : ℂ) * ξ ∈ ball (0 : ℂ) 1 ∧ ‖((1 - t : ℝ) : ℂ) * ξ - ξ‖ = t :=
  by
  constructor
  · rw [mem_ball_zero_iff, norm_mul, hξ, norm_real, Real.norm_of_nonneg (by linarith)];
    linarith
  · rw [show ((1 - t : ℝ) : ℂ) * ξ - ξ = -((t : ℝ) : ℂ) * ξ by push_cast; ring, norm_mul,
      hξ, norm_neg, norm_real, Real.norm_of_nonneg h0.le, mul_one]

/-- extensions around nearby points of the circle agree -/
lemma agree {ψ Ψ Ψ' : ℂ → ℂ} {ξ ξ' : ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hξ' : ‖ξ'‖ = 1)
    (hd : ‖ξ' - ξ‖ < r / 2) (h1 : DifferentiableOn ℂ Ψ (ball 0 1 ∪ ball ξ r))
    (h2 : EqOn Ψ ψ (ball 0 1)) (h1' : DifferentiableOn ℂ Ψ' (ball 0 1 ∪ ball ξ' r))
    (h2' : EqOn Ψ' ψ (ball 0 1)) : EqOn Ψ Ψ' (ball ξ r ∩ ball ξ' r) :=
  by
  obtain ⟨a1, a2⟩ := pt_mem hξ' (t := r / 4) (by linarith) (by linarith)
  set x := ((1 - r / 4 : ℝ) : ℂ) * ξ'
  have hx : x ∈ ball ξ r ∩ ball ξ' r :=
    by
    refine ⟨?_, by rw [mem_ball_iff_norm, a2]; linarith⟩
    rw [mem_ball_iff_norm]
    have := norm_sub_le_norm_sub_add_norm_sub x ξ' ξ
    linarith
  have hO : IsOpen (ball ξ r ∩ ball ξ' r) := isOpen_ball.inter isOpen_ball
  refine
    ((h1.mono (fun z (hz : z ∈ ball ξ r ∩ ball ξ' r) => Or.inr hz.1)).analyticOnNhd
          hO).eqOn_of_preconnected_of_eventuallyEq
      ((h1'.mono (fun z (hz : z ∈ ball ξ r ∩ ball ξ' r) => Or.inr hz.2)).analyticOnNhd hO)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hx ?_
  filter_upwards [isOpen_ball.mem_nhds a1] with z hz
  rw [h2 hz, h2' hz]

/-- **Gluing** -/
theorem glue {ψ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hi : InjOn ψ (ball 0 1))
    (h : ∀ ξ : ℂ, ‖ξ‖ = 1 → ExtAt ψ ξ r) :
    ∃ Ψ : ℂ → ℂ, EqOn Ψ ψ (ball 0 1) ∧ Chart.IsChart (r / 8) Ψ :=
  by
  choose! F h1 h2 h3 using h
  let u : ℂ → ℂ := fun z => z / ‖z‖
  have hu : ∀ z : ℂ, z ≠ 0 → ‖u z‖ = 1 := fun z hz => by
    simp [u, div_self (norm_ne_zero_iff.2 hz)]
  have hzu : ∀ z : ℂ, z ≠ 0 → ‖z - u z‖ = |‖z‖ - 1| := fun z hz =>
    by
    have h0 := norm_ne_zero_iff.2 hz
    have : z - u z = ((‖z‖ - 1 : ℝ) : ℂ) * u z :=
      by
      have h0' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast h0
      simp only [u]; push_cast; rw [sub_mul, mul_div_cancel₀ _ h0', one_mul]
    rw [this, norm_mul, hu z hz, mul_one, norm_real, Real.norm_eq_abs]
  classical
  let Ψ : ℂ → ℂ := fun z => if ‖z‖ < 1 then ψ z else F (u z) z
  have hψ : EqOn Ψ ψ (ball 0 1) := fun z hz => by
    simp only [Ψ]
    rw [ite_eq_left (mem_ball_zero_iff.1 hz)]
      -- near a point of the circle `Ψ` is the local extension
  have key : ∀ ξ : ℂ, ‖ξ‖ = 1 → EqOn Ψ (F ξ) (ball ξ (r / 4)) := fun ξ hξ z hz =>
    by
    rw [mem_ball_iff_norm] at hz
    by_cases hz1 : ‖z‖ < 1
    · rw [hψ (mem_ball_zero_iff.2 hz1), h2 ξ hξ (mem_ball_zero_iff.2 hz1)]
    · have h4 : |‖z‖ - 1| < r / 4 := by
        have := abs_norm_sub_norm_le z ξ; rw [hξ] at this
        exact this.trans_lt hz
      have hz0 : z ≠ 0 := fun h => by
        rw [h, norm_zero, zero_sub, abs_neg, abs_one] at h4
        linarith
      have h5 : ‖u z - ξ‖ < r / 2 :=
        by
        have := norm_sub_le_norm_sub_add_norm_sub (u z) z ξ
        rw [norm_sub_rev (u z) z, hzu z hz0] at this; linarith
      simp only [Ψ]; rw [ite_eq_right hz1]
      refine
        (agree hr hr1 (hu z hz0) h5 (h1 ξ hξ) (h2 ξ hξ) (h1 _ (hu z hz0)) (h2 _ (hu z hz0))
            ⟨?_, ?_⟩).symm
      · rw [mem_ball_iff_norm]; linarith
      · rw [mem_ball_iff_norm, hzu z hz0]; linarith
  refine ⟨Ψ, hψ, ⟨fun z hz => ?_, hi.congr hψ.symm, fun ξ hξ => ?_⟩⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hz1 : ‖z‖ < 1
    · have hz' := mem_ball_zero_iff.2 hz1
      have hψd : DifferentiableOn ℂ ψ (ball 0 1) :=
        ((h1 1 (by simp)).mono subset_union_left).congr fun x hx => (h2 1 (by simp) hx).symm
      exact
        (hψd.differentiableAt (isOpen_ball.mem_nhds hz')).congr_of_eventuallyEq
          (by filter_upwards [isOpen_ball.mem_nhds hz'] with x hx using hψ hx)
    · rw [mem_ball_zero_iff] at hz
      push Not at hz1
      have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; linarith
      have h4 : z ∈ ball (u z) (r / 4) := by
        rw [mem_ball_iff_norm, hzu z hz0, abs_of_nonneg (by linarith)]; linarith
      have h5 : ball (u z) (r / 4) ⊆ ball (u z) r := ball_subset_ball (by linarith)
      exact
        ((h1 _ (hu z hz0)).differentiableAt
              ((isOpen_ball.union isOpen_ball).mem_nhds
                (Or.inr (h5 h4)))).congr_of_eventuallyEq
          (by filter_upwards [isOpen_ball.mem_nhds h4] with x hx using key _ (hu z hz0) hx)
  · have h6 : ball ξ (r / 8) ⊆ ball ξ (r / 4) := ball_subset_ball (by linarith)
    exact
      ((h3 ξ hξ).mono (h6.trans (ball_subset_ball (by linarith)))).congr fun z hz =>
        (key ξ hξ (h6 hz)).symm

/--
**[Jas26b, Theorem 2.1]**, from the extension at the root (Theorem A.1) with a radius `r₁`. `κ`
depends on `r₁` only.
-/
theorem theorem_2_1 (hU : Cusp.Uniformization) (hS : Near.Schottky) {r₁ : ℝ}
    (hr₁ : 0 < r₁) :
    ∃ κ ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ (p : ℕ) [NeZero p] (ψ : ℂ → ℂ),
        MultChart p ψ →
          ExtAt ψ 1 r₁ → ∃ Ψ : ℂ → ℂ, EqOn Ψ ψ (ball 0 1) ∧ Chart.IsChart κ Ψ :=
  by
  obtain ⟨r, hr, H⟩ :=
    chart_extension (Crit.prop26 hU) (Crit.cor42 hU hS) (Crit.prop44 hU hS) (Crit.prop51 hU)
      (Crit.prop52 hU) (r₁ / 2) 1 (by linarith) one_pos
  set ρ := min 1 (min r (r₁ / 2))
  have hρ : 0 < ρ := lt_min one_pos (lt_min hr (by linarith))
  have a1 : ρ ≤ 1 := min_le_left _ _
  have a2 : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : ρ ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine
    ⟨ρ / 8, ⟨by linarith, by linarith⟩, fun p _ ψ hψ h1 => glue hρ a1 hψ.inj fun ξ hξ => ?_⟩
  by_cases hd : r₁ / 2 ≤ ‖ξ - 1‖
  · obtain ⟨Ψ, b1, b2, -, b4⟩ := H p ψ hψ ξ hξ hd
    exact ExtAt.sub ⟨Ψ, b1, b2, b4.mono subset_union_left⟩ (ball_subset_ball a2)
  · push Not at hd
    exact h1.sub (ball_subset_ball' (by rw [dist_eq_norm]; linarith))

end MLC.SatChart
