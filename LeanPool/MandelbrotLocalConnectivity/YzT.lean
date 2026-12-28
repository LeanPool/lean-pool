/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import TauCeti.Analysis.Complex.Conformal.Hurwitz
public import TauCeti.Analysis.Analytic.ZeroCount
public import TauCeti.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
meta import Mathlib.Tactic.Linarith

/-! # Counting zeros along a family (`count_const`)

Paper proof: `notes-review/Yoccoz-proof.md`, 10.3 (a). A family `F_y`, `y ∈ Ω` connected, of
holomorphic functions of the disk, continuous in both variables, whose zeros stay in compact parts
of the disk while `y` stays in a compact part of `Ω`: the
number of zeros, with multiplicity, is constant. So if one `F_y` has at most one zero, and only a
simple one, all have this property. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Yoc

/-- at most one zero, and only a simple one -/
def One (g : ℂ → ℂ) (B : Set ℂ) : Prop :=
  (∀ u ∈ B, ∀ u' ∈ B, g u = 0 → g u' = 0 → u = u') ∧ ∀ u ∈ B, g u = 0 → deriv g u ≠ 0

/-- the number of zeros in the disk, with multiplicity -/
def cnt (g : ℂ → ℂ) : ℕ := ∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt g z

lemma cnt_eq {g : ℂ → ℂ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (h : ∀ u ∈ ball (0 : ℂ) 1, g u = 0 → ‖u‖ < ρ) :
    cnt g = ∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt g z :=
  by
  refine
    finsum_mem_inter_support_eq _ _ _
      (Set.ext fun u =>
        ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨ball_subset_ball hρ h1, h2⟩⟩)
  exact mem_ball_zero_iff.2 (h u h1 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h2))

lemma cnt_one {g : ℂ → ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (h : ∀ u ∈ ball (0 : ℂ) 1, g u = 0 → ‖u‖ < ρ) :
    cnt g ≤ 1 ↔ One g (ball 0 1) := by
  classical
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  have hb : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_closedBall.trans hsub
  have han := hg.analyticOnNhd isOpen_ball
  have ha : (ρ : ℂ) ∈ closedBall (0 : ℂ) ρ := by simp [abs_of_nonneg hρ0]
  have hga : g ρ ≠ 0 := fun h0 => by
    have := h _ (hsub ha) h0
    rw [norm_real, Real.norm_of_nonneg hρ0] at this; exact lt_irrefl _ this
  obtain ⟨S, hS, e⟩ :=
    (han.mono hsub).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha hga
  rw [cnt_eq hρ.le h, e]
  have hfin : ∀ z ∈ ball (0 : ℂ) 1, analyticOrderAt g z ≠ ⊤ := fun z hz =>
    han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball _ _).isPreconnected (hsub ha)
      hz (by simp [(han _ (hsub ha)).analyticOrderAt_eq_zero.2 hga])
  have hone :
    ∀ z ∈ ball (0 : ℂ) 1,
      g z = 0 → 1 ≤ analyticOrderNatAt g z ∧ (analyticOrderNatAt g z = 1 ↔ deriv g z ≠ 0) :=
    fun z hz h0 => by
    have h1 := Nat.cast_analyticOrderNatAt (hfin z hz)
    have h2 : analyticOrderAt g z ≠ 0 := fun h3 =>
      (han z hz).analyticOrderAt_eq_zero.1 h3 h0
    have h3 := (han z hz).analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
    simp only [h0, sub_zero] at h3
    refine ⟨Nat.one_le_iff_ne_zero.2 fun h4 => h2 (by rw [← h1, h4]; rfl), ?_⟩
    rw [← h3, ← h1]; norm_cast
  have hSm : ∀ u ∈ ball (0 : ℂ) 1, g u = 0 → u ∈ S := fun u hu h0 =>
    (hS u).2 ⟨mem_ball_zero_iff.2 (h u hu h0), h0⟩
  constructor
  · intro hle
    have hcard : S.card ≤ ∑ z ∈ S, analyticOrderNatAt g z :=
      by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun z hz => (hone z (hb ((hS z).1 hz).1) ((hS z).1 hz).2).1
    refine
      ⟨fun u hu u' hu' h0 h0' =>
        Finset.card_le_one.1 (hcard.trans hle) u (hSm u hu h0) u' (hSm u' hu' h0'),
        fun u hu h0 => ?_⟩
    have h1 :=
      (Finset.single_le_sum (f := fun z => analyticOrderNatAt g z)
            (fun _ _ => Nat.zero_le _) (hSm u hu h0)).trans
        hle
    have h2 := hone u hu h0
    exact h2.2.1 (le_antisymm h1 h2.1)
  · rintro ⟨h1, h2⟩
    have hcard : S.card ≤ 1 :=
      Finset.card_le_one.2 fun u hu u' hu' =>
        h1 u (hb ((hS u).1 hu).1) u' (hb ((hS u').1 hu').1) ((hS u).1 hu).2
          ((hS u').1 hu').2
    refine
      (Finset.sum_le_sum fun z hz =>
            ((hone z (hb ((hS z).1 hz).1) ((hS z).1 hz).2).2.2
                (h2 z (hb ((hS z).1 hz).1) ((hS z).1 hz).2)).le).trans
        ?_
    rw [← Finset.card_eq_sum_ones]; exact hcard

/-- **the count is constant** -/
theorem count_const {Ω : Set ℂ} (hΩ : IsPreconnected Ω) {F : ℂ → ℂ → ℂ}
    (hF : ContinuousOn (fun x : ℂ × ℂ => F x.1 x.2) (Ω ×ˢ ball 0 1))
    (hd : ∀ y ∈ Ω, DifferentiableOn ℂ (F y) (ball 0 1))
    (hc : ∀ y ∈ Ω, ∃ ρ < 1, ∀ᶠ y' in 𝓝[Ω] y, ∀ u ∈ ball (0 : ℂ) 1, F y' u = 0 → ‖u‖ < ρ)
    {y₀ : ℂ} (h0 : y₀ ∈ Ω) (h : One (F y₀) (ball 0 1)) {y : ℂ} (hy : y ∈ Ω) :
    One (F y) (ball 0 1) :=
  by
  have hc' :
    ∀ y ∈ Ω,
      ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ y' in 𝓝[Ω] y, ∀ u ∈ ball (0 : ℂ) 1, F y' u = 0 → ‖u‖ < ρ :=
    fun y hy => by
    obtain ⟨ρ, h1, h2⟩ := hc y hy
    exact
      ⟨max ρ 0, le_max_right _ _, max_lt h1 one_pos,
        h2.mono fun y' h3 u hu h4 => (h3 u hu h4).trans_le (le_max_left _ _)⟩
  have hloc : ∀ y ∈ Ω, ∀ᶠ y' in 𝓝[Ω] y, cnt (F y') = cnt (F y) := fun y hy =>
    by
    obtain ⟨ρ, hρ0, hρ, h1⟩ := hc' y hy
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
    have h2 := h1.self_of_nhdsWithin hy
    have hu : TendstoUniformlyOn F (F y) (𝓝[Ω] y) (sphere 0 ρ) :=
      by
      rw [←
        tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere _ _),
        Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      have hxb := hsub (sphere_subset_closedBall hx)
      have h3 :=
        Metric.continuousWithinAt_iff'.1 (hF (y, x) ⟨hy, hxb⟩) (ε / 2) (half_pos hε)
      rw [nhdsWithin_prod_eq] at h3
      obtain ⟨p, hp, q, hq, h4⟩ := eventually_prod_iff.1 h3
      refine ⟨{z | q z} ∩ ball 0 1, ?_, ?_⟩
      · rw [isOpen_ball.nhdsWithin_eq hxb] at hq
        exact mem_nhdsWithin_of_mem_nhds (inter_mem hq (isOpen_ball.mem_nhds hxb))
      · filter_upwards [hp] with y' hy' z hz
        have a1 := h4 hy' hz.1
        have a2 := h4 (hp.self_of_nhdsWithin hy) hz.1
        have a3 := dist_triangle_right (F y z) (F y' z) (F y x)
        simp only at a1 a2
        linarith
    have h3 :=
      TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
        (((hd y hy).analyticOnNhd isOpen_ball).mono hsub)
        (by
          filter_upwards [self_mem_nhdsWithin] with y' hy' using
            ((hd y' hy').analyticOnNhd isOpen_ball).mono hsub)
        hu
        (fun z hz h4 =>
          by
          have := h2 z (hsub (sphere_subset_closedBall hz)) h4
          rw [mem_sphere_zero_iff_norm.1 hz] at this; exact lt_irrefl _ this)
    filter_upwards [h1, h3] with y' h4 h5
    rw [cnt_eq hρ.le h4, cnt_eq hρ.le h2, h5]
  have hcon : cnt (F y) = cnt (F y₀) :=
    by
    have h1 : ContinuousOn (fun y => cnt (F y)) Ω := fun y hy =>
      tendsto_nhds_of_eventually_eq (hloc y hy)
    exact
      (hΩ.image _ h1).subsingleton (Set.mem_image_of_mem _ hy) (Set.mem_image_of_mem _ h0)
  obtain ⟨ρ, a1, a2, a3⟩ := hc' y hy
  obtain ⟨ρ', b1, b2, b3⟩ := hc' y₀ h0
  rw [← cnt_one a1 a2 (hd y hy) (a3.self_of_nhdsWithin hy), hcon,
    cnt_one b1 b2 (hd y₀ h0) (b3.self_of_nhdsWithin h0)]
  exact h

end MLC.Yoc
