/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.MandelbrotLocalConnectivity.DiskGeom
public import LeanPool.MandelbrotLocalConnectivity.NearTools

/-! # The length of an orbit of arcs, analytic part of [Jas26b, Lemma 6.9(c)]

`R` is a self-map of the disk with `R 0 = 0`, `|R u - u| ≤ C₅/k` and `|R u| ≤ (1 - c/k)|u|` for
`|u| ≤ 1 - 1/k`. The hyperbolic
derivatives of the iterates of `R` at a point with deficit of the order `1/k` have a sum of the
order `log k`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Arc
open MLC.Pick

/-- derivative form of Schwarz-Pick -/
lemma pick_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ 1) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖deriv f u‖ * (1 - ‖u‖ ^ 2) ≤ 1 - ‖f u‖ ^ 2 :=
  by
  have hd : HasDerivAt f (deriv f u) u :=
    (hf.differentiableAt (isOpen_ball.mem_nhds (by simpa using hu))).hasDerivAt
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).norm.pow 2
  have hc : ContinuousAt (fun v : ℂ => (1 - ‖v‖ ^ 2) * (1 - ‖u‖ ^ 2)) u := by fun_prop
  have hl := h1.mul (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := { u }ᶜ)))
  have hr :
    Tendsto (fun v : ℂ => (1 - ‖f v‖ ^ 2) * (1 - ‖f u‖ ^ 2)) (𝓝[≠] u)
      (𝓝 ((1 - ‖f u‖ ^ 2) * (1 - ‖f u‖ ^ 2))) :=
    (((hd.continuousAt.tendsto.norm.pow 2).const_sub 1).mul_const _).mono_left
      nhdsWithin_le_nhds
  have h2 :=
    le_of_tendsto_of_tendsto hl hr
      (by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds
            (isOpen_ball.mem_nhds (show u ∈ ball (0 : ℂ) 1 by simpa using hu))] with
          v hv hv1
        have h3 := pick' hf hm (u := v) (v := u) (by simpa using hv1) hu
        have h4 : 0 < ‖v - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
        rw [slope_def_field, norm_div, div_pow, div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        linarith)
  have h3 : 0 ≤ 1 - ‖f u‖ ^ 2 := by have := hm u hu; nlinarith [norm_nonneg (f u)]
  refine le_of_sq_le_sq ?_ h3
  calc
    _ = ‖deriv f u‖ ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖u‖ ^ 2)) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- the hyperbolic derivative -/
noncomputable def HD (f : ℂ → ℂ) (u : ℂ) : ℝ := ‖deriv f u‖ * (1 - ‖u‖ ^ 2) / (1 - ‖f u‖ ^ 2)

/-- second order Taylor bound -/
lemma taylor {f : ℂ → ℂ} {a z : ℂ} {ρ M : ℝ} (hf : DifferentiableOn ℂ f (ball a ρ))
    (hM : ∀ z ∈ ball a ρ, ‖f z‖ ≤ M) (hz : z ∈ ball a ρ) :
    ‖f z - f a - deriv f a * (z - a)‖ ≤ 4 * M / ρ ^ 2 * ‖z - a‖ ^ 2 :=
  by
  have ha : a ∈ ball a ρ := mem_ball_self (nonempty_ball.1 ⟨_, hz⟩)
  have hρ : 0 < ρ := nonempty_ball.1 ⟨_, hz⟩
  have h1 : ∀ w ∈ ball a ρ, ‖dslope f a w‖ ≤ 2 * M / ρ := fun w hw =>
    norm_dslope_le_div_of_mapsTo_ball hf
      (fun v hv => by
        rw [mem_closedBall, dist_eq_norm_sub]
        exact (norm_sub_le _ _).trans (by linarith [hM v hv, hM a ha]))
      hw
  have h2 :=
    MLC.Near.osc ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).2 hf) h1 hz
  have h3 : f z - f a - deriv f a * (z - a) = (z - a) * (dslope f a z - dslope f a a) :=
    by
    have := sub_smul_dslope f a z
    rw [smul_eq_mul] at this
    rw [dslope_same]; linear_combination -this
  rw [h3, norm_mul]
  calc
    _ ≤ ‖z - a‖ * (2 * (2 * M / ρ) / ρ * ‖z - a‖) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

/-- the map and its constants -/
structure Map (C₅ c : ℝ) (k : ℝ) (R : ℂ → ℂ) : Prop where
  two_le : 2 ≤ k
  diff : DifferentiableOn ℂ R (ball 0 1)
  maps : ∀ z : ℂ, ‖z‖ < 1 → ‖R z‖ < 1
  zero : R 0 = 0
  near : ∀ u : ℂ, ‖u‖ ≤ 1 - 1 / k → ‖R u - u‖ ≤ C₅ / k
  contr : ∀ u : ℂ, ‖u‖ ≤ 1 - 1 / k → ‖R u‖ ≤ (1 - c / k) * ‖u‖

namespace Map
variable {C₅ c k : ℝ} {R : ℂ → ℂ} (H : Map C₅ c k R)
include H

lemma k_pos : 0 < k := by linarith [H.two_le]

lemma iter_maps (j : ℕ) {u : ℂ} (hu : ‖u‖ < 1) : ‖R^[j] u‖ < 1 := by
  induction j with
  | zero => exact hu
  | succ j ih => rw [Function.iterate_succ_apply']; exact H.maps _ ih

lemma iter_diff (j : ℕ) : DifferentiableOn ℂ R^[j] (ball 0 1) := by
  induction j with
  | zero => exact differentiableOn_id
  | succ j ih =>
    rw [Function.iterate_succ']
    exact H.diff.comp ih fun z hz => by simpa using H.iter_maps j (by simpa using hz)

lemma schwarz {u : ℂ} (hu : ‖u‖ < 1) : ‖R u‖ ≤ ‖u‖ :=
  norm_le_norm_of_mapsTo_ball H.diff (fun z hz => by
    rw [mem_closedBall_zero_iff]; exact (H.maps z (by simpa using hz)).le) H.zero hu

lemma anti {u : ℂ} (hu : ‖u‖ < 1) {i j : ℕ} (h : i ≤ j) : ‖R^[j] u‖ ≤ ‖R^[i] u‖ := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact (H.schwarz (H.iter_maps j hu)).trans ih

lemma HD_nonneg (j : ℕ) {u : ℂ} (hu : ‖u‖ < 1) : 0 ≤ HD R^[j] u :=
  div_nonneg (mul_nonneg (norm_nonneg _) (pos hu).le) (pos (H.iter_maps j hu)).le

lemma HD_le_one (j : ℕ) {u : ℂ} (hu : ‖u‖ < 1) : HD R^[j] u ≤ 1 := by
  rw [HD, div_le_one (pos (H.iter_maps j hu))]
  exact pick_deriv (H.iter_diff j) (fun z hz => (H.iter_maps j hz).le) hu

lemma deriv_add (i j : ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    deriv R^[i + j] u = deriv R^[i] (R^[j] u) * deriv R^[j] u :=
  by
  have h1 : ∀ (j : ℕ) {v : ℂ}, ‖v‖ < 1 → DifferentiableAt ℂ R^[j] v := fun j v hv =>
    (H.iter_diff j).differentiableAt (isOpen_ball.mem_nhds (by simpa using hv))
  rw [Function.iterate_add]
  exact deriv_comp u (h1 i (H.iter_maps j hu)) (h1 j hu)

lemma HD_add (i j : ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    HD R^[i + j] u = HD R^[i] (R^[j] u) * HD R^[j] u :=
  by
  have h1 := (pos (H.iter_maps j hu)).ne'
  have h2 := (pos (H.iter_maps i (H.iter_maps j hu))).ne'
  rw [HD, HD, HD, H.deriv_add i j hu, norm_mul, Function.iterate_add_apply]
  field_simp

/-- contraction of the hyperbolic metric -/
lemma HD_contr (hc : 0 < c) {u : ℂ} {r : ℝ} (hur : ‖u‖ ≤ r) (hr : r ≤ 1 - 1 / k) :
    HD R u ≤ 1 - (1 - r) * (c / k) / 2 := by
  have hk := H.k_pos
  have h1k : 0 < 1 / k := by positivity
  have hck : 0 < c / k := by positivity
  have hu : ‖u‖ < 1 := by linarith
  set g := dslope R 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (Complex.differentiableOn_dslope (ball_mem_nhds _
      one_pos)).2 H.diff
  have hRg : ∀ z, R z = z * g z := fun z => by
    have := sub_smul_dslope R 0 z
    rw [H.zero, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  have hg1 : ∀ z : ℂ, ‖z‖ < 1 → ‖g z‖ ≤ 1 := fun z hz => by
    have := norm_dslope_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := 1) H.diff (fun z hz => by
      rw [H.zero, mem_closedBall_zero_iff]; exact (H.maps z (by simpa using hz)).le) (z := z)
          (by simpa using hz)
    simpa using this
  -- the defect of `g`, first off the origin and then by continuity
  have hgc : ‖g u‖ ≤ 1 - c / k := by
    have hne : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 - 1 / k → ‖g z‖ ≤ 1 - c / k := fun z hz0 hz => by
      have h1 := H.contr z hz
      rw [hRg, norm_mul, mul_comm] at h1
      exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 hz0)
    rcases eq_or_ne u 0 with rfl | hu0
    · have hcont : ContinuousAt g 0 := (hgd.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
      refine le_of_tendsto (hcont.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
      have h2k : 0 < 1 - 1 / k := by
        have := one_div_le_one_div_of_le two_pos H.two_le; linarith
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) h2k)]
          with z hz hz1
      exact hne z hz (by simpa using (mem_ball_zero_iff.1 hz1).le)
    · exact hne u hu0 (hur.trans hr)
  have hder : deriv R u = g u + u * deriv g u := by
    have h1 : HasDerivAt g (deriv g u) u := (hgd.differentiableAt (isOpen_ball.mem_nhds (by simpa
        using hu))).hasDerivAt
    have h2 : HasDerivAt (fun z => z * g z) (1 * g u + u * deriv g u) u := (hasDerivAt_id' u).mul h1
    rw [show R = fun z => z * g z from funext hRg, h2.deriv, one_mul]
  have h1 := pick_deriv hgd hg1 hu
  set t := ‖g u‖ with ht
  set s := ‖u‖ with hs
  have ht0 : 0 ≤ t := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have h2 : ‖deriv R u‖ * (1 - s ^ 2) ≤ t * (1 - s ^ 2) + s * (1 - t ^ 2) := by
    have h3 : ‖deriv R u‖ ≤ t + s * ‖deriv g u‖ := by
      rw [hder]; refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    have h4 := pos hu
    nlinarith [mul_le_mul_of_nonneg_right h3 h4.le, mul_le_mul_of_nonneg_left h1 hs0]
  have hRn : ‖R u‖ ^ 2 = s ^ 2 * t ^ 2 := by rw [hRg, norm_mul, mul_pow]
  have ht1 : t < 1 := by linarith
  have hst : s * t < 1 := by nlinarith
  have hden : 0 < 1 - s ^ 2 * t ^ 2 := by nlinarith [mul_nonneg hs0 ht0]
  rw [HD, hRn, div_le_iff₀ hden]
  have h5 : (1 - r) * (c / k) ≤ (1 - s) * (1 - t) := mul_le_mul (by linarith) (by linarith)
      hck.le (by linarith)
  have h6 : t * (1 - s ^ 2) + s * (1 - t ^ 2) = (1 - s ^ 2 * t ^ 2) - (1 - s) * (1 - t)
      * (1 - s * t) := by ring
  have h7 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (by linarith) (by linarith)
  have h8 : 0 ≤ s * t := mul_nonneg hs0 ht0
  have h9 : (1 - r) * (c / k) / 2 * (1 - s ^ 2 * t ^ 2) ≤ (1 - s) * (1 - t) * (1 - s * t) := by
    calc _ ≤ (1 - s) * (1 - t) / 2 * (1 - s ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_right (by
        linarith) hden.le
      _ = (1 - s) * (1 - t) * (1 - s * t) * ((1 + s * t) / 2) := by ring
      _ ≤ (1 - s) * (1 - t) * (1 - s * t) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h7 (by linarith))
      _ = _ := mul_one _
  linarith

/-- geometric decay of the hyperbolic derivatives in an invariant disk -/
lemma sum_geom {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {r : ℝ}
    (h : ∀ u : ℂ, ‖u‖ ≤ r → HD R u ≤ 1 - q) (hr : r < 1) {u : ℂ} (hu : ‖u‖ ≤ r) (J : ℕ) :
    ∑ j ∈ Finset.range J, HD R^[j] u ≤ 1 / q :=
  by
  have hul : ‖u‖ < 1 := hu.trans_lt hr
  have h1 : ∀ j, HD R^[j] u ≤ (1 - q) ^ j :=
    by
    intro j
    induction j with
    | zero => simpa using H.HD_le_one 0 hul
    | succ j
      ih =>
      rw [add_comm, H.HD_add 1 j hul, pow_add, pow_one, Function.iterate_one]
      have := H.HD_nonneg j hul
      exact mul_le_mul (h _ ((H.anti hul (Nat.zero_le j)).trans hu)) ih this (by linarith)
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  have h2 := geom_sum_mul (1 - q) J
  have h3 : 0 ≤ (1 - q) ^ J := pow_nonneg (by linarith) _
  rw [le_div_iff₀ hq0]; nlinarith

/-- one step of the comparison of `R'` with the displacement -/
lemma step (hc : 0 < c) (hC₅ : 1 ≤ C₅) {u : ℂ} (hu : (4 * C₅ + 4) / k ≤ 1 - ‖u‖)
    (hu2 : 1 / 2 ≤ ‖u‖) :
    ‖deriv R u‖ * ‖R u - u‖ ≤
      ‖R (R u) - R u‖ * (1 + 64 * C₅ ^ 3 / c / (k * (1 - ‖u‖)) ^ 2) :=
  by
  have hk := H.k_pos
  set d := 1 - ‖u‖ with hd
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hu
  have hkd : 4 * C₅ + 4 ≤ k * d := by rw [div_le_iff₀ hk] at hu; linarith
  have h1k : 1 / k ≤ d / 4 := by rw [div_le_iff₀ hk]; nlinarith
  have hCk : C₅ / k ≤ d / 4 := by rw [div_le_iff₀ hk]; nlinarith
  have hD : ∀ z ∈ ball u (d / 2), ‖z‖ ≤ 1 - 1 / k := fun z hz =>
    by
    have := norm_add_le (z - u) u
    rw [sub_add_cancel] at this
    linarith [mem_ball_iff_norm.1 hz]
  have hsub : ball u (d / 2) ⊆ ball 0 1 := fun z hz =>
    by
    have h1 := hD z hz
    have : 0 < 1 / k := by positivity
    rw [mem_ball_zero_iff]; linarith
  have huD := hD u (mem_ball_self (by positivity))
  have hn := H.near u huD
  have hRu : R u ∈ ball u (d / 2) := by rw [mem_ball_iff_norm]; linarith
  have h1 :=
    taylor (f := fun z => R z - z) (M := C₅ / k)
      ((H.diff.mono hsub).sub differentiableOn_id) (fun z hz => H.near z (hD z hz)) hRu
  have hder : deriv (fun z => R z - z) u = deriv R u - 1 :=
    by
    have h2 : DifferentiableAt ℂ R u :=
      H.diff.differentiableAt (isOpen_ball.mem_nhds (hsub (mem_ball_self (by positivity))))
    exact (h2.hasDerivAt.sub (hasDerivAt_id u)).deriv
  rw [hder] at h1
  have e1 :
    R (R u) - R u - (R u - u) - (deriv R u - 1) * (R u - u) =
      (R (R u) - R u) - deriv R u * (R u - u) :=
    by ring
  rw [e1] at h1
  set E₀ := ‖R u - u‖ with hE₀
  set E₁ := ‖R (R u) - R u‖ with hE₁
  have h2 : ‖deriv R u‖ * E₀ ≤ E₁ + 4 * (C₅ / k) / (d / 2) ^ 2 * E₀ ^ 2 :=
    by
    have h3 := norm_sub_norm_le (deriv R u * (R u - u)) (R (R u) - R u)
    rw [norm_sub_rev (deriv R u * (R u - u)), norm_mul] at h3;
    linarith
      -- lower bound of the next displacement
  have h3 : c / (4 * k) ≤ E₁ :=
    by
    have h4 := H.contr (R u) (hD _ hRu)
    have h5 : 1 / 4 ≤ ‖R u‖ := by
      have := norm_sub_norm_le u (R u)
      rw [norm_sub_rev] at this
      have h6 : d ≤ 1 / 2 := by linarith
      linarith
    have h6 := norm_sub_norm_le (R u) (R (R u))
    rw [norm_sub_rev] at h6
    have h7 : c / k * (1 / 4) ≤ c / k * ‖R u‖ :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h8 : c / (4 * k) = c / k * (1 / 4) := by field_simp
    rw [h8]; linarith
  have hE0 : 0 ≤ E₀ := norm_nonneg _
  have h4 : 4 * (C₅ / k) / (d / 2) ^ 2 * E₀ ^ 2 ≤ E₁ * (64 * C₅ ^ 3 / c / (k * d) ^ 2) := by
    calc
      _ ≤ 4 * (C₅ / k) / (d / 2) ^ 2 * (C₅ / k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 hn 2) (by positivity)
      _ = c / (4 * k) * (64 * C₅ ^ 3 / c / (k * d) ^ 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

/-! ### The sum of the hyperbolic derivatives -/

omit H in
/--
reciprocal sums along an arithmetic progression with difference `b ≤ 1`, started at `x₀ ≥ 1`
-/
lemma sum_inv_sq {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, 1 / (1 + b * j) ^ 2 ≤ 2 / b :=
  by
  have key :
    ∀ j : ℕ, 1 / (1 + b * j) ^ 2 ≤ 2 / b * (1 / (1 + b * j) - 1 / (1 + b * (j + 1 : ℕ))) :=
    fun j => by
    have h1 : 0 < 1 + b * j := by positivity
    have h2 : 0 < 1 + b * (j + 1 : ℕ) := by positivity
    have h3 : 1 + b * (j + 1 : ℕ) ≤ 2 * (1 + b * j) :=
      by push_cast; nlinarith [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) j)]
    have h4 :
      2 / b * (1 / (1 + b * j) - 1 / (1 + b * (j + 1 : ℕ))) =
        2 / ((1 + b * j) * (1 + b * (j + 1 : ℕ))) :=
      by rw [div_sub_div _ _ h1.ne' h2.ne']; push_cast at *; field_simp; ring
    rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine (Finset.sum_le_sum fun j _ => key j).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j : ℕ => 1 / (1 + b * j))]
  have h1 : (0 : ℝ) ≤ 1 / (1 + b * J) := by positivity
  have h2 : (1 : ℝ) / (1 + b * (0 : ℕ)) = 1 := by simp
  rw [h2]
  calc
    2 / b * (1 - 1 / (1 + b * J)) ≤ 2 / b * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := mul_one _

omit H in
lemma sum_inv {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, 1 / (1 + b * j) ≤ 2 / b * Real.log (1 + b * J) :=
  by
  have key :
    ∀ j : ℕ,
      1 / (1 + b * j) ≤ 2 / b * (Real.log (1 + b * (j + 1 : ℕ)) - Real.log (1 + b * j)) :=
    fun j => by
    have h1 : 0 < 1 + b * j := by positivity
    have h2 : 0 < 1 + b * (j + 1 : ℕ) := by positivity
    have h3 : 1 + b * (j + 1 : ℕ) ≤ 2 * (1 + b * j) :=
      by push_cast; nlinarith [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) j)]
    rw [← Real.log_div h2.ne' h1.ne']
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    rw [inv_div] at h4
    have h5 : 1 - (1 + b * j) / (1 + b * (j + 1 : ℕ)) = b / (1 + b * (j + 1 : ℕ)) := by
      rw [one_sub_div h2.ne']; push_cast; ring_nf
    rw [h5] at h4
    calc
      1 / (1 + b * j) ≤ 2 / (1 + b * (j + 1 : ℕ)) := by rw [div_le_div_iff₀ h1 h2]; linarith
      _ = 2 / b * (b / (1 + b * (j + 1 : ℕ))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  refine (Finset.sum_le_sum fun j _ => key j).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun j : ℕ => Real.log (1 + b * j))]
  simp

/-- the deficit grows linearly as long as the orbit stays outside `|u| < 1/2` -/
lemma deficit (hc : 0 < c) {u : ℂ} (hu : ‖u‖ ≤ 1 - 1 / k) (j : ℕ) (h : ∀ i < j, 1 / 2 ≤ ‖R^[i] u‖) :
    1 - ‖u‖ + c / (2 * k) * j ≤ 1 - ‖R^[j] u‖ := by
  have hk := H.k_pos
  have hul : ‖u‖ < 1 := by have : 0 < 1 / k := by positivity
                           linarith
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := H.contr (R^[j] u) ((H.anti hul (Nat.zero_le j)).trans hu)
    have h3 := h j (Nat.lt_succ_self j)
    rw [Function.iterate_succ_apply']
    have h4 : c / k * (1 / 2) ≤ c / k * ‖R^[j] u‖ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : c / (2 * k) = c / k * (1 / 2) := by field_simp
    rw [h5] at h1 ⊢
    push_cast; linarith

/-- the derivatives of the iterates are bounded until the orbit enters `|u| < 1/2` -/
lemma deriv_bound (hc : 0 < c) (hC₅ : 1 ≤ C₅) {u : ℂ} (hu : (4 * C₅ + 4) / k ≤ 1 - ‖u‖) (j : ℕ)
    (h : ∀ i < j, 1 / 2 ≤ ‖R^[i] u‖) : ‖deriv R^[j] u‖ * ‖R u - u‖ ≤
      ‖R^[j + 1] u - R^[j] u‖ * Real.exp (64 * C₅ ^ 3 / c * ∑ i ∈ Finset.range j,
          1 / (1 + c / 2 * i) ^ 2) := by
  have hk := H.k_pos
  have hu1 : ‖u‖ ≤ 1 - 1 / k := by
    have : 1 / k ≤ (4 * C₅ + 4) / k := div_le_div_of_nonneg_right (by linarith) hk.le
    linarith
  have hul : ‖u‖ < 1 := by have : 0 < 1 / k := by positivity
                           linarith
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h j (Nat.lt_succ_self j)
    have h3 := H.deficit hc hu1 j fun i hi => h i (by omega)
    set v := R^[j] u with hv
    have h4 : (4 * C₅ + 4) / k ≤ 1 - ‖v‖ := by
      have : 0 ≤ c / (2 * k) * j := by positivity
      linarith
    have h5 := H.step hc hC₅ h4 h2
    have h6 : 1 + c / 2 * j ≤ k * (1 - ‖v‖) := by
      have e : k * (1 - ‖u‖ + c / (2 * k) * j) = k * (1 - ‖u‖) + c / 2 * j := by field_simp
      have h7 := mul_le_mul_of_nonneg_left h3 hk.le
      rw [e] at h7
      rw [div_le_iff₀ hk] at hu
      linarith
    have h7 : 64 * C₅ ^ 3 / c / (k * (1 - ‖v‖)) ^ 2 ≤ 64 * C₅ ^ 3 / c * (1 / (1 + c / 2 * j) ^ 2)
        := by
      rw [div_eq_mul_one_div (64 * C₅ ^ 3 / c)]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
          (by positivity) h6 2)) (by positivity)
    have h8 : 1 + 64 * C₅ ^ 3 / c / (k * (1 - ‖v‖)) ^ 2 ≤ Real.exp (64 * C₅ ^ 3 / c * (1 / (1 + c
        / 2 * j) ^ 2)) := by
      have := Real.add_one_le_exp (64 * C₅ ^ 3 / c * (1 / (1 + c / 2 * j) ^ 2)); linarith
    have e1 : R^[j + 1] u = R v := by rw [Function.iterate_succ_apply']
    have e2 : R^[j + 1 + 1] u = R (R v) := by rw [Function.iterate_succ_apply', e1]
    have e3 : deriv R^[j + 1] u = deriv R v * deriv R^[j] u := by
      rw [add_comm, H.deriv_add 1 j hul, Function.iterate_one]
    rw [e1] at h1
    rw [e1, e2, e3, norm_mul, Finset.sum_range_succ, mul_add, Real.exp_add]
    set S := Real.exp (64 * C₅ ^ 3 / c * ∑ i ∈ Finset.range j, 1 / (1 + c / 2 * i) ^ 2)
    have hS : 0 < S := Real.exp_pos _
    calc _ = ‖deriv R v‖ * (‖deriv R^[j] u‖ * ‖R u - u‖) := by ring
      _ ≤ ‖deriv R v‖ * (‖R v - v‖ * S) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖deriv R v‖ * ‖R v - v‖ * S := by ring
      _ ≤ ‖R (R v) - R v‖ * (1 + 64 * C₅ ^ 3 / c / (k * (1 - ‖v‖)) ^ 2) * S :=
          mul_le_mul_of_nonneg_right h5 hS.le
      _ ≤ ‖R (R v) - R v‖ * Real.exp (64 * C₅ ^ 3 / c * (1 / (1 + c / 2 * j) ^ 2)) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 (norm_nonneg _)) hS.le
      _ = _ := by ring

omit H in
/-- **the sum for a starting point in `D_a`**, `a = 4 C₅ + 4` -/
theorem sum_HD_far (hc : 0 < c) (hc1 : c ≤ 1) (hC₅ : 1 ≤ C₅) {A : ℝ} (hA : 1 ≤ A) : ∃ M : ℝ,
    1 ≤ M ∧ ∀ (k : ℝ) (R : ℂ → ℂ),
    Map C₅ c k R → ∀ u : ℂ, (4 * C₅ + 4) / k ≤ 1 - ‖u‖ → 1 - ‖u‖ ≤ A / k → 1 / 2 ≤ ‖u‖ →
      ∀ J : ℕ, ∑ j ∈ Finset.range J, HD R^[j] u ≤ M * Real.log (10 * k) := by
  set M₁ := 2 * C₅ / c * Real.exp (64 * C₅ ^ 3 / c * (2 / (c / 2))) with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  refine ⟨2 * M₁ * A * (2 / (c / 2)) + 1 + 16 * M₁ * A / c, by
    have : 0 ≤ 2 * M₁ * A * (2 / (c / 2)) := by positivity
    have : 0 ≤ 16 * M₁ * A / c := by positivity
    linarith, fun k R H u hu huA hu2 J => ?_⟩
  classical
  have hk := H.k_pos
  have hk2 := H.two_le
  have hu1 : ‖u‖ ≤ 1 - 1 / k := by
    have : 1 / k ≤ (4 * C₅ + 4) / k := div_le_div_of_nonneg_right (by linarith) hk.le
    linarith
  have h1k : 0 < 1 / k := by positivity
  have hul : ‖u‖ < 1 := by linarith
  have hck : c / k ≤ 1 / 2 := by rw [div_le_iff₀ hk]; linarith
  -- the entry time
  have hex : ∃ j : ℕ, ‖R^[j] u‖ < 1 / 2 := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * k / c)
    have h1 := H.deficit hc hu1 n fun i _ => h i
    have h2 : 1 < c / (2 * k) * n := by
      rw [div_lt_iff₀ hc] at hn
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; linarith
    linarith [norm_nonneg (R^[n] u), h n]
  set n := Nat.find hex with hn
  have hbig : ∀ i < n, 1 / 2 ≤ ‖R^[i] u‖ := fun i hi => not_lt.1 (Nat.find_min hex hi)
  have hE0 : c / (2 * k) ≤ ‖R u - u‖ := by
    have h1 := H.contr u hu1
    have h2 := norm_sub_norm_le u (R u)
    rw [norm_sub_rev] at h2
    have h3 : c / k * (1 / 2) ≤ c / k * ‖u‖ := mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h4 : c / (2 * k) = c / k * (1 / 2) := by field_simp
    rw [h4]; linarith
  -- the derivatives
  have hder : ∀ j ≤ n, ‖deriv R^[j] u‖ ≤ M₁ := fun j hj => by
    have h1 := H.deriv_bound hc hC₅ hu j fun i hi => hbig i (by omega)
    have h2 : ‖R^[j + 1] u - R^[j] u‖ ≤ C₅ / k := by
      rw [Function.iterate_succ_apply']; exact H.near _ ((H.anti hul (Nat.zero_le j)).trans hu1)
    have h3 : Real.exp (64 * C₅ ^ 3 / c * ∑ i ∈ Finset.range j, 1 / (1 + c / 2 * i) ^ 2) ≤
        Real.exp (64 * C₅ ^ 3 / c * (2 / (c / 2))) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_inv_sq (b := c / 2) (by positivity)
          (by linarith) j) (by positivity))
    have h4 : ‖deriv R^[j] u‖ * (c / (2 * k)) ≤ C₅ / k * Real.exp (64 * C₅ ^ 3 / c * (2 / (c /
        2))) :=
      (mul_le_mul_of_nonneg_left hE0 (norm_nonneg _)).trans (h1.trans (mul_le_mul h2 h3
          (Real.exp_pos _).le (by positivity)))
    have h5 : C₅ / k * Real.exp (64 * C₅ ^ 3 / c * (2 / (c / 2))) = M₁ * (c / (2 * k)) :=
        by rw [hM₁]; field_simp
    rw [h5] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hHD : ∀ j ≤ n, HD R^[j] u ≤ 2 * M₁ * (A / k) / (1 - ‖R^[j] u‖) := fun j hj => by
    have h1 := H.iter_maps j hul
    have h2 : 1 - ‖u‖ ^ 2 ≤ 2 * (A / k) := by nlinarith [norm_nonneg u]
    have h3 : 1 - ‖R^[j] u‖ ≤ 1 - ‖R^[j] u‖ ^ 2 := by nlinarith [norm_nonneg (R^[j] u)]
    rw [HD]
    refine div_le_div₀ (by positivity) ?_ (by linarith) h3
    calc _ ≤ M₁ * (2 * (A / k)) := mul_le_mul (hder j hj) h2 (pos hul).le hM₁0.le
      _ = _ := by ring
  have hlog : 1 ≤ Real.log (10 * k) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  -- the first part of the sum
  have hsum1 : ∀ m ≤ n, ∑ j ∈ Finset.range m, HD R^[j] u ≤ 2 * M₁ * A * (2 / (c / 2))
      * Real.log (10 * k) := fun m hm => by
    have h1 : ∀ j ∈ Finset.range m, HD R^[j] u ≤ 2 * M₁ * A * (1 / (1 + c / 2 * j)) :=
        fun j hj => by
      have hj' : j < n := (Finset.mem_range.1 hj).trans_le hm
      have h2 := H.deficit hc hu1 j fun i hi => hbig i (by omega)
      have h3 : 1 + c / 2 * j ≤ k * (1 - ‖R^[j] u‖) := by
        have e : k * (1 - ‖u‖ + c / (2 * k) * j) = k * (1 - ‖u‖) + c / 2 * j := by field_simp
        have h7 := mul_le_mul_of_nonneg_left h2 hk.le
        rw [e] at h7
        rw [div_le_iff₀ hk] at hu
        linarith
      have h4 := H.iter_maps j hul
      refine (hHD j hj'.le).trans ?_
      calc 2 * M₁ * (A / k) / (1 - ‖R^[j] u‖) = 2 * M₁ * A * (1 / (k * (1 - ‖R^[j] u‖))) := by
            have : 1 - ‖R^[j] u‖ ≠ 0 := by linarith
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h3)
            (by positivity)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have hs := sum_inv (b := c / 2) (by positivity) (by linarith) m
    suffices h : Real.log (1 + c / 2 * m) ≤ Real.log (10 * k) by
      calc _ ≤ 2 * M₁ * A * (2 / (c / 2) * Real.log (1 + c / 2 * m)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ 2 * M₁ * A * (2 / (c / 2) * Real.log (10 * k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
        _ = _ := by ring
    refine Real.log_le_log (by positivity) ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp; linarith
    · have h2 := H.deficit hc hu1 (m - 1) fun i hi => hbig i (by omega)
      rw [Nat.cast_sub hm0, Nat.cast_one] at h2
      have h3 : c / (2 * k) * (m - 1) ≤ 1 := by linarith [norm_nonneg (R^[m - 1] u)]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)] at h3
      linarith
  rcases le_or_gt J n with hJ | hJ
  · refine (hsum1 J hJ).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have : 0 ≤ 16 * M₁ * A / c := by positivity
    linarith
  · -- the tail
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hJ.le
    rw [Finset.sum_range_add]
    have hnlt : ‖R^[n] u‖ ≤ 1 / 2 := (Nat.find_spec hex).le
    have h1 : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 → HD R v ≤ 1 - c / (4 * k) := fun v hv => by
      have h2 := H.HD_contr hc hv (by rw [le_sub_comm]; rw [div_le_iff₀ hk]; linarith)
      have h3 : (1 - 1 / 2) * (c / k) / 2 = c / (4 * k) := by field_simp; norm_num
      rwa [h3] at h2
    have h2 := H.sum_geom (q := c / (4 * k)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith) h1 (by norm_num) hnlt m
    have h3 : ∑ j ∈ Finset.range m, HD R^[n + j] u ≤ 4 * M₁ * (A / k) * (1 / (c / (4 * k))) := by
      have h4 : ∀ j ∈ Finset.range m, HD R^[n + j] u ≤ 4 * M₁ * (A / k) * HD R^[j] (R^[n] u) :=
          fun j _ => by
        rw [add_comm, H.HD_add j n hul, mul_comm]
        refine mul_le_mul_of_nonneg_right ((hHD n le_rfl).trans ?_) (H.HD_nonneg j (H.iter_maps n
            hul))
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ M₁ * (A / k) := by positivity
        nlinarith
      refine (Finset.sum_le_sum h4).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 4 * M₁ * (A / k) * (1 / (c / (4 * k))) = 16 * M₁ * A / c := by field_simp; norm_num
    rw [h4] at h3
    have h5 := hsum1 n le_rfl
    have h6 : 16 * M₁ * A / c ≤ 16 * M₁ * A / c * Real.log (10 * k) := le_mul_of_one_le_right (by
        positivity) hlog
    linarith

omit H in
/-- **the sum for a starting point in `D₁`** -/
theorem sum_HD (hc : 0 < c) (hc1 : c ≤ 1) (hC₅ : 1 ≤ C₅) {A : ℝ} (hA : 1 ≤ A) :
    ∃ M : ℝ,
      1 ≤ M ∧
        ∀ (k : ℝ) (R : ℂ → ℂ),
          Map C₅ c k R →
            ∀ u : ℂ,
              1 / k ≤ 1 - ‖u‖ →
                1 - ‖u‖ ≤ A / k →
                  ∀ J : ℕ, ∑ j ∈ Finset.range J, HD R^[j] u ≤ M * Real.log (10 * k) :=
  by
  set a := 4 * C₅ + 4 with ha
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * a / c)
  set A' := A + N * C₅ with hA'
  have hN0 : (0 : ℝ) ≤ N * C₅ := by positivity
  obtain ⟨M, hM, hfar⟩ := sum_HD_far (A := A') hc hc1 hC₅ (by linarith)
  set K₀ := 2 * A' + 2 * a with hK₀
  have hK₀1 : 1 ≤ K₀ := by linarith
  refine
    ⟨M + N + 2 * K₀ ^ 2 / c,
      by
      have : (0 : ℝ) ≤ 2 * K₀ ^ 2 / c := by positivity
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith, fun k R H u hu huA J => ?_⟩
  have hk := H.k_pos
  have hk2 := H.two_le
  have h1k : 0 < 1 / k := by positivity
  have hul : ‖u‖ < 1 := by linarith
  have hu1 : ‖u‖ ≤ 1 - 1 / k := by linarith
  have hlog : 1 ≤ Real.log (10 * k) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ 2 * K₀ ^ 2 / c := by positivity
  rcases lt_or_ge k K₀ with hsmall | hlarge
  · -- bounded `k`
    have h1 : ∀ v : ℂ, ‖v‖ ≤ 1 - 1 / k → HD R v ≤ 1 - c / (2 * k ^ 2) := fun v hv =>
      by
      have h2 := H.HD_contr hc hv le_rfl
      have h3 : (1 - (1 - 1 / k)) * (c / k) / 2 = c / (2 * k ^ 2) := by field_simp; ring
      rwa [h3] at h2
    have h2 :=
      H.sum_geom (q := c / (2 * k ^ 2)) (by positivity)
        (by rw [div_le_one (by positivity)]; nlinarith) h1 (by linarith) hu1 J
    have h3 : 1 / (c / (2 * k ^ 2)) ≤ 2 * K₀ ^ 2 / c := by
      rw [one_div_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hc.le
    calc
      _ ≤ 2 * K₀ ^ 2 / c := h2.trans h3
      _ ≤ (M + N + 2 * K₀ ^ 2 / c) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by linarith)
  · -- `N` steps lead into `D_a`
    have hnear : ∀ j ≤ N, 1 - ‖R^[j] u‖ ≤ (A + j * C₅) / k :=
      by
      intro j
      induction j with
      | zero => intro _; simpa using huA
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := H.near (R^[j] u) ((H.anti hul (Nat.zero_le j)).trans hu1)
        have h3 := norm_sub_norm_le (R^[j] u) (R (R^[j] u))
        rw [norm_sub_rev] at h3
        rw [Function.iterate_succ_apply']
        have e : (A + (j + 1 : ℕ) * C₅) / k = (A + j * C₅) / k + C₅ / k := by
          push_cast
          ring
        rw [e]; linarith
    have hhalf : ∀ j ≤ N, 1 / 2 ≤ ‖R^[j] u‖ := fun j hj =>
      by
      have h1 := hnear j hj
      have h2 : (A + j * C₅) / k ≤ 1 / 2 :=
        by
        rw [div_le_iff₀ hk]
        have : (j : ℝ) * C₅ ≤ N * C₅ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by linarith)
        linarith
      linarith
    have hin : a / k ≤ 1 - ‖R^[N] u‖ :=
      by
      have h1 := H.deficit hc hu1 N fun i hi => hhalf i hi.le
      have h2 : a / k ≤ c / (2 * k) * N :=
        by
        rw [div_lt_iff₀ hc] at hN
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hk (by positivity)]; nlinarith
      linarith
    have h1 := hfar k R H (R^[N] u) hin (hnear N le_rfl) (hhalf N le_rfl)
    have h2 :
      ∑ j ∈ Finset.range J, HD R^[j] u ≤ N + ∑ j ∈ Finset.range J, HD R^[j] (R^[N] u) :=
      by
      have h3 : ∑ j ∈ Finset.range J, HD R^[j] u ≤ ∑ j ∈ Finset.range (N + J), HD R^[j] u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ =>
          H.HD_nonneg j hul
      rw [Finset.sum_range_add] at h3
      have h4 : ∑ j ∈ Finset.range N, HD R^[j] u ≤ N := by
        calc
          _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => H.HD_le_one j hul
          _ = N := by simp
      have h5 :
        ∑ j ∈ Finset.range J, HD R^[N + j] u ≤ ∑ j ∈ Finset.range J, HD R^[j] (R^[N] u) :=
        Finset.sum_le_sum fun j _ =>
          by
          rw [add_comm, H.HD_add j N hul]
          exact
            mul_le_of_le_one_right (H.HD_nonneg j (H.iter_maps N hul)) (H.HD_le_one N hul)
      linarith
    have h3 := h1 J
    have h4 : (N : ℝ) ≤ N * Real.log (10 * k) := le_mul_of_one_le_right hNn hlog
    have h5 : 0 ≤ 2 * K₀ ^ 2 / c * Real.log (10 * k) := by positivity
    nlinarith

end Map
end MLC.Arc
