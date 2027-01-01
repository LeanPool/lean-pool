/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.JulExt
public import TauCeti.Topology.ClusterSet
public import LeanPool.MandelbrotLocalConnectivity.RayLC

/-!
# A criterion for the continuous extension of the Böttcher map

`F = f_c^n`, `K` the filled Julia set, `psi b` the lift of the Böttcher map `Φ` along the ray `b`.
* `dist_le_disp`: `dist(z, K) ≤ 3 |F(z) - z|` for `z ∉ K` (Harnack's inequality for the Green
  function, which `F` multiplies by `2^n`);
* `deriv_le_disp`: so `|psi_b'(u)| ≤ 12 |F(z) - z|` at `z = psi_b(u)`;
* `sum_step`: `y (1 + k y^p) ≤ B (j+1)^(-1/p)` implies `y ≤ B (j+2)^(-1/p)`;
* `ext_of_metric`: **if `F` expands a conformal metric that is bounded above and below by a factor
  `1 + κ |F(z) - z|^p` with `p < 1`, then `Φ` extends continuously to the circle.** No uniform
  expansion is needed, so the criterion applies to parabolic polynomials.

The proof is written out in `notes-review/ParaJordan-proof.md`, sections 1 and 2.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParaJ
open MLC.FinOrb MLC.ArcOrder MLC.CoverFacts MLC.HypJ MLC.RayL

variable {c : ℂ} {Φ : ℂ → ℂ} {n : ℕ}

/-! ## 1. The displacement -/

/--
**The distance to the filled Julia set is at most three times the displacement** of an iterate.
-/
theorem dist_le_disp (hΦ : Boettcher c Φ) (hn : 0 < n) {z : ℂ} (hz : 0 < Gr c z) :
    infDist z (KJ c) ≤ 3 * ‖(f c)^[n] z - z‖ :=
  by
  set d := infDist z (KJ c) with hd
  by_contra! hcon
  have he := norm_nonneg ((f c)^[n] z - z)
  have hp : ∀ w ∈ ball z d, 0 < Gr c w := fun w hw =>
    by
    refine lt_of_le_of_ne (Gr_nonneg _ _) fun h => ?_
    have h1 := infDist_le_dist_of_mem (x := z) (show w ∈ KJ c from h.symm)
    rw [mem_ball'] at hw; linarith
  have h1 :=
    (harnack (u := Gr c) (a := z) (z := (f c)^[n] z) (R := d)
        (fun w hw => Gr_harmonic hΦ w (hp w hw)) hp (mem_ball_iff_norm.2 (by linarith))).1
  rw [Gr_iter] at h1
  have h2 : (2 : ℝ) ≤ 2 ^ n := by
    calc
      (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  have h3 :
    (d - ‖(f c)^[n] z - z‖) * (2 * Gr c z) ≤ (d - ‖(f c)^[n] z - z‖) * (2 ^ n * Gr c z) :=
    by refine mul_le_mul_of_nonneg_left (by gcongr) (by linarith)
  have h4 : 0 < (d - 3 * ‖(f c)^[n] z - z‖) * Gr c z := mul_pos (by linarith) hz
  nlinarith

/-- the derivative along a ray is bounded by the displacement -/
theorem deriv_le_disp (hΦ : Boettcher c Φ) (hn : 0 < n) (b : ℝ) {u : ℝ} (hu : u ≤ 0) :
    ‖deriv (psi Φ b) u‖ ≤ 12 * ‖(f c)^[n] (psi Φ b u) - psi Φ b u‖ :=
  by
  have h1 :=
    koebe_ray hΦ (KJ_nonempty c) b one_pos le_rfl (w := (u : ℂ))
      (by rw [ofReal_im, abs_zero]; linarith [Real.pi_gt_three]) (by rwa [ofReal_re])
  have h2 :=
    dist_le_disp hΦ hn (z := psi Φ b u)
      (by rw [psi_Gr hΦ b (real_str u)]; exact re_exp_pos (real_str u))
  linarith

/-! ## 2. The recursion -/

lemma sum_step {p k B y : ℝ} (hp : 0 < p) (hp1 : p < 1) (hk : 0 < k) (hB : 0 < B)
    (hB' : 2 * 2 ^ (1 / p) ≤ k * B ^ p) (hy : 0 ≤ y) (j : ℕ)
    (h : y * (1 + k * y ^ p) ≤ B * ((j : ℝ) + 1) ^ (-(1 / p))) :
    y ≤ B * ((j : ℝ) + 2) ^ (-(1 / p)) :=
  by
  by_contra! hcon
  set e := 1 / p with he
  have he1 : 1 ≤ e := by rw [he, le_div_iff₀ hp]; linarith
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have j1 : (0 : ℝ) < j + 1 := by linarith
  have j2 : (0 : ℝ) < j + 2 := by linarith
  have hy0 : 0 < y := (by positivity : (0 : ℝ) ≤ B * ((j : ℝ) + 2) ^ (-e)).trans_lt hcon
  have h1 : k * B ^ p / (j + 2) ≤ k * y ^ p :=
    by
    have h2 : (B * ((j : ℝ) + 2) ^ (-e)) ^ p ≤ y ^ p :=
      Real.rpow_le_rpow (by positivity) hcon.le hp.le
    rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_mul j2.le,
      show -e * p = -1 by rw [he]; field_simp, Real.rpow_neg_one] at h2
    rw [mul_div_assoc, div_eq_mul_inv]; gcongr
  have h3 :
    B * ((j : ℝ) + 2) ^ (-e) * (1 + k * B ^ p / (j + 2)) < B * ((j : ℝ) + 1) ^ (-e) :=
    lt_of_lt_of_le (mul_lt_mul hcon (by linarith) (by positivity) hy) h
  have h4 : 1 + 2 ^ e * (1 / ((j : ℝ) + 1)) ≤ 1 + k * B ^ p / (j + 2) :=
    by
    have : 2 ^ e * (1 / ((j : ℝ) + 1)) ≤ 2 * 2 ^ e / (j + 2) := by
      rw [mul_one_div, div_le_div_iff₀ j1 j2]; nlinarith [Real.rpow_pos_of_pos two_pos e]
    have h5 : 2 * 2 ^ e / ((j : ℝ) + 2) ≤ k * B ^ p / (j + 2) := by gcongr
    linarith
      -- `(1 + t)^e ≤ 1 + 2^e t` on `[0, 1]`, by convexity
  have h5 : (((j : ℝ) + 2) / (j + 1)) ^ e ≤ 1 + 2 ^ e * (1 / ((j : ℝ) + 1)) :=
    by
    set t := 1 / ((j : ℝ) + 1) with ht
    have t0 : 0 ≤ t := by positivity
    have t1 : t ≤ 1 := by rw [ht, div_le_one j1]; linarith
    have h6 :=
      (convexOn_rpow he1).2 (show (1 : ℝ) ∈ Ici 0 by simp) (show (2 : ℝ) ∈ Ici 0 by simp)
        (show 0 ≤ 1 - t by linarith) t0 (by ring)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at h6
    rw [show ((j : ℝ) + 2) / (j + 1) = 1 - t + t * 2 by rw [ht]; field_simp; ring]
    linarith [mul_comm t (2 ^ e)]
  rw [Real.div_rpow j2.le j1.le] at h5
  have h7 : ((j : ℝ) + 2) ^ e / (j + 1) ^ e ≤ 1 + k * B ^ p / (j + 2) := h5.trans h4
  rw [Real.rpow_neg j2.le, Real.rpow_neg j1.le] at h3
  have a1 : 0 < ((j : ℝ) + 2) ^ e := by positivity
  have a2 : 0 < ((j : ℝ) + 1) ^ e := by positivity
  have h8 :
    B * ((j : ℝ) + 1) ^ (-e) ≤ B * ((j : ℝ) + 2) ^ (-e) * (1 + k * B ^ p / (j + 2)) :=
    by
    rw [Real.rpow_neg j2.le, Real.rpow_neg j1.le]
    calc
      B * (((j : ℝ) + 1) ^ e)⁻¹ =
          B * (((j : ℝ) + 2) ^ e)⁻¹ * (((j : ℝ) + 2) ^ e / (j + 1) ^ e) :=
        by field_simp
      _ ≤ _ := by gcongr
  rw [Real.rpow_neg j2.le, Real.rpow_neg j1.le] at h8
  linarith

/-! ## 3. The extension -/

/-- the points of potential `≤ 1` outside the filled Julia set -/
def Ann (c : ℂ) : Set ℂ := {z | 0 < Gr c z ∧ Gr c z ≤ 1}

lemma psi_ann (hΦ : Boettcher c Φ) (b : ℝ) {u : ℝ} (hu : u ≤ 0) : psi Φ b u ∈ Ann c := by
  have h := psi_Gr hΦ b (real_str u)
  rw [← ofReal_exp, ofReal_re] at h
  exact ⟨by rw [h]; exact Real.exp_pos _, by rw [h]; exact Real.exp_le_one_iff.2 hu⟩

/--
`s` is the inverse of the density of a conformal metric on the points of potential `≤ 1`; `F =
f^n` expands the metric by the factor `1 + κ |F(z) - z|^p`, `p < 1`.
-/
structure Metr (c : ℂ) (n : ℕ) (s : ℂ → ℝ) (s₀ s₁ κ p : ℝ) : Prop where
  s0 : 0 < s₀
  k0 : 0 < κ
  p0 : 0 < p
  p1 : p < 1
  lo : ∀ z ∈ Ann c, s₀ ≤ s z
  hi : ∀ z ∈ Ann c, s z ≤ s₁
  exp :
    ∀ z ∈ Ann c,
      (f c)^[n] z ∈ Ann c →
        s ((f c)^[n] z) * (1 + κ * ‖(f c)^[n] z - z‖ ^ p) ≤ s z * ‖deriv (f c)^[n] z‖

variable {s : ℂ → ℝ} {s₀ s₁ κ p : ℝ}

/-- **The derivatives along the rays are bounded by a summable sequence.** -/
theorem deriv_decay (hΦ : Boettcher c Φ) (hn : 0 < n) (M : Metr c n s s₀ s₁ κ p) : ∃ B > 0,
    ∀ (j : ℕ) (b u : ℝ), u ≤ -(j * (n * Real.log 2)) → -((j + 1) * (n * Real.log 2)) ≤ u →
    ‖deriv (psi Φ b) u‖ ≤ B * ((j : ℝ) + 1) ^ (-(1 / p)) := by
  have hs0 := M.s0; have hk := M.k0; have hp := M.p0
  set T := n * Real.log 2 with hT
  have hT0 : 0 < T := mul_pos (by exact_mod_cast hn) (Real.log_pos one_lt_two)
  have hs1 : 0 < s₁ := hs0.trans_le ((M.lo _ (psi_ann hΦ 0 le_rfl)).trans (M.hi _ (psi_ann hΦ 0
      le_rfl)))
  -- a bound for all derivatives
  obtain ⟨D, hD⟩ : ∃ D, ∀ (b u : ℝ), u ≤ 0 → ‖deriv (psi Φ b) u‖ ≤ D := by
    obtain ⟨D, -, hD⟩ := boe_bdd hΦ (Real.exp 1)
    obtain ⟨x, hx⟩ := KJ_nonempty c
    refine ⟨4 * (D + ‖x‖), fun b u hu => ?_⟩
    have h1 := koebe_ray hΦ (KJ_nonempty c) b one_pos le_rfl (w := (u : ℂ))
        (by rw [ofReal_im, abs_zero]; linarith [Real.pi_gt_three]) (by rwa [ofReal_re])
    have h2 := infDist_le_dist_of_mem (x := psi Φ b u) hx
    have h3 : ‖psi Φ b u‖ ≤ D := by
      rw [psi_real, Crossing.rayG]
      refine hD _ ?_ ?_ <;> rw [Crossing.norm_exp_ray]
      · exact Real.one_lt_exp_iff.2 (Real.exp_pos u)
      · exact Real.exp_le_exp.2 (Real.exp_le_one_iff.2 hu)
    rw [dist_eq_norm] at h2
    linarith [norm_sub_le (psi Φ b u) x]
  let q : ℝ → ℝ → ℝ := fun b u => ‖deriv (psi Φ b) u‖ / s (psi Φ b u)
  have hq0 : ∀ b, ∀ u ≤ (0 : ℝ), 0 ≤ q b u := fun b u hu => div_nonneg (norm_nonneg _)
      (hs0.le.trans (M.lo _ (psi_ann hΦ b hu)))
  set k := κ * (s₀ / 12) ^ p with hk'
  have hk0 : 0 < k := by positivity
  -- one step
  have step : ∀ b, ∀ u ≤ (0 : ℝ), q b (u - T) * (1 + k * q b (u - T) ^ p) ≤ q (2 ^ n * b) u :=
      fun b u hu => by
    have hu' : u - T ≤ 0 := by linarith
    set z := psi Φ b (u - T : ℝ) with hz
    have hF : (f c)^[n] z = psi Φ (2 ^ n * b) u := by
      rw [hz, psi_step hΦ n b (real_str _)]; congr 1; rw [← hT]; push_cast; ring
    have hzA := psi_ann hΦ b hu'
    have hFA : (f c)^[n] z ∈ Ann c := by rw [hF]; exact psi_ann hΦ _ hu
    have h1 := M.exp z hzA hFA
    have hsz : 0 < s z := hs0.trans_le (M.lo z hzA)
    have hsF : 0 < s ((f c)^[n] z) := hs0.trans_le (M.lo _ hFA)
    -- the chain rule
    have hd : deriv (psi Φ (2 ^ n * b)) u = deriv (f c)^[n] z * deriv (psi Φ b) (u - T : ℝ) := by
      have e1 := ((iter_diff c n z).hasDerivAt).comp ((u - T : ℝ) : ℂ) (((psi_diff hΦ
          b).differentiableAt (str_open.mem_nhds (real_str (u - T)))).hasDerivAt)
      have e2 : HasDerivAt (fun w => psi Φ (2 ^ n * b) (w + (T : ℂ))) (deriv (psi Φ (2 ^ n * b))
          u) ((u - T : ℝ) : ℂ) := by
        have := ((psi_diff hΦ (2 ^ n * b)).differentiableAt (str_open.mem_nhds (real_str
            u))).hasDerivAt
        refine HasDerivAt.comp_add_const _ (T : ℂ) ?_
        rwa [show ((u - T : ℝ) : ℂ) + T = u by push_cast; ring]
      exact e2.unique (e1.congr_of_eventuallyEq (by
        filter_upwards [str_open.mem_nhds (real_str (u - T))]
        with w hw using (psi_step hΦ n b hw).symm))
    have h2 := deriv_le_disp hΦ hn b hu'
    have h3 : s₀ / 12 * q b (u - T) ≤ ‖(f c)^[n] z - z‖ := by
      have h4 : q b (u - T) * s z = ‖deriv (psi Φ b) (u - T : ℝ)‖ := div_mul_cancel₀ _ hsz.ne'
      have h5 : q b (u - T) * s₀ ≤ q b (u - T) * s z := mul_le_mul_of_nonneg_left (M.lo z hzA)
          (hq0 b _ hu')
      linarith
    have h4 : k * q b (u - T) ^ p ≤ κ * ‖(f c)^[n] z - z‖ ^ p := by
      rw [hk', mul_assoc, ← Real.mul_rpow (by positivity) (hq0 b _ hu')]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (by positivity)
          (hq0 b _ hu')) h3 hp.le) hk.le
    have h5 : q (2 ^ n * b) u = ‖deriv (f c)^[n] z‖ * ‖deriv (psi Φ b) (u - T : ℝ)‖ / s ((f c)^[n]
        z) := by
      change ‖deriv (psi Φ (2 ^ n * b)) u‖ / s (psi Φ (2 ^ n * b) u) = _
      rw [hd, norm_mul, hF]
    rw [h5, le_div_iff₀ hsF]
    calc q b (u - T) * (1 + k * q b (u - T) ^ p) * s ((f c)^[n] z) ≤ q b (u - T) * (1 + κ * ‖(f
        c)^[n] z - z‖ ^ p) * s ((f c)^[n] z) := by
          have := hq0 b _ hu'; gcongr
      _ = q b (u - T) * (s ((f c)^[n] z) * (1 + κ * ‖(f c)^[n] z - z‖ ^ p)) := by ring
      _ ≤ q b (u - T) * (s z * ‖deriv (f c)^[n] z‖) := mul_le_mul_of_nonneg_left h1 (hq0 b _ hu')
      _ = _ := by change ‖deriv (psi Φ b) (u - T : ℝ)‖ / s z * (s z * _) = _; field_simp
  -- the constant
  obtain ⟨B, hB, hB1, hB2⟩ : ∃ B > 0, D / s₀ ≤ B ∧ 2 * 2 ^ (1 / p) ≤ k * B ^ p := by
    have h1 : Tendsto (fun B : ℝ => k * B ^ p) atTop atTop := (tendsto_rpow_atTop
        hp).const_mul_atTop hk0
    obtain ⟨B, h2, h3, h4⟩ := ((h1.eventually_ge_atTop (2 * 2 ^ (1 / p))).and
        ((eventually_ge_atTop (D / s₀)).and (eventually_gt_atTop 0))).exists
    exact ⟨B, h4, h3, h2⟩
  have key : ∀ (j : ℕ) (b u : ℝ), u ≤ -(j * T) → q b u ≤ B * ((j : ℝ) + 1) ^ (-(1 / p))
      ∨ u < -((j + 1) * T) := fun j => by
    induction j with
    | zero =>
      intro b u hu
      left
      have hu' : u ≤ 0 := by simpa using hu
      rw [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      refine le_trans ?_ hB1
      exact div_le_div₀ ((norm_nonneg _).trans (hD b u hu')) (hD b u hu') hs0 (M.lo _ (psi_ann hΦ
          b hu'))
    | succ j ih =>
      intro b u hu
      push_cast at hu ⊢
      by_cases h : u < -((j + 1 + 1) * T)
      · exact Or.inr h
      · left
        have h1 : u + T ≤ -(j * T) := by linarith
        have h1' : u + T ≤ 0 := h1.trans
          (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg j) hT0.le))
        have h2 := (ih (2 ^ n * b) (u + T) h1).resolve_right (by linarith)
        have h3 := step b (u + T) h1'
        rw [add_sub_cancel_right] at h3
        have := sum_step hp M.p1 hk0 hB hB2 (hq0 b u (by linarith)) j (h3.trans h2)
        rwa [show (j : ℝ) + 1 + 1 = j + 2 by ring]
  refine ⟨B * s₁, by positivity, fun j b u hu hu' => ?_⟩
  have h0 : u ≤ 0 := hu.trans (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hT0.le; linarith)
  have h1 := (key j b u hu).resolve_right (not_lt.2 hu')
  have hsz := M.lo _ (psi_ann hΦ b h0)
  have h2 : q b u * s (psi Φ b u) = ‖deriv (psi Φ b) u‖ := div_mul_cancel₀ _ (hs0.trans_le hsz).ne'
  rw [← h2]
  calc q b u * s (psi Φ b u) ≤ (B * ((j : ℝ) + 1) ^ (-(1 / p))) * s₁ := mul_le_mul h1 (M.hi _
      (psi_ann hΦ b h0)) (hs0.le.trans hsz) (by positivity)
    _ = _ := by ring

/-- the rays converge uniformly -/
theorem unif_cauchy (hΦ : Boettcher c Φ) (hn : 0 < n) (M : Metr c n s s₀ s₁ κ p) {ε : ℝ}
    (hε : 0 < ε) : ∃ S ≤ (0 : ℝ), ∀ b, ∀ u ≤ S, ∀ u' ≤ S, ‖psi Φ b u - psi Φ b u'‖ ≤ ε :=
  by
  obtain ⟨B, hB, hd⟩ := deriv_decay hΦ hn M
  set T := n * Real.log 2 with hT
  have hT0 : 0 < T := mul_pos (by exact_mod_cast hn) (Real.log_pos one_lt_two)
  have he : 1 < 1 / p := by rw [lt_div_iff₀ M.p0]; linarith [M.p1]
  let a : ℕ → ℝ := fun j => B * T * ((j : ℝ) + 1) ^ (-(1 / p))
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have ha : Summable a :=
    by
    have h1 : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ (-(1 / p)) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
    exact (h1.congr fun j => by push_cast; rfl).mul_left _
  have h1 :
    ∀ (j : ℕ) (b u u' : ℝ),
      u ∈ Icc (-((j + 1) * T)) (-(j * T)) →
        u' ∈ Icc (-((j + 1) * T)) (-(j * T)) → ‖psi Φ b u - psi Φ b u'‖ ≤ a j :=
    by
    intro j b u u' hu hu'
    have h2 :=
      (convex_Icc (-(((j : ℝ) + 1) * T)) (-(j * T))).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x : ℝ => psi Φ b x) (f' := fun x : ℝ => deriv (psi Φ b) x) (C :=
        B * ((j : ℝ) + 1) ^ (-(1 / p)))
        (fun x _ =>
          (((psi_diff hΦ b).differentiableAt
                (str_open.mem_nhds (real_str x))).hasDerivAt.comp_ofReal).hasDerivWithinAt)
        (fun x hx => hd j b x (mem_Icc.1 hx).2 (mem_Icc.1 hx).1) hu' hu
    refine h2.trans ?_
    have h3 : ‖u - u'‖ ≤ T := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hu.1, hu.2, hu'.1, hu'.2]
    calc _ ≤ B * ((j : ℝ) + 1) ^ (-(1 / p)) * T := by gcongr
      _ = a j := by ring
  -- The tail of the series bounds the accumulated variation.
  have h2 := tendsto_sum_nat_add a
  obtain ⟨J, hJ⟩ := (h2.eventually (gt_mem_nhds (half_pos hε))).exists
  have h3 :
    ∀ (m : ℕ) (b u : ℝ),
      u ∈ Icc (-((J + m + 1) * T)) (-((J + m) * T)) →
        ‖psi Φ b u - psi Φ b (-(J * T) : ℝ)‖ ≤ ∑ i ∈ Finset.range (m + 1), a (i + J) :=
    fun m => by
    induction m with
    | zero =>
      intro b u hu
      rw [Finset.sum_range_one, zero_add]
      refine h1 J b _ _ (by simpa using hu) ⟨by linarith, le_rfl⟩
    | succ m ih =>
      intro b u hu
      push_cast at hu
      rw [Finset.sum_range_succ]
      have h4 := ih b (-((J + m + 1) * T)) ⟨le_rfl, by linarith⟩
      have h5 :=
        h1 (m + 1 + J) b u (-((J + m + 1) * T))
          (by push_cast; constructor <;> linarith [hu.1, hu.2])
          (by push_cast; constructor <;> linarith)
      have h6 :=
        norm_sub_le_norm_sub_add_norm_sub (psi Φ b u) (psi Φ b (-((J + m + 1) * T) : ℝ))
          (psi Φ b (-(J * T) : ℝ))
      linarith
  have h4 : ∀ b, ∀ u ≤ -(J * T), ‖psi Φ b u - psi Φ b (-(J * T) : ℝ)‖ ≤ ε / 2 :=
    fun b u hu => by
    set m := ⌊(-u) / T - J⌋₊ with hm
    have h5 : 0 ≤ (-u) / T - J := by rw [sub_nonneg, le_div_iff₀ hT0]; linarith
    have h6 := Nat.floor_le h5; have h7 := Nat.lt_floor_add_one ((-u) / T - J)
    rw [← hm] at h6 h7
    have h8 : (J + m) * T ≤ -u := by rw [← le_div_iff₀ hT0]; linarith
    have h9 : -u ≤ (J + m + 1) * T := by rw [← div_le_iff₀ hT0]; linarith
    refine (h3 m b u ⟨by linarith, by linarith⟩).trans (le_trans ?_ hJ.le)
    exact ((summable_nat_add_iff J).2 ha).sum_le_tsum _ fun i _ => ha0 _
  refine
    ⟨-(J * T), by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hT0.le; linarith,
      fun b u hu u' hu' => ?_⟩
  have :=
    norm_sub_le_norm_sub_add_norm_sub (psi Φ b u) (psi Φ b (-(J * T) : ℝ)) (psi Φ b u')
  have h5 := h4 b u hu; have h6 := h4 b u' hu'
  rw [norm_sub_rev] at h6; linarith

lemma ext_cl : closure {w : ℂ | 1 < ‖w‖} = {w | 1 ≤ ‖w‖} :=
  subset_antisymm
    (closure_minimal (fun _ h => (show 1 < ‖_‖ from h).le)
      (isClosed_le continuous_const continuous_norm))
    fun _ h => ArmWire.ext_sub h

/-- a continuous extension of the Böttcher map covers the Julia set -/
theorem front_sub (hΦ : Boettcher c Φ) {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ {z | 1 ≤ ‖z‖})
    (hψe : EqOn ψ Φ {z | 1 < ‖z‖}) : frontier {z | Gr c z = 0} ⊆ ψ '' sphere 0 1 :=
  fun x hx =>
  by
  have hKc : IsClosed {z | Gr c z = 0} :=
    isClosed_eq (Delay.Gr_continuous c) continuous_const
  have hx0 : Gr c x = 0 := hKc.frontier_subset hx
  have h1 : x ∈ closure {z | Gr c z = 0}ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hx; exact hx.2
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 h1
  have h2 : ∀ j, ∃ v : ℂ, 1 < ‖v‖ ∧ Φ v = u j := fun j =>
    boettcher_onto hΦ (lt_of_le_of_ne (Gr_nonneg c _) fun h => hu j h.symm)
  choose v hv hvu using h2
  have h3 : Tendsto (fun j => Real.log ‖v j‖) atTop (𝓝 0) :=
    by
    rw [← hx0]
    refine (((Delay.Gr_continuous c).tendsto x).comp hut).congr fun j => ?_
    rw [Function.comp, ← hvu j, Gr_boettcher hΦ (hv j)]
  have h4 : Tendsto (fun j => ‖v j‖) atTop (𝓝 1) :=
    by
    have :=
      ((Real.continuous_exp.tendsto _).comp h3).congr fun j =>
        Real.exp_log (one_pos.trans (hv j))
    rwa [Real.exp_zero] at this
  obtain ⟨b, hb⟩ := h4.bddAbove_range
  obtain ⟨a, -, s, hs, hsa⟩ :=
    (isCompact_closedBall (0 : ℂ) b).tendsto_subseq fun j =>
      mem_closedBall_zero_iff.2 (hb (mem_range_self j))
  have h5 : ‖a‖ = 1 :=
    tendsto_nhds_unique ((continuous_norm.tendsto a).comp hsa) (h4.comp hs.tendsto_atTop)
  refine ⟨a, mem_sphere_zero_iff_norm.2 h5, ?_⟩
  have h6 : Tendsto (v ∘ s) atTop (𝓝[{z | 1 ≤ ‖z‖}] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hsa, Eventually.of_forall fun j => (hv (s j)).le⟩
  exact
    tendsto_nhds_unique
      (((hψ a h5.ge).tendsto.comp h6).congr fun j => by
        rw [Function.comp, Function.comp, hψe (hv (s j)), hvu]; rfl)
      (hut.comp hs.tendsto_atTop)

/-- every point outside the closed disk is `exp (exp u + 2πib)` -/
lemma exists_polar {w : ℂ} (hw : 1 < ‖w‖) :
    ∃ b : ℝ, w = exp (exp ((Real.log (Real.log ‖w‖) : ℝ) : ℂ) + 2 * π * I * b) :=
  by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
  refine ⟨arg w / (2 * π), ?_⟩
  rw [← ofReal_exp, Real.exp_log (Real.log_pos hw)]
  conv_lhs => rw [← exp_log hw0]
  congr 1
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.log]; push_cast; field_simp

/-- **The criterion.** If `F = f_c^n` expands a metric, bounded above and below, by the factor `1
+ κ |F(z) - z|^p`, `p < 1`, then the Böttcher map extends continuously to the circle, and the
Julia set is a continuous image of the circle. -/
theorem ext_of_metric (hΦ : Boettcher c Φ) (hn : 0 < n) (M : Metr c n s s₀ s₁ κ p) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ {z | 1 ≤ ‖z‖} ∧ EqOn ψ Φ {z | 1 < ‖z‖} ∧ frontier {z | Gr c z = 0}
        ⊆ ψ '' sphere 0 1 := by
  have hc := hΦ.diff.continuousOn
  obtain ⟨ψ, h1, h2⟩ := TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists (U :=
      {w : ℂ | 1 < ‖w‖}) (f := Φ) hc fun w hw ε hε => by
    have hwn : ‖w‖ = 1 := by
      rw [isOpen_out.frontier_eq, ext_cl] at hw
      exact le_antisymm (not_lt.1 hw.2) hw.1
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hwn]; exact one_pos)
    obtain ⟨S, hS, h⟩ := unif_cauchy hΦ hn M (show 0 < ε / 4 by positivity)
    set R := Real.exp (Real.exp S) with hR
    have hR1 : 1 < R := Real.one_lt_exp_iff.2 (Real.exp_pos S)
    have hn1 : ∀ z : ℂ, z ≠ 0 → ‖(R : ℂ) * (z / ‖z‖)‖ = R := fun z hz => by
      rw [norm_mul, norm_div, norm_real, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz),
          mul_one, Real.norm_of_nonneg (by linarith)]
    -- the value on the ray of `z` at the radius `R`
    have h3 : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ≤ R → ‖Φ z - Φ (R * (z / ‖z‖))‖ ≤ ε / 4 := fun z hz hzR => by
      obtain ⟨b, hb⟩ := exists_polar hz
      have hl := Real.log_pos hz
      have e1 : Φ z = psi Φ b (Real.log (Real.log ‖z‖)) := by rw [psi, ← hb]
      have e2 : Φ (R * (z / ‖z‖)) = psi Φ b S := by
        rw [psi]; congr 1
        have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (one_pos.trans hz).ne'
        have e3 : z / ‖z‖ = exp (2 * π * I * b) := by
          rw [div_eq_iff hz']
          conv_lhs => rw [hb, ← ofReal_exp, Real.exp_log hl, exp_add, ← ofReal_exp,
              Real.exp_log (one_pos.trans hz)]
          ring
        rw [e3, hR, exp_add]; push_cast; rfl
      rw [e1, e2]
      refine h b _ ?_ _ le_rfl
      rw [← Real.exp_le_exp, Real.exp_log hl, ← Real.exp_le_exp, Real.exp_log (one_pos.trans hz)];
          exact hzR
    -- continuity on the circle of radius `R`
    have h4 : ContinuousAt (fun z : ℂ => Φ (R * (z / ‖z‖))) w := by
      have h5 : ContinuousAt (fun z : ℂ => (R : ℂ) * (z / ‖z‖)) w := by
        refine continuousAt_const.mul (continuousAt_id.div (continuous_ofReal.continuousAt.comp
            continuous_norm.continuousAt) ?_)
        exact_mod_cast norm_ne_zero_iff.2 hw0
      exact ContinuousAt.comp (f := fun z : ℂ => (R : ℂ) * (z / ‖z‖)) (g := Φ) (hc.continuousAt
          (isOpen_out.mem_nhds (show 1 < ‖_‖ by rw [hn1 w hw0]; exact hR1))) h5
    have h6 : ∀ᶠ z in 𝓝 w, ‖z‖ < R ∧ dist (Φ (R * (z / ‖z‖))) (Φ (R * (w / ‖w‖))) < ε / 8 :=
      ((continuous_norm.tendsto w).eventually (gt_mem_nhds (show ‖w‖ < R by rw [hwn]; exact
          hR1))).and ((Metric.tendsto_nhds.1 h4) _ (by positivity))
    obtain ⟨δ, hδ, h7⟩ := Metric.eventually_nhds_iff_ball.1 h6
    refine ⟨δ, hδ, fun x hx y hy => ?_⟩
    obtain ⟨x1, x2⟩ := h7 x hx.2; obtain ⟨y1, y2⟩ := h7 y hy.2
    have x3 := h3 x hx.1 x1.le; have y3 := h3 y hy.1 y1.le
    rw [← dist_eq_norm] at x3 y3
    rw [dist_comm] at y3 y2
    have := dist_triangle4 (Φ x) (Φ (R * (x / ‖x‖))) (Φ (R * (y / ‖y‖))) (Φ y)
    have := dist_triangle (Φ (R * (x / ‖x‖))) (Φ (R * (w / ‖w‖))) (Φ (R * (y / ‖y‖)))
    linarith
  rw [ext_cl] at h1
  exact ⟨ψ, h1, h2, front_sub hΦ h1 h2⟩

end MLC.ParaJ
