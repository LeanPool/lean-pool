/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LeastActionProjectile.LeastAction
public import LeanPool.LeastActionProjectile.LocalMinima
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeastActionProjectile

public theorem problem_exists_least_action :
    ∀ {f h g : ℝ}, 0 < f → 0 < h → 0 < g →
      ∃ γ : Curve f h g, (∀ δ : Curve f h g, γ.action ≤ δ.action) ∧
        γ.action = if g ^ 2 < f * h then min (lowerAction f (2 * g) h) (brokenAction f h)
          else brokenAction f h :=
  _root_.LeastActionProjectile.exists_least_action

public theorem problem_min_le_action :
    ∀ {f h g : ℝ} (γ : Curve f h g), 0 < f →
      min (lowerAction f (2 * g) h) (brokenAction f h) ≤ γ.action :=
  _root_.LeastActionProjectile.Curve.min_le_action

public theorem problem_brokenLine_isLocalMin :
    ∀ {f h g : ℝ} (hf : 0 < f) (hh : 0 < h), 0 < g → (brokenLine g hf hh).IsLocalMin :=
  _root_.LeastActionProjectile.brokenLine_isLocalMin

public theorem problem_lowerParabola_isLocalMin :
    ∀ {f h g r : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g), 0 < r →
      ∀ hr : r ^ 2 = f * h - g ^ 2,
        (parabola hg hr (add_sub_two_mul_pos hf hh hg hr)).IsLocalMin :=
  _root_.LeastActionProjectile.lowerParabola_isLocalMin

public theorem problem_upperParabola_not_isLocalMin :
    ∀ {f h g R : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g), 0 < R →
      ∀ hr : (-R) ^ 2 = f * h - g ^ 2,
        ¬ (parabola hg hr (add_sub_two_mul_pos hf hh hg hr)).IsLocalMin :=
  _root_.LeastActionProjectile.upperParabola_not_isLocalMin

public theorem problem_tangentParabola_not_isLocalMin :
    ∀ {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g) (hgg : g ^ 2 = f * h),
      ¬ (parabola (r := 0) hg (show (0 : ℝ) ^ 2 = f * h - g ^ 2 by rw [hgg]; ring)
        (show 0 < f + h - 2 * 0 by linarith)).IsLocalMin :=
  _root_.LeastActionProjectile.tangentParabola_not_isLocalMin

public theorem problem_brokenAction_lt_upperAction :
    ∀ {f h g : ℝ}, 0 < f → 0 < h → g ≠ 0 → g ^ 2 ≤ f * h →
      brokenAction f h < upperAction f (2 * g) h :=
  _root_.LeastActionProjectile.brokenAction_lt_upperAction
