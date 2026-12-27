/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-!
# Local dynamics at a fixed point with multiplier one

`P(u) = u + u^(N+1) g(u)` near `0`, `g(0) = A ≠ 0` (`Par P g N A`). In the coordinate `Z(u) =
-1/(N A u^N)` the map is nearly the translation by `1` (`Par.near_one`). By hand, without Fatou
coordinates:
* `W N A R = {Re Z + |Im Z| ≥ R}`: the attracting petals, of opening more than `π` in the
  coordinate `Z`; `P` maps `W R` into `W (R + 1/2)` (`Par.W_step`);
* `Par.W_gap`: a point with image outside `W R` has distance at least `η |u|^(N+1)` from `W R`;
* `Par.absorb`: an orbit that tends to `0` without meeting it enters the interior of `W R`;
* `Par.expand`: **outside the petals `|P'(u)| ≥ 1 + κ |P(u) - u|^(N/(N+1))`**.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.ParaJ

/-- the approximate Fatou coordinate -/
noncomputable def Zc (N : ℕ) (A u : ℂ) : ℂ := -(N * A * u ^ N)⁻¹

/-- the petals -/
def W (N : ℕ) (A : ℂ) (R : ℝ) : Set ℂ := {u | u ≠ 0 ∧ R ≤ (Zc N A u).re + |(Zc N A u).im|}

/-- `P(u) = u + u^(N+1) g(u)` near `0`, with `g(0) = A ≠ 0` -/
structure Par (P g : ℂ → ℂ) (N : ℕ) (A : ℂ) : Prop where
  hN : 0 < N
  hA : A ≠ 0
  an : AnalyticAt ℂ g 0
  g0 : g 0 = A
  eq : ∀ᶠ u in 𝓝 0, P u = u + u ^ (N + 1) * g u

variable {P g : ℂ → ℂ} {N : ℕ} {A : ℂ} {R : ℝ}

lemma inv_pow_near (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℂ, ‖h‖ < δ → ‖((1 + h) ^ N)⁻¹ - 1 + N * h‖ ≤ ε * ‖h‖ :=
  by
  have h1 : HasDerivAt (fun h : ℂ => ((1 + h) ^ N)⁻¹) (-N) 0 :=
    by
    have h2 : HasDerivAt (fun h : ℂ => (1 + h) ^ N) (N * (1 + 0) ^ (N - 1) * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_add 1).pow N
    have h3 := h2.inv (by simp)
    have e : (fun h : ℂ => ((1 + h) ^ N)⁻¹) = (fun h : ℂ => (1 + h) ^ N)⁻¹ := rfl
    rw [e]; simpa using h3
  obtain ⟨δ, hδ, h2⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((hasDerivAt_iff_isLittleO.1 h1).def hε)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have h3 := h2 h (mem_ball_zero_iff.2 hh)
  simp only [sub_zero, add_zero, one_pow, inv_one, smul_eq_mul] at h3
  rwa [show ((1 + h) ^ N)⁻¹ - 1 + N * h = ((1 + h) ^ N)⁻¹ - 1 - h * -N by ring]

lemma Zc_mul (u h : ℂ) : Zc N A (u * (1 + h)) = Zc N A u * ((1 + h) ^ N)⁻¹ := by
  unfold Zc; rw [mul_pow, ← mul_assoc, mul_inv]; ring

lemma abs_re_im (z w : ℂ) : z.re + |z.im| - 2 * ‖w - z‖ ≤ w.re + |w.im| := by
  have h1 := abs_re_le_norm (w - z); have h2 := abs_im_le_norm (w - z)
  rw [sub_re] at h1; rw [sub_im] at h2
  have h3 := (abs_le.1 h1).1
  have h4 := abs_sub_abs_le_abs_sub z.im w.im
  rw [abs_sub_comm] at h4; linarith

section
variable (E : Par P g N A)
include E

omit E in
lemma Z_norm (u : ℂ) : ‖Zc N A u‖ = (N * ‖A‖ * ‖u‖ ^ N)⁻¹ := by
  rw [Zc, norm_neg, norm_inv, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]

lemma Par.NA_pos : 0 < N * ‖A‖ := mul_pos (by exact_mod_cast E.hN) (norm_pos_iff.2 E.hA)

lemma Par.P0 : P 0 = 0 := by have := E.eq.self_of_nhds; simpa using this

lemma Par.Z_mul_pow {u : ℂ} (hu : u ≠ 0) : ‖Zc N A u‖ * ‖u‖ ^ N = (N * ‖A‖)⁻¹ := by
  have := norm_pos_iff.2 hu; have := E.NA_pos
  rw [Z_norm, mul_inv]; field_simp

/-- bounds for the map near `0` -/
lemma Par.bds :
    ∃ ρ > 0,
      ∀ u,
        ‖u‖ < ρ →
          P u = u + u ^ (N + 1) * g u ∧
            ‖g u‖ ≤ 2 * ‖A‖ ∧ ‖P u - u‖ ≤ 2 * ‖A‖ * ‖u‖ ^ (N + 1) :=
  by
  have h1 : ∀ᶠ u in 𝓝 0, ‖g u‖ < 2 * ‖A‖ :=
    (E.an.continuousAt.norm.tendsto).eventually
      (gt_mem_nhds (by rw [E.g0]; have := norm_pos_iff.2 E.hA; linarith))
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 (E.eq.and h1)
  refine ⟨ρ, hρ, fun u hu => ?_⟩
  obtain ⟨h2, h3⟩ := h u (mem_ball_zero_iff.2 hu)
  refine ⟨h2, h3.le, ?_⟩
  rw [h2, add_sub_cancel_left, norm_mul, norm_pow, mul_comm]; gcongr

/-- **In the coordinate `Z` the map is nearly the translation by one.** -/
theorem Par.near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ u, u ≠ 0 → ‖u‖ < ρ → P u ≠ 0 ∧ ‖Zc N A (P u) - Zc N A u - 1‖ ≤ ε :=
  by
  have hA := norm_pos_iff.2 E.hA
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  obtain ⟨δ, hδ, h1⟩ := inv_pow_near N (ε := ε / 4) (by positivity)
  obtain ⟨ρ₀, hρ₀, h2⟩ := E.bds
  have h3 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖g u - A‖ < ε / 2 * ‖A‖ :=
    by
    have := (E.an.continuousAt.sub (continuousAt_const (y := A))).norm.tendsto
    refine this.eventually (gt_mem_nhds ?_)
    simp only [Pi.sub_apply, E.g0, sub_self, norm_zero]; positivity
  have h4 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u ^ N * g u‖ < min δ 1 :=
    by
    have : ContinuousAt (fun u => ‖u ^ N * g u‖) 0 :=
      ((continuousAt_id.pow N).mul E.an.continuousAt).norm
    refine this.tendsto.eventually (gt_mem_nhds ?_)
    simp only [zero_pow E.hN.ne', zero_mul, norm_zero]; positivity
  obtain ⟨ρ₁, hρ₁, h5⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and h4)
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, fun u hu hu' => ?_⟩
  obtain ⟨e1, e2, -⟩ := h2 u (hu'.trans_le (min_le_left _ _))
  obtain ⟨e3, e4⟩ := h5 u (mem_ball_zero_iff.2 (hu'.trans_le (min_le_right _ _)))
  set h := u ^ N * g u with hh
  have hP : P u = u * (1 + h) := by rw [e1, hh]; ring
  have h1h : 1 + h ≠ 0 := fun e =>
    by
    have : h = -1 := by linear_combination e
    rw [this, norm_neg, norm_one] at e4;
    exact absurd (e4.trans_le (min_le_right _ _)) (lt_irrefl _)
  refine ⟨by rw [hP]; exact mul_ne_zero hu h1h, ?_⟩
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast E.hN.ne'
  have e5 : Zc N A u * (N * h) = -(g u / A) :=
    by
    have := pow_ne_zero N hu; have := E.hA
    rw [Zc, hh]; field_simp
  have e6 :
    Zc N A (P u) - Zc N A u - 1 =
      Zc N A u * (((1 + h) ^ N)⁻¹ - 1 + N * h) + (g u - A) / A :=
    by
    have : (g u - A) / A = g u / A - 1 := by rw [sub_div, div_self E.hA]
    rw [hP, Zc_mul, this, mul_add, e5]; ring
  rw [e6]
  refine (norm_add_le _ _).trans ?_
  have e7 : ‖(g u - A) / A‖ ≤ ε / 2 := by rw [norm_div, div_le_iff₀ hA]; exact e3.le
  have e8 : ‖Zc N A u * (((1 + h) ^ N)⁻¹ - 1 + N * h)‖ ≤ ε / 2 :=
    by
    rw [norm_mul]
    have h6 := h1 h (e4.trans_le (min_le_left _ _))
    have h7 : ‖Zc N A u‖ * ‖h‖ ≤ 2 := by
      rw [hh, norm_mul, norm_pow, ← mul_assoc, E.Z_mul_pow hu, inv_mul_le_iff₀ E.NA_pos];
      nlinarith
    calc
      _ ≤ ‖Zc N A u‖ * (ε / 4 * ‖h‖) := by gcongr
      _ = ε / 4 * (‖Zc N A u‖ * ‖h‖) := by ring
      _ ≤ ε / 4 * 2 := by gcongr
      _ = ε / 2 := by ring
  linarith

/-! ## The petals -/

omit E in
lemma W_norm {u : ℂ} (h : u ∈ W N A R) : R ≤ 2 * ‖Zc N A u‖ := by
  have h1 := h.2; have := abs_re_le_norm (Zc N A u); have := abs_im_le_norm (Zc N A u);
  have := le_abs_self (Zc N A u).re; linarith

/-- the petals are small for large `R` -/
lemma Par.W_small {ρ : ℝ} (hρ : 0 < ρ) : ∃ R₀ > 0, ∀ R ≥ R₀, ∀ u ∈ W N A R, ‖u‖ < ρ := by
  have hq := E.NA_pos
  refine ⟨2 * (N * ‖A‖ * ρ ^ N)⁻¹ + 1, by positivity, fun R hR u hu => ?_⟩
  by_contra! h
  have h1 := W_norm hu
  rw [Z_norm] at h1
  have h2 : (N * ‖A‖ * ‖u‖ ^ N)⁻¹ ≤ (N * ‖A‖ * ρ ^ N)⁻¹ := by gcongr
  linarith

/-- **The petals are mapped into themselves.** -/
theorem Par.W_step : ∃ R₀ > 0, ∀ R ≥ R₀, ∀ u ∈ W N A R, P u ∈ W N A (R + 1 / 2) :=
  by
  obtain ⟨ρ, hρ, h1⟩ := E.near_one (ε := 1 / 4) (by norm_num)
  obtain ⟨R₀, hR₀, h2⟩ := E.W_small hρ
  refine ⟨R₀, hR₀, fun R hR u hu => ?_⟩
  obtain ⟨h3, h4⟩ := h1 u hu.1 (h2 R hR u hu)
  refine ⟨h3, ?_⟩
  have h5 := abs_re_im (Zc N A u + 1) (Zc N A (P u))
  rw [show Zc N A (P u) - (Zc N A u + 1) = Zc N A (P u) - Zc N A u - 1 by ring, add_re,
    add_im, one_re, one_im, add_zero] at h5
  linarith [hu.2]

lemma Par.Z_cont {u : ℂ} (hu : u ≠ 0) : ContinuousAt (Zc N A) u :=
  by
  have h1 : (N : ℂ) * A * u ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast E.hN.ne') E.hA) (pow_ne_zero _ hu)
  have h2 : ContinuousAt (fun u : ℂ => (N : ℂ) * A * u ^ N) u := by fun_prop
  have h3 : ContinuousAt (fun u : ℂ => -((N : ℂ) * A * u ^ N)⁻¹) u := (h2.inv₀ h1).neg
  exact h3

lemma Par.W_open (R : ℝ) : IsOpen {u : ℂ | u ≠ 0 ∧ R < (Zc N A u).re + |(Zc N A u).im|} :=
  by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨h1, h2⟩
  have h3 := E.Z_cont h1
  have h4 : ContinuousAt (fun u => (Zc N A u).re + |(Zc N A u).im|) u :=
    (continuous_re.continuousAt.comp h3).add
      (continuous_abs.continuousAt.comp (continuous_im.continuousAt.comp h3))
  filter_upwards [isOpen_ne.mem_nhds h1, h4.tendsto.eventually (lt_mem_nhds h2)] with v e1
    e2 using ⟨e1, e2⟩

lemma Par.W_closed (R : ℝ) : IsClosed (insert 0 (W N A R)) :=
  by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro u hu
  rw [mem_compl_iff, mem_insert_iff, not_or] at hu
  have h2 : (Zc N A u).re + |(Zc N A u).im| < R := not_le.1 fun h => hu.2 ⟨hu.1, h⟩
  have h3 := E.Z_cont hu.1
  have h4 : ContinuousAt (fun u => (Zc N A u).re + |(Zc N A u).im|) u :=
    (continuous_re.continuousAt.comp h3).add
      (continuous_abs.continuousAt.comp (continuous_im.continuousAt.comp h3))
  filter_upwards [isOpen_ne.mem_nhds hu.1, h4.tendsto.eventually (gt_mem_nhds h2)] with v e1
    e2
  rintro (h | h)
  exacts [e1 h, absurd h.2 (not_le.2 e2)]

/-- **The gap.** A point with image outside the petals is not too near to them. -/
theorem Par.W_gap :
    ∃ R₀ > 0,
      ∀ R ≥ R₀,
        ∃ η > 0,
          ∀ v,
            ‖v‖ < 1 →
              P v ∉ insert 0 (W N A R) →
                ∀ l ∈ insert 0 (W N A R), η * ‖v‖ ^ (N + 1) ≤ ‖v - l‖ :=
  by
  have hq := E.NA_pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  obtain ⟨R₀, hR₀, h1⟩ := E.W_step
  obtain ⟨δ, hδ, h2⟩ := inv_pow_near N one_pos
  refine
    ⟨R₀ + 1, by linarith, fun R hR =>
      ⟨min (min (δ / 2) (1 / 2)) (N * ‖A‖ / (8 * (N + 1))), by positivity,
        fun v hv hPv l hl => ?_⟩⟩
  set η := min (min (δ / 2) (1 / 2)) (N * ‖A‖ / (8 * (N + 1))) with hη
  have η1 : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have η2 : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have η3 : η ≤ N * ‖A‖ / (8 * (N + 1)) := min_le_right _ _
  have η0 : 0 < η := by positivity
  by_contra! hcon
  have hv0 : v ≠ 0 := fun h => hPv (by rw [h, E.P0]; exact mem_insert _ _)
  have hvn := norm_pos_iff.2 hv0
  have hvN : ‖v‖ ^ N ≤ 1 := pow_le_one₀ hvn.le hv.le
  set h := (l - v) / v with hh
  have hl' : l = v * (1 + h) := by rw [hh]; field_simp; ring
  have hhn : ‖h‖ < η * ‖v‖ ^ N := by
    rw [hh, norm_div, div_lt_iff₀ hvn, ← norm_sub_rev]
    rw [pow_succ] at hcon; linarith
  have hhη : ‖h‖ < η := hhn.trans_le (mul_le_of_le_one_right η0.le hvN)
  rcases hl with hl | hl
  · have : h = -1 := by rw [hh, hl, zero_sub, neg_div, div_self hv0]
    rw [this, norm_neg, norm_one] at hhη; linarith
  have h3 := h2 h (by linarith)
  have h4 : ‖((1 + h) ^ N)⁻¹ - 1‖ ≤ (N + 1) * ‖h‖ :=
    by
    have h5 := norm_sub_le (((1 + h) ^ N)⁻¹ - 1 + N * h) (N * h)
    rw [add_sub_cancel_right, norm_mul, Complex.norm_natCast] at h5; linarith
  have h5 : ‖Zc N A v - Zc N A l‖ ≤ 1 / 8 :=
    by
    rw [hl', Zc_mul,
      show Zc N A v - Zc N A v * ((1 + h) ^ N)⁻¹ = -(Zc N A v * (((1 + h) ^ N)⁻¹ - 1)) by
        ring,
      norm_neg, norm_mul]
    have h6 : ‖Zc N A v‖ * ((N + 1) * ‖h‖) ≤ (N + 1) * η * (‖Zc N A v‖ * ‖v‖ ^ N) :=
      by
      have := norm_nonneg (Zc N A v)
      calc
        ‖Zc N A v‖ * ((N + 1) * ‖h‖) ≤ ‖Zc N A v‖ * ((N + 1) * (η * ‖v‖ ^ N)) := by gcongr
        _ = _ := by ring
    rw [E.Z_mul_pow hv0] at h6
    have h7 : (N + 1) * η * (N * ‖A‖)⁻¹ ≤ 1 / 8 :=
      by
      rw [← div_eq_mul_inv, div_le_iff₀ hq]
      rw [le_div_iff₀ (by positivity)] at η3; linarith
    exact (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans (h6.trans h7)
  have h6 := abs_re_im (Zc N A l) (Zc N A v)
  have h7 : v ∈ W N A (R - 1 / 4) := ⟨hv0, by linarith [hl.2]⟩
  have h8 := h1 (R - 1 / 4) (by linarith) v h7
  exact hPv (Or.inr ⟨h8.1, by linarith [h8.2]⟩)

/-- **An orbit that tends to `0` without meeting it enters the interior of the petals.** -/
theorem Par.absorb (R : ℝ) {u : ℕ → ℂ} (hu : ∀ k, u (k + 1) = P (u k)) (h0 : ∀ k, u k ≠ 0)
    (hl : Tendsto u atTop (𝓝 0)) :
    ∀ᶠ k in atTop, R < (Zc N A (u k)).re + |(Zc N A (u k)).im| :=
  by
  obtain ⟨ρ, hρ, h1⟩ := E.near_one (ε := 1 / 2) (by norm_num)
  have h2 : ∀ᶠ k in atTop, ‖u k‖ < ρ := by
    have := hl.norm; rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds hρ)
  obtain ⟨J, hJ⟩ := h2.exists_forall_of_atTop
  have h3 : ∀ m : ℕ, (Zc N A (u J)).re + m / 2 ≤ (Zc N A (u (J + m))).re := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have h4 := (h1 (u (J + m)) (h0 _) (hJ _ (by omega))).2
      rw [← hu] at h4
      have h5 := (abs_le.1 ((abs_re_le_norm _).trans h4)).1
      rw [sub_re, sub_re, one_re] at h5
      rw [← add_assoc]; push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (R - (Zc N A (u J)).re))
  filter_upwards [eventually_ge_atTop (J + m)] with k hk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h4 := h3 (m + i)
  push_cast at h4
  rw [← add_assoc] at h4
  have := abs_nonneg (Zc N A (u (J + m + i))).im
  have : (0 : ℝ) ≤ i := i.cast_nonneg
  linarith

/-- **Expansion outside the petals.** The exponent `N/(N+1)` is less than one. -/
theorem Par.expand (R : ℝ) : ∃ ρ > 0, ∃ κ > 0, ∀ u, ‖u‖ < ρ → u ∉ W N A R → 1 + κ * ‖P u - u‖ ^
    ((N : ℝ) / (N + 1)) ≤ ‖deriv P u‖ := by
  have hq := E.NA_pos
  have hA := norm_pos_iff.2 E.hA
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  obtain ⟨ρ₀, hρ₀, h1⟩ := E.bds
  -- the derivative
  have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), deriv P u = 1 + ((N + 1) * u ^ N * g u + u ^ (N + 1) * deriv g u)
      := by
    filter_upwards [E.eq.eventually_nhds, E.an.eventually_analyticAt] with u e1 e2
    have h3 : HasDerivAt (fun u => u + u ^ (N + 1) * g u) (1 + (((N + 1 : ℕ) : ℂ)
        * u ^ N * g u + u ^ (N + 1) * deriv g u)) u := by
      have := (hasDerivAt_pow (N + 1) u).mul e2.differentiableAt.hasDerivAt
      exact (hasDerivAt_id u).add this
    rw [(h3.congr_of_eventuallyEq e1).deriv]; push_cast; ring
  -- the error term
  have h3 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖(N + 1) * (g u - A) + u * deriv g u‖ < ‖A‖ / 8 := by
    have : ContinuousAt (fun u => ‖((N : ℂ) + 1) * (g u - A) + u * deriv g u‖) 0 :=
        ((continuousAt_const.mul (E.an.continuousAt.sub continuousAt_const)).add
        (continuousAt_id.mul E.an.deriv.continuousAt)).norm
    refine this.tendsto.eventually (gt_mem_nhds ?_)
    simp only [E.g0, sub_self, mul_zero, zero_mul, add_zero, norm_zero]; positivity
  have h4 : ∀ᶠ u in 𝓝 (0 : ℂ), 4 * |R| * (N * ‖A‖ * ‖u‖ ^ N) < 1 := by
    have : ContinuousAt (fun u : ℂ => 4 * |R| * (N * ‖A‖ * ‖u‖ ^ N)) 0 := by fun_prop
    refine this.tendsto.eventually (gt_mem_nhds ?_)
    simp [E.hN.ne']
  obtain ⟨ρ₁, hρ₁, h5⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (h3.and h4))
  set p := (N : ℝ) / (N + 1) with hp
  have hp0 : 0 < p := by positivity
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, ‖A‖ / 8 / (2 * ‖A‖) ^ p, by positivity, fun u hu huW => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h5 u (mem_ball_zero_iff.2 (hu.trans_le (min_le_right _ _)))
  obtain ⟨-, -, e4⟩ := h1 u (hu.trans_le (min_le_left _ _))
  -- the displacement
  have e5 : ‖A‖ / 8 / (2 * ‖A‖) ^ p * ‖P u - u‖ ^ p ≤ ‖A‖ / 8 * ‖u‖ ^ N := by
    have h6 : ‖P u - u‖ ^ p ≤ (2 * ‖A‖) ^ p * ‖u‖ ^ N := by
      refine (Real.rpow_le_rpow (norm_nonneg _) e4 hp0.le).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by positivity) (by positivity)]; congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast]; congr 1
      rw [hp]; push_cast; field_simp
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ ‖A‖ / 8 * ((2 * ‖A‖) ^ p * ‖u‖ ^ N) := by gcongr
      _ = _ := by ring
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [e1]; simp only [zero_pow E.hN.ne', zero_pow (Nat.succ_ne_zero N), mul_zero, zero_mul,
      add_zero, norm_one]
    simp only [norm_zero, zero_pow E.hN.ne', mul_zero] at e5; linarith
  -- the direction
  have hun := norm_pos_iff.2 hu0
  set z := Zc N A u with hz
  have hzn : 0 < ‖z‖ := by rw [hz, Z_norm]; positivity
  have h6 : z.re + |z.im| < R := not_le.1 fun h => huW ⟨hu0, h⟩
  have h7 : R < ‖z‖ / 4 := by
    rw [hz, Z_norm]
    have h8 : 0 < N * ‖A‖ * ‖u‖ ^ N := by positivity
    have := le_abs_self R
    rw [inv_eq_one_div, div_div, lt_div_iff₀ (by positivity)]; nlinarith
  have h8 : z.re ≤ -(‖z‖ / 4) := by
    have a1 := norm_le_abs_re_add_abs_im z
    rcases le_total 0 z.re with h | h
    · rw [abs_of_nonneg h] at a1; linarith
    · rw [abs_of_nonpos h] at a1; linarith [abs_nonneg z.im]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast E.hN.ne'
  have h9 : A * u ^ N = -(N * z)⁻¹ := by
    have := pow_ne_zero N hu0; have := E.hA
    rw [hz, Zc]; field_simp
  have h10 : ‖A‖ * ‖u‖ ^ N / 4 ≤ (A * u ^ N).re := by
    have e6 : ‖A‖ * ‖u‖ ^ N = (N * ‖z‖)⁻¹ := by rw [← norm_pow, ← norm_mul, h9, norm_neg,
        norm_inv, norm_mul, Complex.norm_natCast]
    have e7 : (A * u ^ N).re = -z.re / (N * ‖z‖ ^ 2) := by
      rw [h9, mul_inv, neg_re, ← ofReal_natCast, ← ofReal_inv, re_ofReal_mul, inv_re,
          normSq_eq_norm_sq]; field_simp
    rw [e6, e7, le_div_iff₀ (by positivity)]
    field_simp; linarith
  have h11 : (deriv P u).re = 1 + (N + 1) * (A * u ^ N).re + (u ^ N * ((N + 1) * (g u - A)
      + u * deriv g u)).re := by
    rw [e1, show (1 : ℂ) + ((N + 1) * u ^ N * g u + u ^ (N + 1) * deriv g u) = 1 + ((N + 1 : ℝ)
        : ℂ) * (A * u ^ N) + u ^ N * ((N + 1) * (g u - A) + u * deriv g u) by push_cast; ring,
      add_re, add_re, re_ofReal_mul, one_re]
  have h12 : -(‖u‖ ^ N * (‖A‖ / 8)) ≤ (u ^ N * ((N + 1) * (g u - A) + u * deriv g u)).re := by
    have a1 := (abs_le.1 (abs_re_le_norm (u ^ N * ((N + 1) * (g u - A) + u * deriv g u)))).1
    rw [norm_mul, norm_pow] at a1
    have : ‖u‖ ^ N * ‖(N + 1) * (g u - A) + u * deriv g u‖ ≤ ‖u‖ ^ N * (‖A‖ / 8) := by gcongr
    linarith
  have h13 := (le_abs_self _).trans (abs_re_le_norm (deriv P u))
  have h14 : 2 * (‖A‖ * ‖u‖ ^ N / 4) ≤ (N + 1) * (A * u ^ N).re := by
    have : 0 ≤ ‖A‖ * ‖u‖ ^ N / 4 := by positivity
    nlinarith
  rw [h11] at h13
  have : 0 ≤ ‖A‖ * ‖u‖ ^ N := by positivity
  linarith

end

end MLC.ParaJ
