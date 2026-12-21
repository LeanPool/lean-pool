/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Melon jump inverse asymptotic -/

@[expose] public section

/-! Deterministic inversion of jump-time asymptotics, DOV E:asym-Z and E:asym-pi. -/

open Filter
open scoped Topology

namespace PathLaws.DL

/-- DOV E:asym-Z: the negative square-root slope forces jump times to tend to
negative infinity. -/
theorem jump_times_tendsto_atBot {Z : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hZ : Tendsto (fun k => Z k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x)))) : Tendsto Z atTop atBot := by
  -- Multiply the negative limiting slope by the diverging square root.
  have hs : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.2 (by positivity)
  have h := hZ.neg_mul_atTop (div_neg_of_neg_of_pos (by norm_num) hs)
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hk))
  exact div_mul_cancel₀ _ hk'

/-- The first jump index at or below the threshold, as in DOV E:asym-pi. -/
noncomputable def weakJumpInverse (Z : ℕ → ℝ) (hZ : Tendsto Z atTop atBot) (t : ℝ) : ℕ :=
  Nat.find (show ∃ k, Z k ≤ t from by
    obtain ⟨k, hk⟩ := (eventually_atTop.1 (hZ.eventually_le_atBot t))
    exact ⟨k, hk k le_rfl⟩)

/-- The first jump index strictly below the threshold, as in DOV E:asym-pi. -/
noncomputable def strictJumpInverse (Z : ℕ → ℝ) (hZ : Tendsto Z atTop atBot) (t : ℝ) : ℕ :=
  Nat.find (show ∃ k, Z k < t from by
    obtain ⟨k, hk⟩ := (eventually_atTop.1 (hZ.eventually_lt_atBot t))
    exact ⟨k, hk k le_rfl⟩)


/-- DOV E:asym-pi: the weak inverse crosses its threshold and its predecessor
lies above it. -/
theorem weakJumpInverse_bounds (Z : ℕ → ℝ) (hZ : Tendsto Z atTop atBot) (t : ℝ)
    (hp : 0 < weakJumpInverse Z hZ t) :
    Z (weakJumpInverse Z hZ t) ≤ t ∧ t ≤ Z (weakJumpInverse Z hZ t - 1) := by
  -- Leastness gives the threshold and excludes the predecessor.
  constructor
  · unfold weakJumpInverse; exact Nat.find_spec (p := fun k : ℕ => Z k ≤ t) _
  · have h := Nat.find_min (show ∃ k, Z k ≤ t from by
        obtain ⟨k, hk⟩ := eventually_atTop.1 (hZ.eventually_le_atBot t)
        exact ⟨k, hk k le_rfl⟩) (show weakJumpInverse Z hZ t - 1 < weakJumpInverse Z hZ t by omega)
    exact le_of_lt (lt_of_not_ge h)

/-- DOV E:asym-pi: the strict inverse crosses its threshold and its predecessor
lies at or above it. -/
theorem strictJumpInverse_bounds (Z : ℕ → ℝ) (hZ : Tendsto Z atTop atBot) (t : ℝ)
    (hp : 0 < strictJumpInverse Z hZ t) :
    Z (strictJumpInverse Z hZ t) ≤ t ∧ t ≤ Z (strictJumpInverse Z hZ t - 1) := by
  -- Leastness gives the threshold and excludes the predecessor.
  constructor
  · unfold strictJumpInverse; exact le_of_lt (Nat.find_spec (p := fun k : ℕ => Z k < t) _)
  · have h := Nat.find_min (show ∃ k, Z k < t from by
        obtain ⟨k, hk⟩ := eventually_atTop.1 (hZ.eventually_lt_atBot t)
        exact ⟨k, hk k le_rfl⟩) (show strictJumpInverse Z hZ t - 1 < strictJumpInverse Z hZ t by
          omega)
    exact le_of_not_gt h

/-- DOV E:asym-pi: the weak inverse tends to infinity towards the remote past. -/
theorem weakJumpInverse_tendsto_atTop (Z : ℕ → ℝ) (hZ : Tendsto Z atTop atBot)
    (hmono : Antitone Z) : Tendsto (weakJumpInverse Z hZ) atBot atTop := by
  -- Below Z N, no index up to N can meet the threshold.
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_lt_atBot (Z N)] with t ht
  by_contra hn
  have hle : weakJumpInverse Z hZ t ≤ N := by omega
  have hz : Z (weakJumpInverse Z hZ t) ≤ t := by
    unfold weakJumpInverse
    exact Nat.find_spec (p := fun k : ℕ => Z k ≤ t) _
  exact (not_le_of_gt ht) ((hmono hle).trans hz)

/-- DOV E:asym-pi: the strict inverse tends to infinity towards the remote past. -/
theorem strictJumpInverse_tendsto_atTop (Z : ℕ → ℝ) (hZ : Tendsto Z atTop atBot)
    (hmono : Antitone Z) : Tendsto (strictJumpInverse Z hZ) atBot atTop := by
  -- Below Z N, no index up to N can meet the threshold.
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_lt_atBot (Z N)] with t ht
  by_contra hn
  have hle : strictJumpInverse Z hZ t ≤ N := by omega
  have hz : Z (strictJumpInverse Z hZ t) < t := by
    unfold strictJumpInverse
    exact Nat.find_spec (p := fun k : ℕ => Z k < t) _
  exact (not_le_of_gt ht) ((hmono hle).trans hz.le)

private theorem inverse_asymptotic {Z : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hZ : Tendsto (fun k => Z k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x))))
    (p : ℝ → ℕ) (hp : Tendsto p atBot atTop)
    (hb : ∀ᶠ t in atBot, Z (p t) ≤ t ∧ t ≤ Z (p t - 1)) :
    Tendsto (fun t => (p t : ℝ) / t ^ 2) atBot (𝓝 (2 * x)) := by
  -- The predecessor and the rank both diverge.
  have hpred : Tendsto (fun t => p t - 1) atBot atTop :=
    (tendsto_sub_atTop_nat 1).comp hp
  have hcast : Tendsto (fun t => (p t : ℝ)) atBot atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hpos : ∀ᶠ t in atBot, 0 < p t := hp.eventually_gt_atTop 0
  -- The square root of the predecessor-to-rank ratio tends to one.
  have hratio : Tendsto (fun t => ((p t - 1 : ℕ) : ℝ) / (p t : ℝ)) atBot (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (𝓝 1)).sub
      (tendsto_inv_atTop_zero.comp hcast)
    have h' : Tendsto (fun t => 1 - 1 / (p t : ℝ)) atBot (𝓝 1) := by
      simpa only [Function.comp_def, one_div, sub_zero] using h
    apply h'.congr'
    filter_upwards [hpos] with t ht
    rw [Nat.cast_sub (by omega : 1 ≤ p t)]
    push_cast
    have hn : (p t : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    field_simp
  have hroot : Tendsto (fun t => Real.sqrt (((p t - 1 : ℕ) : ℝ) / (p t : ℝ)))
      atBot (𝓝 1) := by
    simpa only [Real.sqrt_one] using hratio.sqrt
  -- The two normalized jump times have the same positive limit.
  have hupper : Tendsto (fun t => -Z (p t) / Real.sqrt (p t)) atBot
      (𝓝 (1 / Real.sqrt (2 * x))) := by
    simpa only [Function.comp_def, neg_div, neg_neg] using (hZ.comp hp).neg
  have hlower : Tendsto (fun t => -Z (p t - 1) / Real.sqrt (p t)) atBot
      (𝓝 (1 / Real.sqrt (2 * x))) := by
    have h := ((hZ.comp hpred).neg).mul hroot
    have h' : Tendsto (fun t => (-Z (p t - 1) / Real.sqrt ((p t - 1 : ℕ) : ℝ)) *
        Real.sqrt (((p t - 1 : ℕ) : ℝ) / (p t : ℝ))) atBot
        (𝓝 (1 / Real.sqrt (2 * x))) := by
      simpa only [Function.comp_def, neg_div, neg_neg, mul_one] using h
    apply h'.congr'
    filter_upwards [hp.eventually_ge_atTop 2] with t ht
    have ha : Real.sqrt ((p t - 1 : ℕ) : ℝ) ≠ 0 := by
      apply ne_of_gt
      apply Real.sqrt_pos.2
      exact_mod_cast (show 0 < p t - 1 by omega)
    rw [Real.sqrt_div (by positivity)]
    field_simp
  have hmid : Tendsto (fun t => -t / Real.sqrt (p t)) atBot
      (𝓝 (1 / Real.sqrt (2 * x))) := by
    -- Squeeze the threshold between the two jump times.
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [hb] with t ht
      exact div_le_div_of_nonneg_right (neg_le_neg ht.2) (Real.sqrt_nonneg _)
    · filter_upwards [hb] with t ht
      exact div_le_div_of_nonneg_right (neg_le_neg ht.1) (Real.sqrt_nonneg _)
  -- Square and invert the positive limiting ratio.
  have hs : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.2 (by positivity)
  have hsq := (hmid.pow 2).inv₀ (by positivity : (1 / Real.sqrt (2 * x)) ^ 2 ≠ 0)
  have hlimit : ((1 / Real.sqrt (2 * x)) ^ 2)⁻¹ = 2 * x := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * x)]
    simp
  rw [hlimit] at hsq
  apply hsq.congr'
  filter_upwards [hpos, eventually_lt_atBot (0 : ℝ)] with t ht htneg
  have hp0 : (p t : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  have ht0 : t ≠ 0 := ne_of_lt htneg
  have hs0 : Real.sqrt (p t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast ht))
  rw [div_pow, neg_sq, Real.sq_sqrt (by positivity : 0 ≤ (p t : ℝ))]
  field_simp

/-- DOV E:asym-Z and E:asym-pi: the weak jump inverse has quadratic growth
with coefficient `2 * x`. -/
theorem weakJumpInverse_asymptotic {Z : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hmono : Antitone Z)
    (hZ : Tendsto (fun k => Z k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x)))) :
    Tendsto (fun t => (weakJumpInverse Z (jump_times_tendsto_atBot hx hZ) t : ℝ) / t ^ 2)
      atBot (𝓝 (2 * x)) := by
  -- Apply the shared sandwich to the weak threshold and its predecessor.
  let hz := jump_times_tendsto_atBot hx hZ
  have hp := weakJumpInverse_tendsto_atTop Z hz hmono
  apply inverse_asymptotic hx hZ (weakJumpInverse Z hz) hp
  filter_upwards [hp.eventually_gt_atTop 0] with t ht
  exact weakJumpInverse_bounds Z hz t ht

/-- DOV E:asym-Z and E:asym-pi: the strict jump inverse has quadratic growth
with coefficient `2 * x`. -/
theorem strictJumpInverse_asymptotic {Z : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hmono : Antitone Z)
    (hZ : Tendsto (fun k => Z k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x)))) :
    Tendsto (fun t => (strictJumpInverse Z (jump_times_tendsto_atBot hx hZ) t : ℝ) / t ^ 2)
      atBot (𝓝 (2 * x)) := by
  -- Apply the shared sandwich to the strict threshold and its predecessor.
  let hz := jump_times_tendsto_atBot hx hZ
  have hp := strictJumpInverse_tendsto_atTop Z hz hmono
  apply inverse_asymptotic hx hZ (strictJumpInverse Z hz) hp
  filter_upwards [hp.eventually_gt_atTop 0] with t ht
  exact strictJumpInverse_bounds Z hz t ht
end PathLaws.DL
