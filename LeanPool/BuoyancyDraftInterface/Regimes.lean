/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.BuoyancyDraftInterface.Basic

/-! # Buoyancy draft: admissible regimes and scaling

Physically admissible regimes are proved, not assumed: composed mass
between layer extremes, light-enough layers always float, dense layers
never float, light interface flips the verdict the other way at the same
critical width, sharp and full widths exact, zero fluid density
degenerate. Scaling laws are exact. Candidate only, declared inputs
only, no added numbers.
-/

namespace LeanPool.BuoyancyDraftInterface

public section
theorem mass_between_heavy {a c H sigma : Rat}
    (_h : a ≤ c) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) :
    a * H ≤ massPerArea a c H sigma ∧
      massPerArea a c H sigma ≤ c * H := by
  unfold massPerArea
  have h1 : 0 ≤ (c - a) * sigma :=
    mul_nonneg_rat (by grind) _hs0
  have h2 : 0 ≤ (c - a) * (H - sigma) :=
    mul_nonneg_rat (by grind) (by grind)
  constructor <;> grind

theorem mass_between_light {a c H sigma : Rat}
    (_h : c ≤ a) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) :
    c * H ≤ massPerArea a c H sigma ∧
      massPerArea a c H sigma ≤ a * H := by
  unfold massPerArea
  have h1 : 0 ≤ (a - c) * sigma :=
    mul_nonneg_rat (by grind) _hs0
  have h2 : 0 ≤ (a - c) * (H - sigma) :=
    mul_nonneg_rat (by grind) (by grind)
  constructor <;> grind

theorem floats_light_enough {a c f H sigma : Rat}
    (_hf : 0 < f) (_hH : 0 < H) (_hs0 : 0 ≤ sigma)
    (_h1 : a < f) (_h2 : c ≤ f) (_hsH : sigma < H) :
    draft a c f H sigma < H := by
  unfold draft massPerArea
  rw [Rat.div_lt_iff _hf]
  have hprod : (H - sigma) * a < (H - sigma) * f :=
    Rat.mul_lt_mul_of_pos_left (c := H - sigma) _h1 (by grind)
  have hprod2 : c * sigma ≤ f * sigma := by
    have := mul_nonneg_rat (show (0:Rat) ≤ f - c by grind)
      _hs0
    grind
  grind

theorem never_floats_dense {a c f H sigma : Rat}
    (_hf : 0 < f) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H)
    (_h1 : f ≤ a) (_h2 : f ≤ c) :
    H ≤ draft a c f H sigma := by
  unfold draft massPerArea
  rw [le_div_iff_pos _hf]
  have hprod : f * (H - sigma) ≤ a * (H - sigma) := by
    have := mul_nonneg_rat (show (0:Rat) ≤ a - f by grind)
      (show (0:Rat) ≤ H - sigma by grind)
    grind
  have hprod2 : f * sigma ≤ c * sigma := by
    have := mul_nonneg_rat (show (0:Rat) ≤ c - f by grind)
      _hs0
    grind
  grind

theorem light_interface_floats {a c f H sigma : Rat}
    (_hf : 0 < f) (_h1 : c < f) (_h2 : f < a)
    (_h : critWidth a c f H < sigma) :
    draft a c f H sigma < H := by
  unfold draft massPerArea critWidth at *
  rw [Rat.div_lt_iff _hf] 
  have hc : c - a < 0 := by grind
  have hdiv := (div_lt_iff_neg hc).mp _h
  grind

theorem light_interface_sinks {a c f H sigma : Rat}
    (_hf : 0 < f) (_h1 : c < f) (_h2 : f < a)
    (_h : sigma < critWidth a c f H) :
    H < draft a c f H sigma := by
  unfold draft massPerArea critWidth at *
  rw [Rat.lt_div_iff _hf]
  have hc : c - a < 0 := by grind
  have hdiv := (lt_div_iff_neg hc).mp _h
  grind

theorem zero_fluid_no_balance {a c H sigma : Rat}
    (_ha : 0 < a) (_hc : 0 < c) (_hH : 0 < H)
    (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) (d : Rat) :
    (0 : Rat) * d ≠ massPerArea a c H sigma := by
  have hm := mass_pos _ha _hc _hH _hs0 _hsH
  grind

theorem mean_between_heavy {a c H sigma : Rat}
    (_h : a ≤ c) (_hH : 0 < H) (_hs0 : 0 ≤ sigma)
    (_hsH : sigma ≤ H) :
    a ≤ meanDensity a c H sigma ∧
      meanDensity a c H sigma ≤ c := by
  unfold meanDensity
  have hm := mass_between_heavy _h _hs0 _hsH
  constructor
  · rw [le_div_iff_pos _hH]; grind
  · rw [div_le_iff_pos _hH]; grind

theorem crit_pos_light {a c f H : Rat} (_hH : 0 < H)
    (_h1 : c < f) (_h2 : f < a) :
    0 < critWidth a c f H := by
  unfold critWidth
  have hnum : H * (f - a) < 0 := by
    have := mul_pos_rat _hH (show (0:Rat) < a - f by grind)
    grind
  have hden : c - a < 0 := by grind
  rw [lt_div_iff_neg hden]
  grind

theorem crit_lt_height_light {a c f H : Rat}
    (_hH : 0 < H) (_h1 : c < f) (_h2 : f < a) :
    critWidth a c f H < H := by
  unfold critWidth
  have hden : c - a < 0 := by grind
  rw [div_lt_iff_neg hden]
  have hprod : H * (a - f) < H * (a - c) := by
    have := Rat.mul_lt_mul_of_pos_left
      (show a - c > a - f by grind) _hH
    grind
  grind

theorem mass_density_scale {a c H sigma k : Rat} :
    massPerArea (k * a) (k * c) H sigma
      = k * massPerArea a c H sigma := by
  unfold massPerArea; grind

theorem draft_density_scale {a c f H sigma k : Rat}
    (_hk : k ≠ 0) (_hf : f ≠ 0) :
    draft (k * a) (k * c) (k * f) H sigma
      = draft a c f H sigma := by
  unfold draft
  rw [mass_density_scale]; grind

theorem crit_density_scale {a c f H k : Rat}
    (_hk : k ≠ 0) :
    critWidth (k * a) (k * c) (k * f) H
      = critWidth a c f H := by
  unfold critWidth; grind

theorem mass_size_scale {a c H sigma k : Rat} :
    massPerArea a c (k * H) (k * sigma)
      = k * massPerArea a c H sigma := by
  unfold massPerArea; grind

theorem draft_size_scale {a c f H sigma k : Rat} :
    draft a c f (k * H) (k * sigma)
      = k * draft a c f H sigma := by
  unfold draft
  rw [mass_size_scale]; grind

theorem crit_size_scale {a c f H k : Rat} :
    critWidth a c f (k * H) = k * critWidth a c f H := by
  unfold critWidth; grind

theorem mean_density_scale {a c H sigma k : Rat}
    (_hH : H ≠ 0) :
    meanDensity (k * a) (k * c) H sigma
      = k * meanDensity a c H sigma := by
  unfold meanDensity
  rw [mass_density_scale]; grind

theorem draft_fluid_scale {a c f H sigma k : Rat}
    (_hk : k ≠ 0) (_hf : f ≠ 0) :
    draft a c (k * f) H sigma = draft a c f H sigma / k := by
  unfold draft; grind

theorem mean_size_scale {a c H sigma k : Rat}
    (_hk : k ≠ 0) (_hH : H ≠ 0) :
    meanDensity a c (k * H) (k * sigma)
      = meanDensity a c H sigma := by
  unfold meanDensity
  rw [mass_size_scale]; grind

theorem reserve_density_scale {a c f H sigma k : Rat} :
    reserve (k * a) (k * c) (k * f) H sigma
      = k * reserve a c f H sigma := by
  unfold reserve
  rw [mass_density_scale]; grind

/-! ## Main declarations -/

theorem admissible_regimes {a c f H sigma : Rat} (_ha : 0 < a) (_hc : 0 < c) (_hf : 0 < f) (_hH :
    0 < H) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) :
    (a ≤ c → a * H ≤ massPerArea a c H sigma ∧ massPerArea a c H sigma ≤ c * H) ∧ (c ≤ a → c * H ≤
      massPerArea a c H sigma ∧ massPerArea a c H sigma ≤ a * H) ∧ (a < f → c ≤ f → sigma < H →
      draft a c f H sigma < H) ∧ (f ≤ a → f ≤ c → H ≤ draft a c f H sigma) ∧ (c < f → f < a →
      critWidth a c f H < sigma → draft a c f H sigma < H) ∧ (c < f → f < a → sigma < critWidth a
      c f H → H < draft a c f H sigma) ∧ (sigma = 0 → draft a c f H sigma = a * H / f) ∧ (sigma =
      H → draft a c f H sigma = c * H / f) ∧ (∀ d : Rat, (0 : Rat) * d ≠ massPerArea a c H sigma)
      := by
  exact ⟨fun h => mass_between_heavy h _hs0 _hsH, fun h => mass_between_light h _hs0 _hsH, fun h1
    h2 h3 => floats_light_enough _hf _hH _hs0 h1 h2 h3, fun h1 h2 => never_floats_dense _hf _hs0
    _hsH h1 h2, fun h1 h2 h3 => light_interface_floats _hf h1 h2 h3, fun h1 h2 h3 =>
    light_interface_sinks _hf h1 h2 h3, fun h => draft_zero_width h, fun h => draft_full_width h,
    fun d => zero_fluid_no_balance _ha _hc _hH _hs0 _hsH d⟩

theorem scaling_regimes {a c f H sigma k : Rat} (_hk : k ≠ 0) (_hf : f ≠ 0) (_hH : H ≠ 0) :
    massPerArea (k * a) (k * c) H sigma = k * massPerArea a c H sigma ∧ draft (k * a) (k * c) (k *
      f) H sigma = draft a c f H sigma ∧ critWidth (k * a) (k * c) (k * f) H = critWidth a c f H ∧
      massPerArea a c (k * H) (k * sigma) = k * massPerArea a c H sigma ∧ draft a c f (k * H) (k *
      sigma) = k * draft a c f H sigma ∧ critWidth a c f (k * H) = k * critWidth a c f H ∧
      meanDensity (k * a) (k * c) H sigma = k * meanDensity a c H sigma ∧ draft a c (k * f) H
      sigma = draft a c f H sigma / k := by
  exact ⟨mass_density_scale, draft_density_scale _hk _hf, crit_density_scale _hk, mass_size_scale,
    draft_size_scale, crit_size_scale, mean_density_scale _hH, draft_fluid_scale _hk _hf⟩
