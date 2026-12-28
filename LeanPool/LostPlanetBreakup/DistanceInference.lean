/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.Evolution
public import Mathlib.Basic.ExistsUnique
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance from joint flux and tide observations

The two solar readouts use different powers of distance. With calibrated source
inputs one pair gives distance directly and gives a rational feasibility test.
With unknown luminosity and solar mass, one pair is compatible with every
positive distance. Two pairs at a known additive distance separate the
distance dependence from the two unknown source inputs. The prescribed
multiplicative push-out preserves a joint scaling symmetry.
-/

namespace LeanPool.LostPlanetBreakup

public section

/-- The exact positive distance from a calibrated flux and tide pair. -/
theorem distance_from_flux_tide {G M R L a : Rat} (hG : 0 < G) (hM : 0 < M)
    (hR : 0 < R) (hL : 0 < L) (ha : 0 < a) :
    a = (2 * G * M * R) * solarFlux L a / (L * solarTide G M R a) := by
  unfold solarFlux solarTide
  field_simp [hG.ne', hM.ne', hR.ne', hL.ne', ha.ne']

/-- A positive flux and tide pair fits a unique positive rational distance at fixed source
inputs exactly when the two readings satisfy the polynomial relation. The joint test
constructs a rational distance directly from the two readings. -/
theorem calibrated_flux_tide_feasible_iff {G M R L f tide : Rat} (hG : 0 < G) (hM : 0 < M)
    (hR : 0 < R) (hL : 0 < L) (hf : 0 < f) (htide : 0 < tide) :
    (∃! a : Rat, 0 < a ∧ solarFlux L a = f ∧ solarTide G M R a = tide) ↔
      L ^ 3 * tide ^ 2 = (2 * G * M * R) ^ 2 * f ^ 3 := by
  constructor
  · rintro ⟨a, ⟨ha, hfa, hta⟩, _⟩
    rw [← hfa, ← hta, solarFlux, solarTide]
    field_simp [ha.ne']
  · intro h
    let coefficient : Rat := 2 * G * M * R
    let a := coefficient * f / (L * tide)
    have hc : 0 < coefficient := mul_pos (mul_pos (mul_pos (by norm_num) hG) hM) hR
    have ha : 0 < a := div_pos (mul_pos hc hf) (mul_pos hL htide)
    have hflux : f * (a * a) = L := by
      change L ^ 3 * tide ^ 2 = coefficient ^ 2 * f ^ 3 at h
      dsimp only [a]
      field_simp [hL.ne', htide.ne']
      nlinarith only [h]
    have haTide : a * tide = coefficient * f / L := by
      dsimp only [a]
      field_simp [hL.ne', htide.ne']
    have htidal : tide * (a * a * a) = coefficient := by
      calc
        _ = (a * tide) * (a * a) := by ring
        _ = coefficient * (f * (a * a)) / L := by rw [haTide]; ring
        _ = coefficient := by rw [hflux, mul_div_cancel_right₀ _ hL.ne']
    refine ⟨a, ⟨ha, ?_, ?_⟩, ?_⟩
    · exact (div_eq_iff (mul_pos ha ha).ne').2 hflux.symm
    · exact (div_eq_iff (mul_pos (mul_pos ha ha) ha).ne').2 htidal.symm
    · rintro other ⟨hother, hfo, hto⟩
      simpa only [hfo, hto] using distance_from_flux_tide hG hM hR hL hother

private theorem fit_single_flux_tide_pair {G R a f tide : Rat}
    (hG : 0 < G) (hR : 0 < R) (ha : 0 < a) :
    solarFlux (f * a ^ 2) a = f ∧
      solarTide G (tide * a ^ 3 / (2 * G * R)) R a = tide := by
  constructor
  · unfold solarFlux
    field_simp [ha.ne']
  · unfold solarTide
    field_simp [hG.ne', hR.ne', ha.ne']

/-- With unknown luminosity and solar mass, every positive rational distance can reproduce
a given positive flux and tide pair using positive source inputs. -/
theorem uncalibrated_flux_tide_at_distance {G R a f tide : Rat} (hG : 0 < G) (hR : 0 < R)
    (ha : 0 < a) (hf : 0 < f) (htide : 0 < tide) :
    ∃ L M : Rat, 0 < L ∧ 0 < M ∧ solarFlux L a = f ∧ solarTide G M R a = tide :=
  ⟨f * a ^ 2, tide * a ^ 3 / (2 * G * R), mul_pos hf (pow_pos ha _),
    div_pos (mul_pos htide (pow_pos ha _)) (mul_pos (mul_pos (by norm_num) hG) hR),
    fit_single_flux_tide_pair hG hR ha⟩

/-- The entire multiplicative push-out trajectory has the same joint flux and tide readings
when the initial distance, luminosity, and solar mass scale by the first, second, and
third powers of the same positive factor. -/
theorem push_flux_tide_scale_invariance {G M R L a p k : Rat}
    (ha : 0 < a) (hp : 0 < p) (hk : 0 < k) (t : Nat) :
    solarFlux (k ^ 2 * L) (pushA (k * a) p t) = solarFlux L (pushA a p t) ∧
    solarTide G (k ^ 3 * M) R (pushA (k * a) p t) = solarTide G M R (pushA a p t) := by
  have hd := pushA_pos ha hp t
  have scale : pushA (k * a) p t = k * pushA a p t := by
    unfold pushA
    ring
  rw [scale]
  constructor
  · unfold solarFlux
    field_simp [hk.ne', hd.ne']
  · unfold solarTide
    field_simp [hk.ne', hd.ne']

/-- Cross-ratio of the flux and tide measurements before and after a known outward shift. -/
@[expose] def fluxTideShiftRatio (nearFlux nearTide farFlux farTide : Rat) : Rat :=
  nearTide * farFlux / (nearFlux * farTide)

/-- Parameters inferred from flux and tide at two distances separated by a calibrated shift. -/
structure SolarObservationParameters where
  /-- Distance at the first observation. -/
  distance : Rat
  /-- Luminosity, constant across both observations. -/
  luminosity : Rat
  /-- Solar mass, constant across both observations. -/
  solarMass : Rat

private theorem flux_tide_shift_ratio_eq {G M R L a d : Rat} (hG : 0 < G) (hM : 0 < M)
    (hR : 0 < R) (hL : 0 < L) (ha : 0 < a) (hd : 0 < d) :
    fluxTideShiftRatio (solarFlux L a) (solarTide G M R a)
      (solarFlux L (a + d)) (solarTide G M R (a + d)) = (a + d) / a := by
  unfold fluxTideShiftRatio solarFlux solarTide
  field_simp [hG.ne', hM.ne', hR.ne', hL.ne', ha.ne', (add_pos ha hd).ne']

/-- Two joint observations separated by a known positive additive shift recover the positive
initial distance and both source inputs when the gravity constant and radius are fixed. -/
theorem shifted_flux_tide_parameters {G M R L a d : Rat} (hG : 0 < G) (hM : 0 < M)
    (hR : 0 < R) (hL : 0 < L) (ha : 0 < a) (hd : 0 < d) :
    let q := fluxTideShiftRatio (solarFlux L a) (solarTide G M R a)
      (solarFlux L (a + d)) (solarTide G M R (a + d))
    1 < q ∧ a = d / (q - 1) ∧ L = solarFlux L a * a ^ 2 ∧
      M = solarTide G M R a * a ^ 3 / (2 * G * R) := by
  dsimp only
  rw [flux_tide_shift_ratio_eq hG hM hR hL ha hd]
  have hratio : 1 < (a + d) / a := (lt_div_iff₀ ha).2 (by linarith only [hd])
  refine ⟨hratio, ?_, ?_, ?_⟩
  · apply (eq_div_iff (sub_pos.mpr hratio).ne').2
    field_simp [ha.ne']
    ring
  · unfold solarFlux
    field_simp [ha.ne']
  · unfold solarTide
    field_simp [hG.ne', hR.ne', ha.ne']

/-- The four readings fit unique positive parameters exactly when the cross-ratio
is greater than one and its square equals the near-to-far flux ratio. The same cross-ratio
then forces the tide ratio to equal its cube. -/
theorem shifted_flux_tide_feasible_iff {G R d f₀ t₀ f₁ t₁ : Rat}
    (hG : 0 < G) (hR : 0 < R) (hd : 0 < d)
    (hf₀ : 0 < f₀) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (∃! state : SolarObservationParameters,
      0 < state.distance ∧ 0 < state.luminosity ∧ 0 < state.solarMass ∧
      solarFlux state.luminosity state.distance = f₀ ∧
      solarTide G state.solarMass R state.distance = t₀ ∧
      solarFlux state.luminosity (state.distance + d) = f₁ ∧
      solarTide G state.solarMass R (state.distance + d) = t₁) ↔
    1 < fluxTideShiftRatio f₀ t₀ f₁ t₁ ∧ f₁ * fluxTideShiftRatio f₀ t₀ f₁ t₁ ^ 2 = f₀ := by
  constructor
  · rintro ⟨⟨a, L, M⟩, ⟨ha, hL, hM, hnf, hnt, hff, hft⟩, _⟩
    rw [← hnf, ← hnt, ← hff, ← hft, flux_tide_shift_ratio_eq hG hM hR hL ha hd]
    refine ⟨(lt_div_iff₀ ha).2 (by linarith only [hd]), ?_⟩
    unfold solarFlux
    field_simp [ha.ne', (add_pos ha hd).ne']
  · rintro ⟨hq, hflux⟩
    let q := fluxTideShiftRatio f₀ t₀ f₁ t₁
    let a := d / (q - 1)
    let L := f₀ * a ^ 2
    let M := t₀ * a ^ 3 / (2 * G * R)
    have hqpos : 0 < q := zero_lt_one.trans hq
    have ha : 0 < a := div_pos hd (sub_pos.mpr hq)
    have hfar := mul_pos ha hqpos
    have hproduct : a * (q - 1) = d := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
    have hshift : a + d = a * q := by
      calc
        a + d = a + a * (q - 1) := by rw [hproduct]
        _ = a * q := by ring
    have hL : 0 < L := mul_pos hf₀ (pow_pos ha _)
    have hM : 0 < M :=
      div_pos (mul_pos ht₀ (pow_pos ha _)) (mul_pos (mul_pos (by norm_num) hG) hR)
    have hcross : q * (f₀ * t₁) = t₀ * f₁ := div_mul_cancel₀ _ (mul_pos hf₀ ht₁).ne'
    have htide : t₁ * q ^ 3 = t₀ := by
      apply mul_left_cancel₀ hf₀.ne'
      calc
        _ = (q * (f₀ * t₁)) * q ^ 2 := by ring
        _ = t₀ * (f₁ * q ^ 2) := by rw [hcross]; ring
        _ = f₀ * t₀ := by rw [hflux]; ring
    have ⟨hnf, hnt⟩ := fit_single_flux_tide_pair (f := f₀) (tide := t₀) hG hR ha
    refine ⟨⟨a, L, M⟩, ⟨ha, hL, hM, hnf, hnt, ?_, ?_⟩, ?_⟩
    · change solarFlux L (a + d) = f₁
      rw [hshift, solarFlux, div_eq_iff (mul_pos hfar hfar).ne']
      change f₀ * a ^ 2 = _
      rw [← hflux]
      ring
    · change solarTide G M R (a + d) = t₁
      rw [hshift, solarTide, div_eq_iff (mul_pos (mul_pos hfar hfar) hfar).ne']
      have hcoefficient : 2 * G * M * R = t₀ * a ^ 3 := by
        dsimp only [M]
        field_simp [hG.ne', hR.ne']
      rw [hcoefficient, ← htide]
      ring
    · rintro ⟨a', L', M'⟩ ⟨ha', hL', hM', hnf', hnt', hff', hft'⟩
      have hparameters := shifted_flux_tide_parameters hG hM' hR hL' ha' hd
      change solarFlux L' a' = f₀ at hnf'
      change solarTide G M' R a' = t₀ at hnt'
      change solarFlux L' (a' + d) = f₁ at hff'
      change solarTide G M' R (a' + d) = t₁ at hft'
      rw [hnf', hnt', hff', hft'] at hparameters
      have haEq : a' = a := hparameters.2.1
      have hLEq : L' = f₀ * a' ^ 2 := hparameters.2.2.1
      have hMEq : M' = t₀ * a' ^ 3 / (2 * G * R) := hparameters.2.2.2
      change SolarObservationParameters.mk a' L' M' = SolarObservationParameters.mk a L M
      rw [hLEq, hMEq, haEq]

end

end LeanPool.LostPlanetBreakup
