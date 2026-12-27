/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StringModes.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Effective tension scaling and density bands

Declared model only. The paper identifies effective string
tension with superfluid stiffness, `T_eff = rho_s * c_s^2`, and
flags that identification itself as a dimensional model argument,
not a derivation. This module formalizes exactly that declared
identification and its consequences: tension is proportional to
density at fixed speed, quadratic in speed at fixed density, its
relative change equals the relative density change, and a density
band transfers to a tension band with the same endpoints. The
paper's 2--5% density-oscillation band and its 1% constancy
falsification threshold are stated as exact rational bands.

Nothing here derives `T_eff = rho * c^2` from an action, and no
measured density or tension value is used.
-/

namespace LeanPool.StringModes

public section

/-- Declared effective tension `rho * c^2`: density times
wave-speed squared. Declared identification, not derived. -/
@[expose] def tension (rho c : Rat) : Rat := rho * (c * c)

theorem tension_pos {rho c : Rat} (hr : 0 < rho) (hc : 0 < c) :
    0 < tension rho c := by
  unfold tension; positivity

theorem tension_density_mul (rho c t : Rat) :
    tension (t * rho) c = t * tension rho c := by
  unfold tension; ring

theorem tension_speed_mul (rho c t : Rat) :
    tension rho (t * c) = (t * t) * tension rho c := by
  unfold tension; ring

theorem tension_double_density (rho c : Rat) :
    tension (2 * rho) c = 2 * tension rho c :=
  tension_density_mul rho c 2

theorem tension_double_speed (rho c : Rat) :
    tension rho (2 * c) = 4 * tension rho c := by
  rw [tension_speed_mul]; ring

theorem tension_mono_density {rho₁ rho₂ c : Rat} (hc : 0 < c)
    (h : rho₁ < rho₂) : tension rho₁ c < tension rho₂ c := by
  unfold tension
  exact mul_lt_mul_of_pos_right h (by positivity)

theorem tension_mono_speed {rho c₁ c₂ : Rat} (hr : 0 < rho)
    (h₁ : 0 ≤ c₁) (h : c₁ < c₂) :
    tension rho c₁ < tension rho c₂ := by
  unfold tension
  apply mul_lt_mul_of_pos_left _ hr
  nlinarith [h, h₁, sq_nonneg (c₂ - c₁)]

/-- Relative-change transfer: at fixed speed, the tension ratio
between two densities is exactly the density ratio. This is the
paper's `delta T / T = delta rho / rho`, in ratio form. -/
theorem tension_ratio_eq_density_ratio {rho₁ rho₂ c : Rat}
    (hr : 0 < rho₁) (hc : 0 < c) :
    tension rho₂ c / tension rho₁ c = rho₂ / rho₁ := by
  unfold tension; field_simp

theorem tension_rel_change {rho₁ rho₂ c : Rat} (hr : 0 < rho₁)
    (hc : 0 < c) :
    (tension rho₂ c - tension rho₁ c) / tension rho₁ c
      = (rho₂ - rho₁) / rho₁ := by
  unfold tension; field_simp

/-- Density band transfers to tension band with identical
endpoints: if the density ratio lies in `[a, b]`, so does the
tension ratio, and conversely. -/
theorem tension_band_iff {rho₁ rho₂ c a b : Rat} (hr : 0 < rho₁)
    (hc : 0 < c) :
    (a ≤ tension rho₂ c / tension rho₁ c
      ∧ tension rho₂ c / tension rho₁ c ≤ b)
    ↔ (a ≤ rho₂ / rho₁ ∧ rho₂ / rho₁ ≤ b) := by
  rw [tension_ratio_eq_density_ratio hr hc]

/-- The paper's band: a density ratio within 5% of unity puts
the tension ratio within 5% of unity, exactly. -/
theorem tension_five_percent_band {rho₁ rho₂ c : Rat}
    (hr : 0 < rho₁) (hc : 0 < c)
    (hlo : 95 / 100 ≤ rho₂ / rho₁)
    (hhi : rho₂ / rho₁ ≤ 105 / 100) :
    95 / 100 ≤ tension rho₂ c / tension rho₁ c
      ∧ tension rho₂ c / tension rho₁ c ≤ 105 / 100 :=
  (tension_band_iff hr hc).mpr ⟨hlo, hhi⟩

/-- Falsification direction: tension constant to better than 1%
across two regions forces the density ratio into the same 1%
band. So a measured density contrast above 1% together with
tension constancy below 1% would falsify the declared
identification; that conditional is the exact content here. -/
theorem density_band_of_tension_constancy {rho₁ rho₂ c : Rat}
    (hr : 0 < rho₁) (hc : 0 < c)
    (hlo : 99 / 100 < tension rho₂ c / tension rho₁ c)
    (hhi : tension rho₂ c / tension rho₁ c < 101 / 100) :
    99 / 100 < rho₂ / rho₁ ∧ rho₂ / rho₁ < 101 / 100 := by
  rw [tension_ratio_eq_density_ratio hr hc] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem tension_constancy_obstruction {rho₁ rho₂ c : Rat}
    (hr : 0 < rho₁) (hc : 0 < c)
    (hcontrast : 101 / 100 ≤ rho₂ / rho₁) :
    ¬ (tension rho₂ c / tension rho₁ c < 101 / 100) := by
  rw [tension_ratio_eq_density_ratio hr hc]
  linarith

/-- Inversion: density is recovered uniquely from tension and
speed, `rho = T / c^2`. -/
theorem density_of_tension {rho c : Rat} (hc : 0 < c) :
    tension rho c / (c * c) = rho := by
  unfold tension; field_simp

theorem tension_injective_density {rho₁ rho₂ c : Rat}
    (hc : 0 < c) (h : tension rho₁ c = tension rho₂ c) :
    rho₁ = rho₂ := by
  have e₁ := density_of_tension (rho := rho₁) hc
  have e₂ := density_of_tension (rho := rho₂) hc
  rw [h] at e₁; rw [← e₁, e₂]

theorem tension_eq_iff_density_eq {rho₁ rho₂ c : Rat}
    (hc : 0 < c) :
    tension rho₁ c = tension rho₂ c ↔ rho₁ = rho₂ :=
  ⟨tension_injective_density hc, fun h => by rw [h]⟩

/-- Speed recovery up to sign is not claimed; instead the exact
statement: equal tensions at equal positive density force equal
speed-squared, hence equal speed for nonnegative speeds. -/
theorem speed_eq_of_tension_eq {rho c₁ c₂ : Rat} (hr : 0 < rho)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h : tension rho c₁ = tension rho c₂) : c₁ = c₂ := by
  unfold tension at h
  have hsq : c₁ * c₁ = c₂ * c₂ :=
    mul_left_cancel₀ (ne_of_gt hr) h
  nlinarith [hsq, h₁, h₂, sq_nonneg (c₁ - c₂),
    mul_nonneg (add_nonneg h₁ h₂) (sq_nonneg (c₁ - c₂))]

/-- Tension and gap together: the declared gap scales as `c / L`
while tension scales as `rho * c^2`, so the combination
`tension / gap^2` is proportional to `rho * L^2` with the
declared angular factor only. Length and density enter
separately; neither is universal. -/
theorem tension_over_gap_sq {rho w c L : Rat} (hw : 0 < w)
    (hc : 0 < c) (hL : 0 < L) :
    tension rho c / (gap w c L * gap w c L)
      = rho * (L * L) / (w * w) := by
  unfold tension gap; field_simp

theorem gap_sq_over_tension {rho w c L : Rat} (hr : 0 < rho)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) :
    (gap w c L * gap w c L) / tension rho c
      = (w * w) / (rho * (L * L)) := by
  unfold tension gap; field_simp

/-- Two loops at the same density and speed but different
lengths have equal tension and different gaps: tension alone
does not determine the spectrum. -/
theorem tension_length_blind {w c L₁ L₂ : Rat}
    (hw : 0 < w) (hc : 0 < c) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (h : L₁ ≠ L₂) :
    gap w c L₁ ≠ gap w c L₂ :=
  gap_ne_of_length_ne hw hc h₁ h₂ h

/-- Oscillation amplitude transfer: if density oscillates as
`rho * (1 + a)` with declared amplitude `a`, tension oscillates
with the same relative amplitude `a`, exactly, at fixed speed. -/
theorem tension_oscillation_amplitude (rho c a : Rat) :
    tension (rho * (1 + a)) c = (1 + a) * tension rho c := by
  unfold tension; ring

theorem tension_oscillation_band {rho c a : Rat} (hr : 0 < rho)
    (hc : 0 < c) (ha : -5 / 100 ≤ a) (ha' : a ≤ 5 / 100) :
    (95 / 100) * tension rho c ≤ tension (rho * (1 + a)) c
      ∧ tension (rho * (1 + a)) c
        ≤ (105 / 100) * tension rho c := by
  rw [tension_oscillation_amplitude]
  have ht : 0 < tension rho c := tension_pos hr hc
  constructor <;> nlinarith [ht, ha, ha']

end

end LeanPool.StringModes
