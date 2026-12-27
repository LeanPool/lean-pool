/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BlackbodyInterface.Basic

/-! # Blackbody interface: regimes and scaling

Zero width is exactly sharp in both readouts, half
width halves effective temperature, sixteenths
flux, and doubles peak, joint scale-width scaling
leaves every readout invariant, temperature
scaling is linear in effective temperature,
quartic in flux, and inverse in peak, and large
width drives softening below every tolerance.

Candidate model only. Claims only what Lean proves.
No added numbers: scaling and tolerance are
declared inputs. Greg D. Partin's C19 foundation
is credited distinctly in the card and
formalization; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo
DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct
from this Apache-2.0 source.
-/

namespace LeanPool.BlackbodyInterface

public section

theorem effTemp_zero_temp (H sigma : Rat) :
    effTemp 0 H sigma = 0 := by
  unfold effTemp; grind

theorem flux_zero_temp (a H sigma : Rat) :
    flux a 0 H sigma = 0 := by
  unfold flux effTemp quartic; grind

theorem effTemp_scale_temp {k T H sigma : Rat} :
    effTemp (k * T) H sigma
      = k * effTemp T H sigma := by
  unfold effTemp; grind

theorem flux_scale_temp {k a T H sigma : Rat} :
    flux a (k * T) H sigma
      = quartic k * flux a T H sigma := by
  unfold flux
  rw [effTemp_scale_temp, quartic_mul]
  grind

theorem peak_scale_temp {k b T H sigma : Rat}
    (hk : 0 < k) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    peak b (k * T) H sigma
      = peak b T H sigma / k := by
  unfold peak
  rw [effTemp_scale_temp]
  have h1 : effTemp T H sigma ≠ 0 := by
    have := effTemp_pos hT hH hs
    grind
  have h2 : k ≠ 0 := by grind
  grind

theorem flux_scale_coeff {k a T H sigma : Rat} :
    flux (k * a) T H sigma
      = k * flux a T H sigma := by
  unfold flux; grind

theorem peak_scale_coeff {k b T H sigma : Rat} :
    peak (k * b) T H sigma
      = k * peak b T H sigma := by
  unfold peak; grind

theorem effTemp_joint_scale {k T H sigma : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effTemp T (k * H) (k * sigma)
      = effTemp T H sigma := by
  unfold effTemp
  rw [soften_scale hk hH hs]

theorem flux_joint_scale {k a T H sigma : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    flux a T (k * H) (k * sigma)
      = flux a T H sigma := by
  unfold flux
  rw [effTemp_joint_scale hk hH hs]

theorem peak_joint_scale {k b T H sigma : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    peak b T (k * H) (k * sigma)
      = peak b T H sigma := by
  unfold peak
  rw [effTemp_joint_scale hk hH hs]

theorem soften_large_width_bound {H sigma eps : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (heps : 0 < eps)
    (h : H / eps < sigma) :
    soften H sigma < eps := by
  unfold soften
  rw [div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  rw [div_lt_iff_of_pos heps] at h
  have h1 : (0:Rat) < eps * H := Rat.mul_pos heps hH
  have h2 : eps * sigma = sigma * eps := by grind
  grind

theorem flux_half_width {a T H : Rat} (hH : 0 < H) :
    flux a T H H = sharpFlux a T / 16 :=
  flux_half hH

theorem peak_half_width {b T H : Rat} (hT : 0 < T)
    (hH : 0 < H) :
    peak b T H H = 2 * sharpPeak b T :=
  peak_half hT hH

/-! ## Mains: Regimes -/

/-- Main: temp_regimes. -/
theorem temp_regimes {a b T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) :
    effTemp T H 0 = T
      ∧ flux a T H 0 = sharpFlux a T
      ∧ peak b T H 0 = sharpPeak b T
      ∧ effTemp T H H = T / 2
      ∧ flux a T H H = sharpFlux a T / 16
      ∧ peak b T H H = 2 * sharpPeak b T
      ∧ effTemp 0 H sigma = 0
      ∧ flux a 0 H sigma = 0 := by
  exact ⟨effTemp_zero_width hH,
    flux_zero_width hH,
    peak_zero_width hT hH,
    effTemp_half hH,
    flux_half_width hH,
    peak_half_width hT hH,
    effTemp_zero_temp H sigma,
    flux_zero_temp a H sigma⟩

/-- Main: width_scaling_regimes. -/
theorem width_scaling_regimes
    {k a b T H sigma eps : Rat}
    (hk : 0 < k) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (heps : 0 < eps) :
    effTemp T (k * H) (k * sigma)
        = effTemp T H sigma
      ∧ flux a T (k * H) (k * sigma)
        = flux a T H sigma
      ∧ peak b T (k * H) (k * sigma)
        = peak b T H sigma
      ∧ effTemp (k * T) H sigma
        = k * effTemp T H sigma
      ∧ flux a (k * T) H sigma
        = quartic k * flux a T H sigma
      ∧ peak b (k * T) H sigma
        = peak b T H sigma / k
      ∧ (H / eps < sigma → soften H sigma < eps) := by
  exact ⟨effTemp_joint_scale hk hH hs,
    flux_joint_scale hk hH hs,
    peak_joint_scale hk hH hs,
    effTemp_scale_temp,
    flux_scale_temp,
    peak_scale_temp hk hT hH hs,
    fun h => soften_large_width_bound hH hs heps h⟩
