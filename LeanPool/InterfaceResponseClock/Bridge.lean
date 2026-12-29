/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.InterfaceResponseClock.Degeneracy

/-!
# Bridge: three channels must agree, or the merger dies

Candidate model only. This module is the derived connection to
the merged packages, stated with their exact formulas as
hypotheses, no result imported and no number added:

* `GravityHesitanceAtmosphere` (merged): mass difference over
  reported mass is `sigma / H`; light bounce magnitude is the
  sharp reflection attenuated by `1 / (1 + k * sigma)`, and two
  wavenumbers identify `sigma` with no sharp amplitude needed.
* `C19ObliqueBounce` (merged): exact oblique witness sharp
  reflection `-1 / 17` at densities `1` and `10 / 9`, Greg
  D. Partin's C19 action credited distinctly, not a coauthor.
* This package: phase readout identifies `x = w * tau`,
  `sigma = c * tau`.

Merger content, none of it in any single package: the three
independent channels (mass, magnitude, phase) over-determine
`(sigma, c, tau)`. Any two solve the third; the third then is a
falsifiable prediction with no refit. In particular a light
carrier forces the phase coordinate to equal the magnitude
load, `w * tau = k * sigma` under `w = k * c`, so a phase scan
and a magnitude scan of the same interface must return the same
dimensionless number or the light-carrier merger is dead. The
magnitude ansatz kernel and the Laplace kernel cannot both be
exact at positive load, so the merger also forces a kernel
choice that phase measurement decides. Nothing here derives
`sigma`, `c`, or `tau`, and nothing is measured.

Provenance: Joseph Bolle directed, designed, selected, and
reviewed; Kai, an AI, wrote most of the Lean proofs.
-/

namespace LeanPool.InterfaceResponseClock

public section

/-- Mass channel plus phase channel solve the carrier:
`sigma = H * m` (mass difference ratio `m = sigma / H` from
GravityHesitanceAtmosphere) and `x = w * tau` give
`c * x = w * H * m`, carrier pinned with no magnitude input. -/
theorem carrier_from_mass_and_phase {sigma c tau H m w x : Rat}
    (hclock : sigma = c * tau) (hmass : sigma = H * m)
    (hx : x = w * tau) : c * x = w * (H * m) := by
  have h1 : c * x = w * sigma := by rw [hx, hclock]; grind
  rw [h1, hmass]

/-- Mass channel plus magnitude channel solve the load:
`k * sigma = k * H * m`, phase-free width identification
already in GravityHesitanceAtmosphere, restated as the
prediction the phase channel must match. -/
theorem load_from_mass {sigma H m k : Rat}
    (hmass : sigma = H * m) : k * sigma = k * (H * m) := by
  rw [hmass]

/-- Light-carrier merger prediction: under `w = k * c` the phase
coordinate equals the magnitude load exactly. A phase scan and
a magnitude scan returning different dimensionless numbers kill
the light-carrier merger, no refit. -/
theorem phase_eq_load_of_light {sigma c tau k w : Rat}
    (hclock : sigma = c * tau) (hw : w = k * c) :
    w * tau = k * sigma := by
  rw [hw, hclock]; grind

/-- Converse: phase coordinate equal to magnitude load at
positive wavenumber and clock forces the carrier relation
`w = k * c`. Agreement is not a coincidence the model can
absorb; it pins the carrier. -/
theorem light_of_phase_eq_load {sigma c tau k w : Rat}
    (hclock : sigma = c * tau) (_hk : k ≠ 0) (htau : tau ≠ 0)
    (h : w * tau = k * sigma) : w = k * c := by
  rw [hclock] at h
  have h2 : w * tau = (k * c) * tau := by rw [h]; grind
  exact eq_of_mul_eq_mul_right_clock htau h2

/-- Kernel choice forced: ansatz magnitude squared
`1 / (1 + x)^2` and Laplace magnitude squared `1 / (1 + x^2)`
agree only at zero load. Cross-multiplied: equality of
denominators at nonnegative load forces `x = 0`, so at any
positive width at most one kernel is exact and phase decides. -/
theorem kernels_agree_only_zero {x : Rat} (_hx : 0 ≤ x)
    (h : (1 + x) ^ 2 = 1 + x ^ 2) : x = 0 := by
  have h2 : 2 * x = 0 := by
    have := h
    grind
  grind

/-- C19 witness under the clock: sharp reflection `-1 / 17`
(C19ObliqueBounce oblique witness) attenuated by either kernel
keeps its sign at positive load; sign flip against density
order survives the clock, magnitude does not. Cross-multiplied
ansatz form: `(1 + x) * rEff = -1 / 17` forces `rEff < 0`. -/
theorem c19_witness_sign_survives {x rEff : Rat} (hx : 0 < x)
    (h : (1 + x) * rEff = -1 / 17) : rEff < 0 := by
  by_cases hlt : rEff < 0
  · exact hlt
  · have hge : 0 ≤ rEff := by grind
    have hpos : 0 ≤ (1 + x) * rEff := by
      apply Rat.mul_nonneg _ hge; grind
    rw [h] at hpos; grind

/-- C19 witness magnitude bound: attenuated witness is strictly
smaller in magnitude than sharp at positive load, stated
cross-multiplied without absolute value: `-1 / 17 < rEff`. -/
theorem c19_witness_attenuated {x rEff : Rat} (hx : 0 < x)
    (h : (1 + x) * rEff = -1 / 17) : -1 / 17 < rEff := by
  have hneg : rEff < 0 := c19_witness_sign_survives hx h
  have h3 : x * (-rEff) > 0 := Rat.mul_pos hx (by grind)
  have h2 : (1 + x) * rEff < rEff := by grind
  rw [h] at h2
  exact h2

/-- Three-channel over-determination capstone: mass, magnitude,
and phase channels with a light carrier force all three
dimensionless readouts to one number, and any disagreement
among them falsifies the merger. -/
theorem three_channel_agreement {sigma c tau H m k w : Rat}
    (hclock : sigma = c * tau) (hmass : sigma = H * m)
    (hw : w = k * c) :
    w * tau = k * sigma ∧ k * sigma = k * (H * m) ∧
      c * (w * tau) = w * (H * m) := by
  refine ⟨phase_eq_load_of_light hclock hw, load_from_mass hmass, ?_⟩
  exact carrier_from_mass_and_phase hclock hmass rfl

end

end LeanPool.InterfaceResponseClock
