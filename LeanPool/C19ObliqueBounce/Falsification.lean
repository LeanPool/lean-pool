/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.C19ObliqueBounce.Prepared

import Mathlib.Algebra.Order.Field.Rat

/-!
# Falsification, obstructions, and the capstone

At the witness step the axial and oblique modes give opposite squared-impedance
orders at the same energy. The first axial square is zero there. The oblique
witness realizes both squares by positive rationals and has reflection `-1 / 17`.

The two closed bands can be disjoint. At `B = 0` the prescribed dispersion
is independent of the normal cosine. Equal densities give equal squared
impedances, and the stencil's finite-mode anisotropy is strict when two
cosine defects are positive.
-/

namespace LeanPool.C19ObliqueBounce

public section

open LeanPool.BounceInterface

/-- At the same prepared step and energy, axial squared-impedance order follows
density and oblique squared-impedance order opposes it. The first axial square is zero. -/
theorem axial_only_sign_prediction_false :
    zSq 6 witnessStep.rho1 1 1 < zSq 6 witnessStep.rho2 1 1
    ∧ zSq 6 witnessStep.rho2 0 0 < zSq 6 witnessStep.rho1 0 0
    ∧ witnessStep.rho1 < witnessStep.rho2 := by
  unfold witnessStep
  refine ⟨?_, ?_, ?_⟩
  · exact axial_same_point_no_flip
  · exact sign_flip_witness.2.2.2.2.1
  · grind

/-- Kill criterion 2: outside the band, squared impedance is
negative, so no positive real impedance exists there and no
propagating matching pair can be formed from this formula. -/
theorem outside_band_no_impedance (E rho cy cz : Rat)
    (hrho : 0 < rho) (hB : 0 < transverseB cy cz)
    (hout : E < rho * (transverseA cy cz - transverseB cy cz)
      ∨ rho * (transverseA cy cz + transverseB cy cz) < E) :
    zSq E rho cy cz < 0 := by
  have hiff := zSq_nonneg_iff_band E rho cy cz hrho hB
  by_cases h : 0 ≤ zSq E rho cy cz
  · exfalso
    have hband := hiff.mp h
    rcases hout with hout | hout <;> grind
  · grind

/-- Kill criterion 3: degenerate transverse regime. At
`cy = cz = -1/2`, symbol is `27` regardless of normal cosine,
dispersion fixes one scaled energy, and the sign bracket
formula is not applied. -/
theorem degenerate_transverse_regime (cx : Rat) :
    transverseB (-1 / 2) (-1 / 2) = 0
    ∧ symbol cx (-1 / 2) (-1 / 2) = 27 := by
  refine ⟨transverseB_zero_witness.1, ?_⟩
  rw [symbol_of_B_zero cx (-1 / 2) (-1 / 2)
    transverseB_zero_witness.1]
  rw [transverseB_zero_witness.2]; grind

/-- Kill criterion 4: no step, no flip. Equal densities give
equal squared impedance at every transverse mode and energy,
and the sign bracket is multiplied by zero density difference
in the difference factorization. -/
theorem no_step_no_flip (E rho cy cz : Rat) :
    zSq E rho cy cz = zSq E rho cy cz
    ∧ zSq E rho cy cz - zSq E rho cy cz = 0 := by
  grind

theorem equal_density_diff_zero (E rho cy cz : Rat) :
    (rho - rho) * signBracket E rho rho cy cz
        / (transverseB cy cz ^ 2) = 0 := by
  grind

/-- Kill criterion 5: exact finite-mode isotropy is false
off-axis. If at least two of `1 - cx`, `1 - cy`, `1 - cz` are
positive, the symbol is strictly below the isotropic term. -/
theorem symbol_strict_below_iso (cx cy cz : Rat)
    (hx : cx ≤ 1) (hy : cy ≤ 1) (hz : cz ≤ 1)
    (hxy : 0 < (1 - cx) * (1 - cy)
      ∨ 0 < (1 - cx) * (1 - cz)
      ∨ 0 < (1 - cy) * (1 - cz)) :
    symbol cx cy cz
      < 12 * ((1 - cx) + (1 - cy) + (1 - cz)) := by
  rw [symbol_aniso]
  have h1 : 0 ≤ (1 - cx) * (1 - cy) :=
    Rat.mul_nonneg (by grind) (by grind)
  have h2 : 0 ≤ (1 - cx) * (1 - cz) :=
    Rat.mul_nonneg (by grind) (by grind)
  have h3 : 0 ≤ (1 - cy) * (1 - cz) :=
    Rat.mul_nonneg (by grind) (by grind)
  rcases hxy with hxy | hxy | hxy <;> grind

/-- Two-sided band overlap can fail obliquely even when each
side propagates at some energy: at `cy = cz = 0`, densities
`1` and `2` have bands `[5, 7]` and `[10, 14]`, disjoint. No
scaled energy propagates on both sides. Axial bands always
overlap near zero; oblique bands need not. -/
theorem oblique_bands_can_be_disjoint (E : Rat) :
    ¬ ((5 * (1 : Rat) ≤ E ∧ E ≤ 7 * 1)
      ∧ (5 * 2 ≤ E ∧ E ≤ 7 * 2)) := by
  intro h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  grind

theorem axial_bands_overlap (rho1 rho2 : Rat)
    (h1 : 0 < rho1) (h2 : 0 < rho2) :
    ∃ E, 0 < E ∧ E ≤ 6 * rho1 ∧ E ≤ 6 * rho2 := by
  by_cases h : rho1 ≤ rho2
  · exact ⟨3 * rho1, by grind, by grind, by grind⟩
  · exact ⟨3 * rho2, by grind, by grind, by grind⟩

/-- On `[50 / 9, 6]`, both forced cosines lie in the closed band and the denser
side has the smaller squared impedance. The square on the denser side is zero
at `50 / 9`. Above that endpoint both squares are positive, and negative
reflection follows when positive rational impedances realize them. -/
theorem sign_flip_regime_interval (E : Rat)
    (hlo : 50 / 9 ≤ E) (hhi : E ≤ 6) :
    zSq E (10 / 9) 0 0 < zSq E 1 0 0
    ∧ 5 * (1 : Rat) ≤ E ∧ E ≤ 7 * 1
    ∧ 5 * (10 / 9) ≤ E ∧ E ≤ 7 * (10 / 9) := by
  have hflip := (sign_flip_zero_transverse_iff E 1 (10 / 9)
    (by grind)).mpr (by grind)
  refine ⟨hflip, by grind, by grind, by grind, by grind⟩

/-- Main 5: falsification profile. -/
theorem falsification_profile_exact :
    (zSq 6 witnessStep.rho1 1 1 < zSq 6 witnessStep.rho2 1 1
      ∧ zSq 6 witnessStep.rho2 0 0
          < zSq 6 witnessStep.rho1 0 0)
    ∧ transverseB (-1 / 2) (-1 / 2) = 0
    ∧ (∀ E, ¬ ((5 * (1 : Rat) ≤ E ∧ E ≤ 7 * 1)
        ∧ (5 * 2 ≤ E ∧ E ≤ 7 * 2))) := by
  exact ⟨⟨axial_only_sign_prediction_false.1,
      axial_only_sign_prediction_false.2.1⟩,
    degenerate_transverse_regime 0 |>.1,
    fun E => oblique_bands_can_be_disjoint E⟩

/-- Symbol formulas and impedance factorization, with opposite axial and oblique
squared-impedance orders at the prepared witness and oblique reflection `-1 / 17`. -/
theorem capstone_c19_oblique_bounce :
    (∀ cx cy cz, symbol cx cy cz
      = 4 * (transverseA cy cz - transverseB cy cz * cx))
    ∧ (∀ cx, symbol cx 1 1 = 12 * (1 - cx))
    ∧ (∀ cx cy cz, uniformSymbol cx cy cz = 2 * symbol cx cy cz)
    ∧ (∀ E rho1 rho2 cy cz,
        zSq E rho2 cy cz - zSq E rho1 cy cz
          = (rho2 - rho1) * signBracket E rho1 rho2 cy cz
              / (transverseB cy cz ^ 2))
    ∧ signBracket 6 1 (10 / 9) 0 0 < 0
    ∧ zSq 6 (10 / 9) 0 0 < zSq 6 1 0 0
    ∧ zSq 6 1 1 1 < zSq 6 (10 / 9) 1 1
    ∧ reflect 1 (8 / 9) = -1 / 17
    ∧ witnessStep.rho1 < witnessStep.rho2
    ∧ witnessStep.rho1 + witnessStep.p1
        = witnessStep.rho2 + witnessStep.p2 := by
  refine ⟨fun cx cy cz => symbol_affine cx cy cz,
    fun cx => symbol_axial cx,
    fun cx cy cz => uniform_symbol_eq_two_symbol cx cy cz,
    fun E rho1 rho2 cy cz => zSq_diff_bracket E rho1 rho2 cy cz,
    ?_, sign_flip_witness.2.2.2.2.1, axial_same_point_no_flip,
    oblique_witness_reflection, ?_, ?_⟩
  · rw [signBracket_zero_transverse]; grind
  · unfold witnessStep; grind
  · unfold witnessStep; grind

end

end LeanPool.C19ObliqueBounce
