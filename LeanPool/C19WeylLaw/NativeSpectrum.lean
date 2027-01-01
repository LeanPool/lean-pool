/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Core.C19Fourier

/-!
# Normalized native C19 bond quadratic form of a Fourier character

This is the geometry-to-symbol portion of the action handoff. The expression
is the C19 weighted difference of a unit character, before the full area's
field substitution and `1 / (2 * chi0^2)` prefactor. Its value is proved
equal to the imported native transport symbol rather than chosen to be that
symbol. The finite periodic operator eigenrelation, mode count, and Weyl
asymptotic are separate obligations.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- The directed weighted C19 bond quadratic form of one unit character. -/
def nativeModeBondEnergy (k : LatticeMomentum) (site : InfiniteCubicSite) : ℝ :=
  ∑ direction : C19Neighbor,
    c19Weight direction *
      Complex.normSq
        (cubicLatticeCharacter k site -
          cubicLatticeCharacter k (infiniteC19Neighbor site direction))

/-- Every site sees the same exact C19 energy for a unit plane wave. -/
theorem native_mode_bond_energy_eq_symbol
    (k : LatticeMomentum) (site : InfiniteCubicSite) :
    nativeModeBondEnergy k site = c19TransportSymbol k := by
  unfold nativeModeBondEnergy c19TransportSymbol
  apply Finset.sum_congr rfl
  intro direction _
  rw [cubic_character_neighbor]
  have hfactor :
      cubicLatticeCharacter k site -
          cubicLatticeCharacter k site * c19Character k direction =
        cubicLatticeCharacter k site * (1 - c19Character k direction) := by
    ring
  rw [hfactor, Complex.normSq_mul, cubic_character_normSq_one]
  ring

theorem native_mode_bond_energy_nonnegative
    (k : LatticeMomentum) (site : InfiniteCubicSite) :
    0 ≤ nativeModeBondEnergy k site := by
  rw [native_mode_bond_energy_eq_symbol]
  exact c19_transport_symbol_nonnegative k

theorem native_mode_bond_energy_zero
    (site : InfiniteCubicSite) :
    nativeModeBondEnergy (fun _ => 0) site = 0 := by
  rw [native_mode_bond_energy_eq_symbol]
  exact c19_transport_symbol_zero

/-- The coefficient 12 is inherited from the weighted second moment of the
face and edge bonds; the fourth-order remainder remains explicit. -/
theorem native_mode_energy_quadratic_plus_remainder
    (k : LatticeMomentum) (site : InfiniteCubicSite) :
    nativeModeBondEnergy k site =
      c19QuadraticSymbol k + c19SpatialRemainder k := by
  rw [native_mode_bond_energy_eq_symbol,
    c19_symbol_exact_quadratic_plus_remainder]

/-- Fixed measured momentum represented at lattice spacing `spacing`. -/
def scaledMomentum (spacing : ℝ) (k : LatticeMomentum) : LatticeMomentum :=
  fun j => spacing * k j

theorem scaled_quadratic_symbol (spacing : ℝ) (k : LatticeMomentum) :
    c19QuadraticSymbol (scaledMomentum spacing k) =
      spacing ^ 2 * c19QuadraticSymbol k := by
  unfold c19QuadraticSymbol scaledMomentum
  ring

/-- At fixed physical momentum, the native bond energy per squared spacing
approaches the action-derived isotropic quadratic symbol with an explicit
bounded-band error. Adapted from the Huygens comparison proof, using only
the C19Core symbol and remainder bound as dependencies. -/
theorem fixed_scale_native_mode_energy
    (spacing radius : ℝ) (k : LatticeMomentum) (site : InfiniteCubicSite)
    (hspacing : 0 < spacing) (hradius : 0 ≤ radius)
    (hband : ∀ j, |k j| ≤ radius)
    (hsmall : 2 * (spacing * radius) ≤ 1) :
    |nativeModeBondEnergy (scaledMomentum spacing k) site / spacing ^ 2 -
      c19QuadraticSymbol k| ≤ 40 * spacing ^ 2 * radius ^ 4 := by
  have hscaled (j : Fin 3) :
      |scaledMomentum spacing k j| ≤ spacing * radius := by
    rw [scaledMomentum, abs_mul, abs_of_pos hspacing]
    exact mul_le_mul_of_nonneg_left (hband j) hspacing.le
  have hbound := c19_spatial_remainder_bound
    (scaledMomentum spacing k) (spacing * radius)
    (mul_nonneg hspacing.le hradius) hscaled hsmall
  have hquad := scaled_quadratic_symbol spacing k
  have hspacing2 : 0 < spacing ^ 2 := sq_pos_of_pos hspacing
  have hsplit : c19TransportSymbol (scaledMomentum spacing k) =
      spacing ^ 2 * c19QuadraticSymbol k +
        c19SpatialRemainder (scaledMomentum spacing k) := by
    rw [c19_symbol_exact_quadratic_plus_remainder, hquad]
  rw [native_mode_bond_energy_eq_symbol, hsplit]
  have hidentity :
      (spacing ^ 2 * c19QuadraticSymbol k +
          c19SpatialRemainder (scaledMomentum spacing k)) / spacing ^ 2 -
        c19QuadraticSymbol k =
          c19SpatialRemainder (scaledMomentum spacing k) / spacing ^ 2 := by
    field_simp
    ring
  rw [hidentity, abs_div, abs_of_pos hspacing2]
  calc
    |c19SpatialRemainder (scaledMomentum spacing k)| / spacing ^ 2 ≤
        40 * (spacing * radius) ^ 4 / spacing ^ 2 := by
      exact div_le_div_of_nonneg_right hbound hspacing2.le
    _ = 40 * spacing ^ 2 * radius ^ 4 := by
      field_simp

end
end WeylC19
