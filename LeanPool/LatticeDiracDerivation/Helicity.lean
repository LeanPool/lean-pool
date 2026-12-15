/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.BilinearObservables

/-!
# cube-derived spin spectrum and scoped helicity

In the cubical orientation convention, `standardCubicalSpin 0` is paired with
the `pz` momentum coordinate.  This stage constructs the two axis-aligned
positive-frequency moving spinors and proves their half-valued helicities.  It
does not add a new spin postulate.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- The helicity action for momentum along the first lattice axis. -/
def freeSpinorAxis0Helicity (z : CubicalCell4) : CubicalCell4 :=
  standardCubicalSpin 0 z

/-- The down basis state in the native two-channel sector. -/
def freeSpinorTwoChannelDown : UniformCell2
  | 0 => 1
  | _ => 0

/-- The up basis state in the native two-channel sector. -/
def freeSpinorTwoChannelUp : UniformCell2
  | 0 => 0
  | _ => 1

theorem free_spinor_axis0_helicity_down :
    freeSpinorAxis0Helicity (standardCell4Basis 0) =
      fun component => (-1 / 2 : ℂ) * standardCell4Basis 0 component := by
  exact standard_spin0_basis_spectrum.1

theorem free_spinor_axis0_helicity_up :
    freeSpinorAxis0Helicity (standardCell4Basis 1) =
      fun component => (1 / 2 : ℂ) * standardCell4Basis 1 component := by
  exact standard_spin0_basis_spectrum.2.1

theorem free_spinor_axis0_helicity_square (z : CubicalCell4) :
    freeSpinorAxis0Helicity (freeSpinorAxis0Helicity z) =
      fun component => (1 / 4 : ℂ) * z component := by
  exact standard_spin_component_square 0 z

theorem free_spinor_axis_aligned_moving_helicity_down
    (mass energy pz : ℝ) :
    freeSpinorAxis0Helicity
        (normalizedPositiveFrequencyEmbedding
          mass energy 0 0 pz freeSpinorTwoChannelDown) =
      fun component => (-1 / 2 : ℂ) *
        normalizedPositiveFrequencyEmbedding
          mass energy 0 0 pz freeSpinorTwoChannelDown component := by
  funext component
  fin_cases component <;>
    simp [freeSpinorAxis0Helicity, freeSpinorTwoChannelDown,
      normalizedPositiveFrequencyEmbedding, positivePauliSpatial,
      standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, cubicalStandardAlphaX,
      cubicalStandardAlphaY] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem free_spinor_axis_aligned_moving_helicity_up
    (mass energy pz : ℝ) :
    freeSpinorAxis0Helicity
        (normalizedPositiveFrequencyEmbedding
          mass energy 0 0 pz freeSpinorTwoChannelUp) =
      fun component => (1 / 2 : ℂ) *
        normalizedPositiveFrequencyEmbedding
          mass energy 0 0 pz freeSpinorTwoChannelUp component := by
  funext component
  fin_cases component <;>
    simp [freeSpinorAxis0Helicity, freeSpinorTwoChannelUp,
      normalizedPositiveFrequencyEmbedding, positivePauliSpatial,
      standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, cubicalStandardAlphaX,
      cubicalStandardAlphaY] <;>
    ring_nf <;> norm_num [Complex.I_sq]

/-- Certificate for the axis helicity eigenstates of both energy branches. -/
structure HelicityCertificate : Prop where
  down : freeSpinorAxis0Helicity (standardCell4Basis 0) =
    fun component => (-1 / 2 : ℂ) * standardCell4Basis 0 component
  up : freeSpinorAxis0Helicity (standardCell4Basis 1) =
    fun component => (1 / 2 : ℂ) * standardCell4Basis 1 component
  square : ∀ z, freeSpinorAxis0Helicity (freeSpinorAxis0Helicity z) =
    fun component => (1 / 4 : ℂ) * z component
  movingDown : ∀ mass energy pz,
    freeSpinorAxis0Helicity
        (normalizedPositiveFrequencyEmbedding
          mass energy 0 0 pz freeSpinorTwoChannelDown) =
      fun component => (-1 / 2 : ℂ) *
        normalizedPositiveFrequencyEmbedding
          mass energy 0 0 pz freeSpinorTwoChannelDown component
  movingUp : ∀ mass energy pz,
    freeSpinorAxis0Helicity
        (normalizedPositiveFrequencyEmbedding
          mass energy 0 0 pz freeSpinorTwoChannelUp) =
      fun component => (1 / 2 : ℂ) *
        normalizedPositiveFrequencyEmbedding
          mass energy 0 0 pz freeSpinorTwoChannelUp component

theorem free_spinor_helicity : HelicityCertificate where
  down := free_spinor_axis0_helicity_down
  up := free_spinor_axis0_helicity_up
  square := free_spinor_axis0_helicity_square
  movingDown := free_spinor_axis_aligned_moving_helicity_down
  movingUp := free_spinor_axis_aligned_moving_helicity_up

end
end LeanDirac
