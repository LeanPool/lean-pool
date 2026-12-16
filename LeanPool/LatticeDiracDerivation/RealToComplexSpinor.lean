/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit b0d6a294726997d3f56e71902d75380867cc2a66.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.RealCubicalIncidence
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Eight real corners as a free four-component Dirac spinor

The real-part map on the negative flavor embedding has an explicit inverse.
This identifies a real form of the free symbol for real mass and momenta.
It does not derive a privileged choice of flavor or a nonlinear field background.
-/

@[expose] public section

namespace LeanDirac

noncomputable section

open Complex

/-- Pair the corners exchanged by K in the standard negative-flavor frame. -/
def packRealCube (f : RealCube) : CubicalCell4
  | 0 => ⟨f 0, -f 3⟩
  | 1 => ⟨f 5, f 6⟩
  | 2 => ⟨f 4, -f 7⟩
  | _ => ⟨-f 1, -f 2⟩

/-- The inverse reads the real components of the existing Dirac embedding. -/
def unpackRealCube (z : CubicalCell4) : RealCube :=
  fun c => (cubicalDiracEmbedMinus z c).re

theorem unpack_pack_realCube (f : RealCube) : unpackRealCube (packRealCube f) = f := by
  funext c
  fin_cases c <;>
    simp [unpackRealCube, cubicalDiracEmbedMinus, cubicalEmbedMinus,
      standardToCubicalMinus, packRealCube]

theorem pack_unpack_realCube (z : CubicalCell4) : packRealCube (unpackRealCube z) = z := by
  funext c
  fin_cases c <;> apply Complex.ext <;>
    simp [unpackRealCube, cubicalDiracEmbedMinus, cubicalEmbedMinus,
      standardToCubicalMinus, packRealCube]

/-- All eight real degrees of freedom are retained. -/
def realCubeSpinor : RealCube ≃ₗ[ℝ] CubicalCell4 where
  toFun := packRealCube
  invFun := unpackRealCube
  left_inv := unpack_pack_realCube
  right_inv := pack_unpack_realCube
  map_add' f g := by
    funext c
    fin_cases c <;> apply Complex.ext <;> simp [packRealCube, add_comm]
  map_smul' t f := by
    funext c
    fin_cases c <;> apply Complex.ext <;> simp [packRealCube]

theorem realCubeSpinor_K (f : RealCube) :
    realCubeSpinor (realCubeK f) = fun j => I * realCubeSpinor f j := by
  change packRealCube (realCubeK f) = fun j => I * packRealCube f j
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [packRealCube, realCubeK_apply, cubicalBit2, cubicalFlip1, cubicalFlip2]

theorem realCubeSpinor_hamiltonian (m x y z : ℝ) (f : RealCube) :
    realCubeSpinor (realCubeH m x y z f) =
      cubicalStandardHamiltonian m x y z (realCubeSpinor f) := by
  change packRealCube (realCubeH m x y z f) =
    cubicalStandardHamiltonian m x y z (packRealCube f)
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [packRealCube, realCubeH, realCubeBeta, realCubeGamma, realCubeSign,
      cubicalFlip, cubicalFlip0, cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1,
      cubicalBit2, cubicalStandardHamiltonian, cubicalStandardSpatial, cubicalStandardBeta,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    ring

/-- The real velocity equation and the free Dirac mode equation are equivalent.
Here v denotes instantaneous velocity. No differentiability of a trajectory is assumed. -/
theorem realCube_free_dirac_iff (m x y z : ℝ) (f v : RealCube) :
    realCubeK v = realCubeH m x y z f ↔
      (fun j => I * realCubeSpinor v j) =
        cubicalStandardHamiltonian m x y z (realCubeSpinor f) := by
  rw [← realCubeSpinor_K, ← realCubeSpinor_hamiltonian, realCubeSpinor.injective.eq_iff]

/-- A change of real coordinates transports both the derivative and the mode equation.
The two sides quantify their own velocities at the given time. -/
theorem realCube_dirac_trajectory_iff (m x y z : ℝ) (f : ℝ → RealCube) (t : ℝ) :
    (∃ v, HasDerivAt f v t ∧ realCubeK v = realCubeH m x y z (f t)) ↔
      ∃ w : CubicalCell4, HasDerivAt (realCubeSpinor ∘ f) w t ∧
        (fun j => I * w j) = cubicalStandardHamiltonian m x y z (realCubeSpinor (f t)) := by
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨realCubeSpinor v, ?_, (realCube_free_dirac_iff m x y z (f t) v).mp he⟩
    exact realCubeSpinor.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hv
  · rintro ⟨w, hw, he⟩
    refine ⟨realCubeSpinor.symm w, ?_, ?_⟩
    · let back := realCubeSpinor.symm.toContinuousLinearEquiv.toContinuousLinearMap
      have h : HasDerivAt (realCubeSpinor.symm ∘ (realCubeSpinor ∘ f))
          (realCubeSpinor.symm w) t :=
        back.hasFDerivAt.comp_hasDerivAt t hw
      simpa [Function.comp_def] using h
    · rw [realCube_free_dirac_iff, realCubeSpinor.apply_symm_apply]
      exact he

end

end LeanDirac
