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

public import LeanPool.LatticeDiracDerivation.CubicalClifford

/-!
# A real form of the signed cube

Only the corner indices, bit readers and coordinate flips are reused here.
All amplitudes, signs, endomorphisms and scale constraints in this file are real.
The choice of the last two coordinates fixes one oriented plane.
-/

@[expose] public section

namespace LeanDirac

noncomputable section

/-- One real amplitude at each binary corner. -/
abbrev RealCube := CubicalCorner → ℝ

/-- The sign counts occupied coordinates preceding the flipped coordinate. -/
def realCubeSign (a : Fin 3) (c : CubicalCorner) : ℝ :=
  match a with
  | 0 => 1
  | 1 => if cubicalBit0 c = 0 then 1 else -1
  | _ => if (cubicalBit0 c + cubicalBit1 c) % 2 = 0 then 1 else -1

/-- Real signed incidence along one axis. -/
def realCubeGamma (a : Fin 3) (f : RealCube) : RealCube :=
  fun c => realCubeSign a c * f (cubicalFlip a c)

/-- The two parity classes of the cube. -/
def realCubeBeta (f : RealCube) : RealCube := fun c =>
  if (cubicalBit0 c + cubicalBit1 c + cubicalBit2 c) % 2 = 0 then f c else -f c

/-- Flip the last two bits and attach the sign of the last bit. -/
def realCubeK : RealCube →ₗ[ℝ] RealCube where
  toFun f c := if cubicalBit2 c = 0 then f (cubicalFlip1 (cubicalFlip2 c))
    else -f (cubicalFlip1 (cubicalFlip2 c))
  map_add' f g := by
    funext c
    by_cases h : cubicalBit2 c = 0 <;> simp [h, add_comm]
  map_smul' t f := by
    funext c
    by_cases h : cubicalBit2 c = 0 <;> simp [h]

theorem realCubeK_apply (f : RealCube) (c : CubicalCorner) :
    realCubeK f c = if cubicalBit2 c = 0 then f (cubicalFlip1 (cubicalFlip2 c))
      else -f (cubicalFlip1 (cubicalFlip2 c)) := rfl

theorem realCubeK_square (f : RealCube) : realCubeK (realCubeK f) = -f := by
  funext c
  fin_cases c <;> simp [realCubeK_apply, cubicalBit2, cubicalFlip1, cubicalFlip2]

theorem realCubeK_gamma (a : Fin 3) (f : RealCube) :
    realCubeK (realCubeGamma a f) = realCubeGamma a (realCubeK f) := by
  funext c
  fin_cases a <;> fin_cases c <;>
    simp [realCubeK_apply, realCubeGamma, realCubeSign, cubicalFlip, cubicalFlip0,
      cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1, cubicalBit2]

theorem realCubeK_beta (f : RealCube) :
    realCubeK (realCubeBeta f) = realCubeBeta (realCubeK f) := by
  funext c
  fin_cases c <;>
    simp [realCubeK_apply, realCubeBeta, cubicalBit0, cubicalBit1, cubicalBit2,
      cubicalFlip1, cubicalFlip2]

/-- The spatial frame agrees with cubicalNativeSpatial. -/
def realCubeH (m x y z : ℝ) (f : RealCube) : RealCube :=
  m • realCubeBeta f + z • realCubeGamma 0 f - y • realCubeGamma 1 f -
    x • realCubeGamma 2 f

theorem realCubeK_hamiltonian (m x y z : ℝ) (f : RealCube) :
    realCubeK (realCubeH m x y z f) = realCubeH m x y z (realCubeK f) := by
  simp [realCubeH, realCubeK_beta, realCubeK_gamma]

/-- Oriented generators of spatial rotations about the three coordinate axes. -/
def realCubePlane (a : Fin 3) (f : RealCube) : RealCube :=
  match a with
  | 0 => realCubeGamma 1 (realCubeGamma 2 f)
  | 1 => realCubeGamma 2 (realCubeGamma 0 f)
  | _ => realCubeGamma 0 (realCubeGamma 1 f)

/-- Generator of a turn with the same orientation as the continuous cubical turn. -/
def realCubeTurnGenerator (s : ℝ) (a : Fin 3) (f : RealCube) : RealCube :=
  (-s) • realCubePlane a f

/-- Unit normalization of the first two infinitesimal turns relative to the third. -/
def RealCubeRotationLaw (s : ℝ) : Prop :=
  ∀ f : RealCube, realCubeTurnGenerator s 0 (realCubeTurnGenerator s 1 f) -
    realCubeTurnGenerator s 1 (realCubeTurnGenerator s 0 f) = realCubeTurnGenerator s 2 f

theorem realCube_turn_bracket (s : ℝ) (f : RealCube) :
    realCubeTurnGenerator s 0 (realCubeTurnGenerator s 1 f) -
    realCubeTurnGenerator s 1 (realCubeTurnGenerator s 0 f) =
      realCubeTurnGenerator (2 * s ^ 2) 2 f := by
  funext c
  fin_cases c <;>
    simp [realCubeTurnGenerator, realCubePlane, realCubeGamma, realCubeSign,
      cubicalFlip, cubicalFlip0, cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1] <;>
    ring

/-- Among nonzero common scales on these planes the rotation law forces one half. -/
theorem realCube_spin_half (s : ℝ) :
    (s ≠ 0 ∧ RealCubeRotationLaw s) ↔ s = 1 / 2 := by
  constructor
  · rintro ⟨hs, h⟩
    have e := h (fun _ => 1)
    rw [realCube_turn_bracket] at e
    have h0 : 2 * s ^ 2 = s := by
      simpa [realCubeTurnGenerator, realCubePlane, realCubeGamma, realCubeSign,
        cubicalFlip, cubicalFlip0, cubicalBit0] using congrFun e 0
    have hf : s * (2 * s - 1) = 0 := by nlinarith [h0]
    linarith [(mul_eq_zero.mp hf).resolve_left hs]
  · rintro rfl
    refine ⟨by norm_num, fun f => ?_⟩
    rw [realCube_turn_bracket]
    norm_num

/-- At the derived scale each rotation generator squares to minus one quarter. -/
theorem realCube_turn_square (s : ℝ) (hs : s ≠ 0) (hlaw : RealCubeRotationLaw s)
    (a : Fin 3) (f : RealCube) :
    realCubeTurnGenerator s a (realCubeTurnGenerator s a f) = (-(1 / 4 : ℝ)) • f := by
  rw [(realCube_spin_half s).mp ⟨hs, hlaw⟩]
  funext c
  fin_cases a <;> fin_cases c <;>
    simp [realCubeTurnGenerator, realCubePlane, realCubeGamma, realCubeSign,
      cubicalFlip, cubicalFlip0, cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1] <;>
    ring

end

end LeanDirac
