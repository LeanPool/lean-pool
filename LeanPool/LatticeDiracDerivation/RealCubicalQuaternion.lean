/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 6d625e07be36489b870455d68f3496227b8eb442.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.RealCubicalIncidence

/-!
# Quaternion units in the real cube
-/

@[expose] public section

namespace LeanDirac

noncomputable section

/-- Real-linear endomorphisms of the eight real corner amplitudes. -/
abbrev CubeEnd := Module.End ℝ RealCube

/-- Symmetries of the signed incidence and parity operators. -/
structure CubeCommutes (F : CubeEnd) : Prop where
  gamma : ∀ a f, F (realCubeGamma a f) = realCubeGamma a (F f)
  beta : ∀ f, F (realCubeBeta f) = realCubeBeta (F f)

theorem CubeCommutes.mode {F : CubeEnd} (h : CubeCommutes F) (m x y z : ℝ) (f : RealCube) :
    F (realCubeH m x y z f) = realCubeH m x y z (F f) := by
  simp [realCubeH, h.gamma, h.beta]

/-- Varying all four coefficients is essential for this converse. -/
theorem cubeCommutes_iff_modes (F : CubeEnd) :
    CubeCommutes F ↔ ∀ m x y z f, F (realCubeH m x y z f) = realCubeH m x y z (F f) := by
  refine ⟨fun h => h.mode, fun h => ⟨?_, ?_⟩⟩
  · intro a f
    fin_cases a
    · simpa [realCubeH] using h 0 0 0 1 f
    · simpa [realCubeH] using h 0 0 1 0 f
    · simpa [realCubeH] using h 0 1 0 0 f
  · intro f
    simpa [realCubeH] using h 1 0 0 0 f

theorem CubeCommutes.mul {F G : CubeEnd} (h : CubeCommutes F) (k : CubeCommutes G) :
    CubeCommutes (F * G) := by
  constructor
  · intro a f
    exact (congrArg F (k.gamma a f)).trans (h.gamma a (G f))
  · intro f
    exact (congrArg F (k.beta f)).trans (h.beta (G f))

/-- Flip x and y with the sign at the output y coordinate. -/
def cubeA : CubeEnd where
  toFun f c := if cubicalBit1 c = 0 then f (cubicalFlip0 (cubicalFlip1 c))
    else -f (cubicalFlip0 (cubicalFlip1 c))
  map_add' f g := by
    funext c
    by_cases h : cubicalBit1 c = 0 <;> simp [h, add_comm]
  map_smul' t f := by
    funext c
    by_cases h : cubicalBit1 c = 0 <;> simp [h]

theorem cubeA_apply (f : RealCube) (c : CubicalCorner) :
    cubeA f c = if cubicalBit1 c = 0 then f (cubicalFlip0 (cubicalFlip1 c))
      else -f (cubicalFlip0 (cubicalFlip1 c)) := rfl

theorem cubeA_commutes : CubeCommutes cubeA := by
  constructor
  · intro a f
    funext c
    fin_cases a <;> fin_cases c <;>
      simp [cubeA_apply, realCubeGamma, realCubeSign, cubicalFlip, cubicalFlip0,
        cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1]
  · intro f
    funext c
    fin_cases c <;>
      simp [cubeA_apply, realCubeBeta, cubicalBit0, cubicalBit1, cubicalBit2,
        cubicalFlip0, cubicalFlip1]

theorem cubeK_commutes : CubeCommutes realCubeK :=
  ⟨realCubeK_gamma, realCubeK_beta⟩

theorem cubeA_square (f : RealCube) : cubeA (cubeA f) = -f := by
  funext c
  fin_cases c <;> simp [cubeA_apply, cubicalBit1, cubicalFlip0, cubicalFlip1]

theorem cubeA_anticommutes_K (f : RealCube) :
    realCubeK (cubeA f) = -cubeA (realCubeK f) := by
  funext c
  fin_cases c <;>
    simp [cubeA_apply, realCubeK_apply, cubicalBit1, cubicalBit2, cubicalFlip0,
      cubicalFlip1, cubicalFlip2]

/-- Coordinates in the ordered basis (identity, A, K, AK). -/
@[ext] structure CubeQuat where
  /-- Coefficient of the identity operator. -/
  r : ℝ
  /-- Coefficient of the signed xy flip A. -/
  i : ℝ
  /-- Coefficient of the signed yz flip K. -/
  j : ℝ
  /-- Coefficient of the ordered product AK. -/
  k : ℝ

namespace CubeQuat

/-- Real-linear action of a quaternion in the ordered basis of signed cube operators. -/
def act (q : CubeQuat) : CubeEnd :=
  q.r • (1 : CubeEnd) + q.i • cubeA + q.j • realCubeK + q.k • (cubeA * realCubeK)

theorem act_apply (q : CubeQuat) (f : RealCube) :
    q.act f = q.r • f + q.i • cubeA f + q.j • realCubeK f +
      q.k • cubeA (realCubeK f) := rfl

theorem commutes (q : CubeQuat) : CubeCommutes q.act := by
  constructor
  · intro a f
    rw [act_apply, act_apply, cubeA_commutes.gamma, realCubeK_gamma, cubeA_commutes.gamma]
    funext c
    simp [realCubeGamma]
    ring
  · intro f
    rw [act_apply, act_apply, cubeA_commutes.beta, realCubeK_beta, cubeA_commutes.beta]
    funext c
    simp only [realCubeBeta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split <;> ring

end CubeQuat

end

end LeanDirac
