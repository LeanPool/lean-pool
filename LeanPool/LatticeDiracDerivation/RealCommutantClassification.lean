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

public import LeanPool.LatticeDiracDerivation.RealCubicalQuaternion

/-!
# A cyclic corner determines every commuting map
-/

@[expose] public section

namespace LeanDirac

noncomputable section

/-- Unit impulse supported at corner j. -/
def cubeBasis (j : CubicalCorner) : RealCube := fun c => if c = j then 1 else 0

theorem cubeBasis_expand (f : RealCube) : f = ∑ j, f j • cubeBasis j := by
  funext c
  simp [Finset.sum_apply, cubeBasis]

/-- From the origin flip z, then y, then x, skipping the unwanted bits. -/
theorem cube_cyclic {F G : CubeEnd} (h : CubeCommutes F) (g : CubeCommutes G)
    (he : F (cubeBasis 0) = G (cubeBasis 0)) : F = G := by
  have step (a : Fin 3) (j l : CubicalCorner)
      (prev : F (cubeBasis j) = G (cubeBasis j))
      (edge : realCubeGamma a (cubeBasis j) = cubeBasis l) :
      F (cubeBasis l) = G (cubeBasis l) := by
    rw [← edge, h.gamma, g.gamma, prev]
  have h1 := step 2 0 1 he (by
    funext c
    fin_cases c <;>
      simp [realCubeGamma, realCubeSign, cubicalFlip, cubicalFlip2, cubeBasis,
        cubicalBit0, cubicalBit1])
  have h2 := step 1 0 2 he (by
    funext c
    fin_cases c <;>
      simp [realCubeGamma, realCubeSign, cubicalFlip, cubicalFlip1, cubeBasis, cubicalBit0])
  have h3 := step 1 1 3 h1 (by
    funext c
    fin_cases c <;>
      simp [realCubeGamma, realCubeSign, cubicalFlip, cubicalFlip1, cubeBasis, cubicalBit0])
  have h4 := step 0 0 4 he (by
    funext c
    fin_cases c <;>
      simp [realCubeGamma, realCubeSign, cubicalFlip, cubicalFlip0, cubeBasis])
  have h5 := step 0 1 5 h1 (by
    funext c
    fin_cases c <;>
      simp [realCubeGamma, realCubeSign, cubicalFlip, cubicalFlip0, cubeBasis])
  have h6 := step 0 2 6 h2 (by
    funext c
    fin_cases c <;>
      simp [realCubeGamma, realCubeSign, cubicalFlip, cubicalFlip0, cubeBasis])
  have h7 := step 0 3 7 h3 (by
    funext c
    fin_cases c <;>
      simp [realCubeGamma, realCubeSign, cubicalFlip, cubicalFlip0, cubeBasis])
  have allCorners (j : CubicalCorner) : F (cubeBasis j) = G (cubeBasis j) := by
    fin_cases j <;> assumption
  apply LinearMap.ext
  intro f
  rw [cubeBasis_expand f]
  simp only [map_sum, map_smul, allCorners]

/-- Four even coordinates of the first column, with the signed shifts undone. -/
def cubeRead (F : CubeEnd) : CubeQuat :=
  let v := F (cubeBasis 0)
  ⟨v 0, -v 6, -v 3, -v 5⟩

theorem cubeRead_act (q : CubeQuat) : cubeRead q.act = q := by
  ext <;> simp [cubeRead, CubeQuat.act_apply, cubeA_apply, realCubeK_apply, cubicalBit1,
    cubicalBit2, cubicalFlip0, cubicalFlip1, cubicalFlip2, cubeBasis]

theorem cubeAct_injective : Function.Injective CubeQuat.act :=
  Function.LeftInverse.injective cubeRead_act

theorem CubeCommutes.even {F : CubeEnd} (h : CubeCommutes F) :
    realCubeBeta (F (cubeBasis 0)) = F (cubeBasis 0) := by
  have e : realCubeBeta (cubeBasis 0) = cubeBasis 0 := by
    funext c
    fin_cases c <;> simp [realCubeBeta, cubeBasis, cubicalBit0, cubicalBit1, cubicalBit2]
  rw [← h.beta, e]

theorem CubeCommutes.reconstruct {F : CubeEnd} (h : CubeCommutes F) :
    (cubeRead F).act = F := by
  apply cube_cyclic (cubeRead F).commutes h
  funext c
  have parity := congrFun h.even c
  fin_cases c <;>
    simp [cubeRead, CubeQuat.act_apply, cubeA_apply, realCubeK_apply, realCubeBeta,
      cubicalBit0, cubicalBit1, cubicalBit2, cubicalFlip0, cubicalFlip1, cubicalFlip2,
      cubeBasis] at parity ⊢ <;> linarith

/-- Exhaustion and uniqueness, with no regularity or orthogonality assumption. -/
theorem cube_commutant_classification (F : CubeEnd) :
    CubeCommutes F ↔ ∃! q : CubeQuat, q.act = F := by
  constructor
  · intro h
    exact ⟨cubeRead F, h.reconstruct, fun _ he => cubeAct_injective (he.trans h.reconstruct.symm)⟩
  · rintro ⟨q, rfl, _⟩
    exact q.commutes

end

end LeanDirac
