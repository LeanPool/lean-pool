/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202AlgebraicModel
public import LeanPool.NoisyCubicShell.U1.CubicSelectedFaceDecoder

/-! # Open Face Geometry -/

public section

namespace C202
open Finset Filter U1.Chi U1.OpenFace
open scoped Topology
noncomputable section

/-- Every triangle vertex actually read by the decoder lies off the four edges. -/
theorem selectedFaceSite_inOpenNegativeFace {R : ℕ} (A : FaceLayout R) (q : FaceParts R)
    (p : ↥(triangleGrid A.N)) : inOpenNegativeFace R (selectedFaceSite A q p).val :=
  by
  have ⟨hi, hj⟩ := center_index_bounds (R - R / 100) R (Nat.sub_le _ _) q
  have hp := (mem_triangleGrid A.N p.val).mp p.property
  have hR := A.large
  have hN : A.N ≤ 12 * (R / 100) + 3 := A.modest
  change inOpenNegativeFace R (placedTriangleSite R (R / 100) (centerI q) (centerJ q) p.val)
  simp only [inOpenNegativeFace, placedTriangleSite]
  refine ⟨True.intro, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Read only the actual open negative face, extending it by a dummy bit elsewhere. -/
def extendFaceWord (R : ℕ) (y : OpenFaceWord R) : Word R := by
  classical exact fun p => if h : inOpenNegativeFace R p.val then y ⟨p, h⟩ else 0

/-- The center decoder on the strictly open negative face, using zero padding outside the face. -/
def openFaceDecoder {R : ℕ} (A : FaceLayout R) (y : OpenFaceWord R) : Bit :=
  faceCenterDecode A (extendFaceWord R y)

/-- Restricting to the open face before applying the decoder preserves its result. -/
theorem openFaceDecoder_readback {R : ℕ} (A : FaceLayout R) (y : Word R) :
    openFaceDecoder A (observeOpenFace R y) = faceCenterDecode A y :=
  by
  unfold openFaceDecoder faceCenterDecode
  apply Finset.sum_congr rfl
  intro q _
  have hword :
    observeFaceTriangle A q (extendFaceWord R (observeOpenFace R y)) =
      observeFaceTriangle A q y :=
    by
    funext p
    change
      extendFaceWord R (observeOpenFace R y) (selectedFaceSite A q p) =
        y (selectedFaceSite A q p)
    have h := selectedFaceSite_inOpenNegativeFace A q p
    simp only [extendFaceWord, dite_eq_left h, observeOpenFace]
  rw [hword]

end
end C202
