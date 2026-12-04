/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ClosedPrimeTernarySubform
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.Candidate25FullUpgradeTargets

/-! # Candidate 25 closed ternary subforms

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The candidate 25 closed ternary subforms index data used in the quadratic-form certificates.
-/
def candidate25ClosedTernarySubformsIndex (r : Fin 89) : Fin 848 :=
  (#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
          24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 45,
          46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 69,
          70, 72, 74, 75, 76, 80, 81, 85, 87, 89, 91, 95, 99, 107, 109, 114, 116, 118,
          119, 126, 128, 130, 139, 146, 148] :
        Array (Fin 848)).getD
    r.val 0

/-- The candidate 25 closed ternary subforms branch data used in the quadratic-form certificates.
-/
def candidate25ClosedTernarySubformsBranch (r : Fin 89) : ClosedPrimeTernarySubform :=
  (#[.regular 0, .regular 0, .regular 2, .regular 0, .regular 0, .regular 7, .regular 7,
          .regular 1, .regular 2, .regular 3, .regular 7, .regular 1, .regular 7,
          .regular 2, .regular 7, .regular 14, .regular 7, .regular 8, .regular 9,
          .regular 2, .regular 3, .regular 14, .regular 2, .regular 2, .regular 2,
          .regular 9, .ten, .regular 3, .regular 8, .regular 3, .eighteen, .regular 9,
          .regular 15, .regular 8, .regular 8, .regular 9, .ten, .eighteen, .eighteen,
          .regular 9, .regular 9, .regular 19, .regular 9, .ten, .regular 9, .regular 15,
          .eighteen, .regular 19, .regular 17, .ten, .regular 19, .regular 19,
          .regular 19, .eighteen, .regular 16, .regular 17, .regular 15, .regular 17,
          .eighteen, .regular 15, .regular 15, .eighteen, .regular 16, .regular 20,
          .eighteen, .eighteen, .eighteen, .regular 16, .eighteen, .regular 20,
          .regular 16, .regular 18, .regular 20, .regular 20, .regular 21, .regular 22,
          .regular 18, .regular 21, .regular 18, .regular 22, .regular 18, .regular 18,
          .regular 21, .regular 21, .regular 22, .regular 21, .regular 22, .regular 22,
          .regular 22] :
        Array (ClosedPrimeTernarySubform)).getD
    r.val .ten

/-- Certificate table entries 0 through 7. -/
def candidate25ClosedTernarySubformsEmbeddingRows00 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -4, -10], ![0, -2, -6], ![0, 0, -1], ![0, -1, -2]],
    ![![1, -8, 1], ![0, -12, 4], ![0, -4, 1], ![0, -3, 1]],
    ![![1, -5, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -11, 4], ![0, -3, 1], ![0, -2, 1], ![0, -2, 1]],
    ![![1, -9, 3], ![0, 1, 0], ![0, 2, -1], ![0, -2, 1]],
    ![![1, -5, 4], ![0, -1, 2], ![0, -1, 1], ![0, -1, 1]],
    ![![1, -9, 3], ![0, -5, 2], ![0, -1, 0], ![0, -2, 1]],
    ![![1, -5, -1], ![0, -2, -1], ![0, -1, 0], ![0, -1, 0]]]

/-- Certificate table entries 8 through 15. -/
def candidate25ClosedTernarySubformsEmbeddingRows01 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -5, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -4, -1], ![0, 0, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, -2, 1], ![0, -5, 4], ![0, -2, 2], ![0, -1, 1]],
    ![![1, -4, -1], ![0, -2, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -3, 2], ![0, -3, 4], ![0, -2, 2], ![0, -1, 1]],
    ![![1, -5, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -5, 4], ![0, -2, 1], ![0, -1, 1], ![0, -1, 1]],
    ![![1, 0, 3], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]]

/-- Certificate table entries 16 through 23. -/
def candidate25ClosedTernarySubformsEmbeddingRows02 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -5, 4], ![0, 0, 1], ![0, -1, 1], ![0, -1, 1]],
    ![![1, -3, -1], ![0, -2, -1], ![0, -3, 0], ![0, -1, 0]],
    ![![1, -3, -1], ![0, 1, 1], ![0, 2, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -4, -1], ![0, -1, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, 0, 4], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]],
    ![![1, -5, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]]]

/-- Certificate table entries 24 through 31. -/
def candidate25ClosedTernarySubformsEmbeddingRows03 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -5, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -2, 1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -3, -1], ![0, -3, -1], ![0, -3, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -2, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -4, -1], ![0, -3, -1], ![0, -2, 0], ![0, -1, 0]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, -3, -1], ![0, -3, 1], ![0, 0, 0], ![0, -1, 0]]]

/-- Certificate table entries 32 through 39. -/
def candidate25ClosedTernarySubformsEmbeddingRows04 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, 4], ![0, -1, 2], ![0, 0, 2], ![0, 0, 1]],
    ![![1, -4, -1], ![0, 0, 1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, -3, -1], ![0, -3, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -3, -1], ![0, -3, 1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -4, -1], ![0, 0, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, -5, 4], ![0, -1, 2], ![0, -1, 2], ![0, -1, 1]],
    ![![1, 0, 4], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]],
    ![![1, -5, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]]

/-- Certificate table entries 40 through 47. -/
def candidate25ClosedTernarySubformsEmbeddingRows05 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -5, -1], ![0, -1, 1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, 0, -5], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]],
    ![![1, -3, -1], ![0, -3, 1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -4, -1], ![0, -3, 1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, 0, 4], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 5], ![0, -1, 3], ![0, 0, 2], ![0, 0, 1]]]

/-- Certificate table entries 48 through 55. -/
def candidate25ClosedTernarySubformsEmbeddingRows06 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, -6], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]],
    ![![1, -2, -1], ![0, -2, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, 0, -5], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, 3], ![0, -1, 5], ![0, 0, 1], ![0, 0, 1]],
    ![![1, 0, 4], ![0, -1, 4], ![0, 0, 2], ![0, 0, 1]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 3], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]],
    ![![1, 0, -6], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]]

/-- Certificate table entries 56 through 63. -/
def candidate25ClosedTernarySubformsEmbeddingRows07 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, 3], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]],
    ![![1, 0, -6], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]],
    ![![1, 0, -7], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, 3], ![0, -1, 3], ![0, 0, 1], ![0, 0, 1]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 2], ![0, 0, 1]],
    ![![1, 0, 4], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]],
    ![![1, 0, 4], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]],
    ![![1, 0, 0], ![0, -1, -1], ![0, 0, -3], ![0, 0, 1]]]

/-- Certificate table entries 64 through 71. -/
def candidate25ClosedTernarySubformsEmbeddingRows08 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 1], ![0, -1, 2], ![0, 0, -1], ![0, 0, 1]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -5], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, 2], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]],
    ![![1, 0, 4], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]]

/-- Certificate table entries 72 through 79. -/
def candidate25ClosedTernarySubformsEmbeddingRows09 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, -5], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -4], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -2], ![0, -1, -1], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, -1]],
    ![![1, 0, 4], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -4], ![0, -1, -3], ![0, 0, -2], ![0, 0, -1]],
    ![![1, 0, 4], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, -1]]]

/-- Certificate table entries 80 through 87. -/
def candidate25ClosedTernarySubformsEmbeddingRows10 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, 4], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 4], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -4], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, -3], ![0, -1, -1], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, -5], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -5], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, -1]],
    ![![1, 0, -4], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]]

/-- Certificate table entries 88 through 88. -/
def candidate25ClosedTernarySubformsEmbeddingRows11 : Fin 1 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, -5], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]]

/-- The candidate 25 closed ternary subforms embedding data used in the quadratic-form certificates.
-/
def candidate25ClosedTernarySubformsEmbedding (r : Fin 89) : Matrix (Fin 4) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        candidate25ClosedTernarySubformsEmbeddingRows00
        (Fin.append
          candidate25ClosedTernarySubformsEmbeddingRows01
          candidate25ClosedTernarySubformsEmbeddingRows02))
      (Fin.append
        candidate25ClosedTernarySubformsEmbeddingRows03
        (Fin.append
          candidate25ClosedTernarySubformsEmbeddingRows04
          candidate25ClosedTernarySubformsEmbeddingRows05)))
    (Fin.append
      (Fin.append
        candidate25ClosedTernarySubformsEmbeddingRows06
        (Fin.append
          candidate25ClosedTernarySubformsEmbeddingRows07
          candidate25ClosedTernarySubformsEmbeddingRows08))
      (Fin.append
        candidate25ClosedTernarySubformsEmbeddingRows09
        (Fin.append
          candidate25ClosedTernarySubformsEmbeddingRows10
          candidate25ClosedTernarySubformsEmbeddingRows11)))) r

private def candidate25ClosedTernarySubformsCheck (r : Fin 89) : Bool :=
  matrixSubformCheck
    (candidate25FullUpgradeQuadTarget (candidate25ClosedTernarySubformsIndex r))
    (ternaryUpperMatrix
      (ternarySubformCandidateCode (candidate25ClosedTernarySubformsBranch r).index))
    (candidate25ClosedTernarySubformsEmbedding r)

private theorem candidate25ClosedTernarySubformsTile0 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 0 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile1 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 8 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile2 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 16 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile3 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 24 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile4 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 32 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile5 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 40 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile6 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 48 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile7 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 56 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile8 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 64 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile9 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 72 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile10 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 80 = true := by decide +kernel
private theorem candidate25ClosedTernarySubformsTile11 :
    finiteBoolTile candidate25ClosedTernarySubformsCheck 3 88 = true := by decide +kernel

private theorem candidate25ClosedTernarySubformsValid :
    ∀ r : Fin 89, candidate25ClosedTernarySubformsCheck r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 12) (by decide)
  intro i
  fin_cases i
  · exact candidate25ClosedTernarySubformsTile0
  · exact candidate25ClosedTernarySubformsTile1
  · exact candidate25ClosedTernarySubformsTile2
  · exact candidate25ClosedTernarySubformsTile3
  · exact candidate25ClosedTernarySubformsTile4
  · exact candidate25ClosedTernarySubformsTile5
  · exact candidate25ClosedTernarySubformsTile6
  · exact candidate25ClosedTernarySubformsTile7
  · exact candidate25ClosedTernarySubformsTile8
  · exact candidate25ClosedTernarySubformsTile9
  · exact candidate25ClosedTernarySubformsTile10
  · exact candidate25ClosedTernarySubformsTile11

theorem candidate25ClosedTernarySubforms_universal_of_comp (r : Fin 89) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate25FullUpgradeQuadTarget
            (candidate25ClosedTernarySubformsIndex r)).toQuadraticForm') :
    Universal Q :=
  (candidate25ClosedTernarySubformsBranch r).universal_of_matrix
    (candidate25ClosedTernarySubformsEmbedding r)
    (candidate25ClosedTernarySubformsValid r) hQ hc f hf

end Freely290
