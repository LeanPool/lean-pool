/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ClosedPrimeTernarySubform
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.Candidate23FullUpgradeTargets

/-! # Candidate 23 closed ternary subforms

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

/-- The candidate 23 closed ternary subforms index data used in the quadratic-form certificates.
-/
def candidate23ClosedTernarySubformsIndex (r : Fin 93) : Fin 963 :=
  (#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
          24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45,
          46, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 71,
          72, 73, 76, 77, 78, 79, 80, 81, 82, 85, 86, 91, 93, 94, 99, 103, 104, 115, 117,
          123, 125, 126, 127, 134, 136, 139, 149, 154, 157] :
        Array (Fin 963)).getD
    r.val 0

/-- The candidate 23 closed ternary subforms branch data used in the quadratic-form certificates.
-/
def candidate23ClosedTernarySubformsBranch (r : Fin 93) : ClosedPrimeTernarySubform :=
  (#[.regular 1, .regular 0, .regular 2, .regular 2, .regular 1, .regular 0, .regular 7,
          .regular 1, .regular 2, .regular 2, .regular 7, .regular 8, .regular 1,
          .regular 14, .regular 7, .regular 2, .regular 7, .regular 7, .regular 2,
          .regular 14, .regular 17, .regular 9, .regular 3, .regular 14, .regular 2,
          .regular 2, .regular 8, .regular 2, .regular 3, .regular 9, .regular 17,
          .regular 3, .regular 8, .regular 9, .ten, .regular 19, .regular 8, .regular 9,
          .regular 19, .regular 17, .regular 9, .regular 15, .regular 18, .ten,
          .regular 9, .regular 9, .regular 9, .ten, .eighteen, .regular 17, .regular 19,
          .regular 19, .regular 15, .regular 18, .regular 17, .eighteen, .regular 20,
          .regular 17, .regular 15, .eighteen, .regular 16, .regular 15, .eighteen,
          .regular 18, .regular 20, .eighteen, .regular 16, .eighteen, .regular 21,
          .eighteen, .eighteen, .regular 22, .regular 16, .regular 20, .regular 16,
          .regular 20, .regular 18, .regular 20, .regular 21, .regular 22, .regular 18,
          .regular 21, .regular 18, .regular 18, .regular 22, .regular 18, .regular 21,
          .regular 21, .regular 22, .regular 21, .regular 22, .regular 22, .regular 22] :
        Array (ClosedPrimeTernarySubform)).getD
    r.val .ten

/-- Certificate table entries 0 through 7. -/
def candidate23ClosedTernarySubformsEmbeddingRows00 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -2, -1], ![0, -2, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, -11, 4], ![0, -1, 0], ![0, 0, 0], ![0, -2, 1]],
    ![![1, -10, -1], ![0, 0, -1], ![0, 1, 0], ![0, -2, 0]],
    ![![1, -12, -1], ![0, 0, -1], ![0, -1, 0], ![0, -2, 0]],
    ![![1, -6, -6], ![0, -2, -1], ![0, -1, 0], ![0, -1, -1]],
    ![![1, -11, 4], ![0, -1, 0], ![0, 0, 0], ![0, -2, 1]],
    ![![1, -5, 4], ![0, -1, 0], ![0, 0, 0], ![0, -1, 1]],
    ![![1, -6, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]]

/-- Certificate table entries 8 through 15. -/
def candidate23ClosedTernarySubformsEmbeddingRows01 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -3, -1], ![0, -3, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -6, -6], ![0, -2, -2], ![0, -2, -1], ![0, -1, -1]],
    ![![1, -5, 4], ![0, -1, 0], ![0, 0, 0], ![0, -1, 1]],
    ![![1, -4, -1], ![0, -2, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -4, -1], ![0, 0, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, 0, 4], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![1, -5, 4], ![0, -1, 0], ![0, 0, 0], ![0, -1, 1]],
    ![![1, -5, -1], ![0, -3, 1], ![0, -1, 0], ![0, -1, 0]]]

/-- Certificate table entries 16 through 23. -/
def candidate23ClosedTernarySubformsEmbeddingRows02 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -5, 4], ![0, -1, 0], ![0, 0, 0], ![0, -1, 1]],
    ![![1, -5, 4], ![0, -1, 0], ![0, 0, 0], ![0, -1, 1]],
    ![![1, -3, -1], ![0, -3, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, 0, 4], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![1, -5, -2], ![0, -2, 0], ![0, 0, -1], ![0, -1, 0]],
    ![![1, -6, -1], ![0, -1, -1], ![0, -2, 0], ![0, -1, 0]],
    ![![1, -4, -1], ![0, -1, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, 0, 4], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]]

/-- Certificate table entries 24 through 31. -/
def candidate23ClosedTernarySubformsEmbeddingRows03 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -6, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -6, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -3, -1], ![0, -3, -1], ![0, 0, 0], ![0, -1, 0]],
    ![![1, -4, -1], ![0, 0, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, 0, -6], ![0, -1, -2], ![0, 0, -2], ![0, 0, -1]],
    ![![1, -6, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]]

/-- Certificate table entries 32 through 39. -/
def candidate23ClosedTernarySubformsEmbeddingRows04 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -2, -1], ![0, -2, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -2, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -2, -1], ![0, -2, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, 0, 5], ![0, -1, 4], ![0, 0, 1], ![0, 0, 1]],
    ![![1, -3, -1], ![0, -1, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, -1, -1], ![0, -1, -1], ![0, 2, 0], ![0, -1, 0]],
    ![![1, 0, 2], ![0, -1, 2], ![0, 0, -2], ![0, 0, 1]],
    ![![1, 0, -5], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]]

/-- Certificate table entries 40 through 47. -/
def candidate23ClosedTernarySubformsEmbeddingRows05 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, -3, -1], ![0, -3, -1], ![0, -2, 0], ![0, -1, 0]],
    ![![1, 0, 2], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]],
    ![![1, -5, 0], ![0, -1, 0], ![0, 0, 1], ![0, -1, 0]],
    ![![1, -3, -1], ![0, -1, -1], ![0, 1, 0], ![0, -1, 0]],
    ![![1, -3, -1], ![0, -3, -1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -2, 1], ![0, -1, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -1, -1], ![0, -2, 0], ![0, -1, 0]],
    ![![1, -5, -1], ![0, -2, -1], ![0, -1, 0], ![0, -1, 0]]]

/-- Certificate table entries 48 through 55. -/
def candidate23ClosedTernarySubformsEmbeddingRows06 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, -7], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -6], ![0, -1, 0], ![0, 0, -2], ![0, 0, -1]],
    ![![1, 0, -5], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -5], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]],
    ![![1, 0, 1], ![0, -1, 3], ![0, 0, -1], ![0, 0, 1]],
    ![![1, -6, 0], ![0, -1, 0], ![0, -1, 1], ![0, -1, 0]],
    ![![1, 0, -7], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -1], ![0, -1, 0], ![0, 0, -2], ![0, 0, 1]]]

/-- Certificate table entries 56 through 63. -/
def candidate23ClosedTernarySubformsEmbeddingRows07 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, -4], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, 3], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]],
    ![![1, 0, 2], ![0, -1, 2], ![0, 0, -1], ![0, 0, 1]],
    ![![1, 0, -7], ![0, -1, -2], ![0, 0, -2], ![0, 0, -1]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 4], ![0, -1, 2], ![0, 0, 2], ![0, 0, 1]],
    ![![1, 0, -7], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, 3], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]]

/-- Certificate table entries 64 through 71. -/
def candidate23ClosedTernarySubformsEmbeddingRows08 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, -2], ![0, -1, 1], ![0, 0, -3], ![0, 0, 1]],
    ![![1, 0, -1], ![0, -1, 2], ![0, 0, -2], ![0, 0, 1]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 4], ![0, -1, 2], ![0, 0, 2], ![0, 0, 1]],
    ![![1, 0, -6], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -1], ![0, -1, 4], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 4], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]],
    ![![1, 0, -4], ![0, -1, -1], ![0, 0, 1], ![0, 0, -1]]]

/-- Certificate table entries 72 through 79. -/
def candidate23ClosedTernarySubformsEmbeddingRows09 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -6], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, 3], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -4], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, 4], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -4], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -5], ![0, -1, -1], ![0, 0, -3], ![0, 0, -1]],
    ![![1, 0, -6], ![0, -1, -2], ![0, 0, -2], ![0, 0, -1]]]

/-- Certificate table entries 80 through 87. -/
def candidate23ClosedTernarySubformsEmbeddingRows10 : Fin 8 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, 4], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -4], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, 4], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 4], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -6], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, 4], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, -6], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -2], ![0, -1, -2], ![0, 0, 1], ![0, 0, -1]]]

/-- Certificate table entries 88 through 92. -/
def candidate23ClosedTernarySubformsEmbeddingRows11 : Fin 5 → (Matrix (Fin 4) (Fin 3) ℤ) :=
  ![![![1, 0, -4], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, -3], ![0, -1, -1], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, -4], ![0, -1, -3], ![0, 0, -1], ![0, 0, -1]],
    ![![1, 0, -4], ![0, -1, -2], ![0, 0, -2], ![0, 0, -1]],
    ![![1, 0, -5], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]]

/-- The candidate 23 closed ternary subforms embedding data used in the quadratic-form certificates.
-/
def candidate23ClosedTernarySubformsEmbedding (r : Fin 93) : Matrix (Fin 4) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        candidate23ClosedTernarySubformsEmbeddingRows00
        (Fin.append
          candidate23ClosedTernarySubformsEmbeddingRows01
          candidate23ClosedTernarySubformsEmbeddingRows02))
      (Fin.append
        candidate23ClosedTernarySubformsEmbeddingRows03
        (Fin.append
          candidate23ClosedTernarySubformsEmbeddingRows04
          candidate23ClosedTernarySubformsEmbeddingRows05)))
    (Fin.append
      (Fin.append
        candidate23ClosedTernarySubformsEmbeddingRows06
        (Fin.append
          candidate23ClosedTernarySubformsEmbeddingRows07
          candidate23ClosedTernarySubformsEmbeddingRows08))
      (Fin.append
        candidate23ClosedTernarySubformsEmbeddingRows09
        (Fin.append
          candidate23ClosedTernarySubformsEmbeddingRows10
          candidate23ClosedTernarySubformsEmbeddingRows11)))) r

private def candidate23ClosedTernarySubformsCheck (r : Fin 93) : Bool :=
  matrixSubformCheck
    (candidate23FullUpgradeQuadTarget (candidate23ClosedTernarySubformsIndex r))
    (ternaryUpperMatrix
      (ternarySubformCandidateCode (candidate23ClosedTernarySubformsBranch r).index))
    (candidate23ClosedTernarySubformsEmbedding r)

private theorem candidate23ClosedTernarySubformsTile0 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 0 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile1 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 8 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile2 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 16 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile3 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 24 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile4 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 32 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile5 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 40 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile6 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 48 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile7 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 56 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile8 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 64 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile9 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 72 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile10 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 80 = true := by decide +kernel
private theorem candidate23ClosedTernarySubformsTile11 :
    finiteBoolTile candidate23ClosedTernarySubformsCheck 3 88 = true := by decide +kernel

private theorem candidate23ClosedTernarySubformsValid :
    ∀ r : Fin 93, candidate23ClosedTernarySubformsCheck r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 12) (by decide)
  intro i
  fin_cases i
  · exact candidate23ClosedTernarySubformsTile0
  · exact candidate23ClosedTernarySubformsTile1
  · exact candidate23ClosedTernarySubformsTile2
  · exact candidate23ClosedTernarySubformsTile3
  · exact candidate23ClosedTernarySubformsTile4
  · exact candidate23ClosedTernarySubformsTile5
  · exact candidate23ClosedTernarySubformsTile6
  · exact candidate23ClosedTernarySubformsTile7
  · exact candidate23ClosedTernarySubformsTile8
  · exact candidate23ClosedTernarySubformsTile9
  · exact candidate23ClosedTernarySubformsTile10
  · exact candidate23ClosedTernarySubformsTile11

theorem candidate23ClosedTernarySubforms_universal_of_comp (r : Fin 93) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate23FullUpgradeQuadTarget
            (candidate23ClosedTernarySubformsIndex r)).toQuadraticForm') :
    Universal Q :=
  (candidate23ClosedTernarySubformsBranch r).universal_of_matrix
    (candidate23ClosedTernarySubformsEmbedding r)
    (candidate23ClosedTernarySubformsValid r) hQ hc f hf

end Freely290
