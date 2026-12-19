/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayUpperBlock

/-! Relate fixed-size route tables to the verified actions on the flags of a certificate block. -/

@[expose] public section

namespace EN.Certificate.VerifiedFlagAction

variable {block : CertificateBlock} {root : TypeKey}
  {present : ∀ i : Fin block.flags.size, (decodeFlag root (block.flags[i.val]'(i.isLt))).isSome}
  {size n : ℕ} (sizeEq : block.flags.size = size)
  (actions : Fin n → VerifiedFlagAction block root present)

/-- Apply a verified action to one index of the fixed-size flag table. -/
def sizedImage (g : Fin n) (i : Fin size) : Fin size :=
  (replayFinImage (actions g).images (i.cast sizeEq.symm)).cast sizeEq

/-- Execute verified moves on two indices of the fixed-size flag table. -/
def sizedRun (moves : List (Fin n)) (i j : Fin size) : Fin size × Fin size :=
  let point := run actions moves (i.cast sizeEq.symm, j.cast sizeEq.symm)
  (point.1.cast sizeEq, point.2.cast sizeEq)

theorem sizedRun_preserves_class {k : ℕ} (classOf : Fin size → Fin k)
    (stable : ∀ g i, classOf (sizedImage sizeEq actions g i) = classOf i)
    (moves : List (Fin n)) (i : Fin size) :
    classOf (sizedRun sizeEq actions moves i i).2 = classOf i := by
  subst size
  exact run_preserves_class actions classOf stable moves i

theorem gluingEither_of_sized_cell (moves : List (Fin n)) (i j base : Fin size)
    (first : (sizedRun sizeEq actions moves i i).1 = base) (keys : List PatternKey)
    (cell : gluingEither (present := present)
      (base.cast sizeEq.symm, ((sizedRun sizeEq actions moves j j).2).cast sizeEq.symm) keys) :
    gluingEither (present := present) (i.cast sizeEq.symm, j.cast sizeEq.symm) keys := by
  subst size
  exact gluingEither_of_cell actions moves i j base first keys cell

theorem gluingEither_of_sized_row (moves : List (Fin n)) (i base : Fin size)
    (first : (sizedRun sizeEq actions moves i i).1 = base) (keys : Fin size → List PatternKey)
    (row : ∀ k, gluingEither (present := present) (base.cast sizeEq.symm, k.cast sizeEq.symm)
      (keys k)) (j : Fin size) :
    gluingEither (present := present) (i.cast sizeEq.symm, j.cast sizeEq.symm)
      (keys (sizedRun sizeEq actions moves j j).2) := by
  subst size
  exact gluingEither_of_row actions moves i base first keys row j

theorem packedFlags_eq {old new bits count : ℕ} (sizeEq : old = new)
    (data : Fin count → ℕ) (images : Fin count → Array ℕ)
    (checked : ∀ g (i : Fin new), packedImage bits (data g) i.val = (images g)[i.val]!)
    (g : Fin count) (i : Fin old) : packedImage bits (data g) i.val = (images g)[i.val]! := by
  subst new
  exact checked g i

theorem runPacked_eq_sized {bits : ℕ} (data : Fin n → ℕ) (images : Fin n → Array ℕ)
    (imagesEq : ∀ g, images g = (actions g).images)
    (packedEq : ∀ g (i : Fin size), packedImage bits (data g) i.val = (images g)[i.val]!)
    (moves : List (Fin n)) (i j : Fin size) :
    runPacked size bits data moves (i.val, j.val) =
      ((sizedRun sizeEq actions moves i j).1.val, (sizedRun sizeEq actions moves i j).2.val) := by
  subst size
  exact (runPacked_eq data images packedEq moves i j).trans
    (runNat_eq actions images imagesEq moves (i, j))

theorem runPacked_snd_eq_sized {bits : ℕ} (data : Fin n → ℕ) (images : Fin n → Array ℕ)
    (imagesEq : ∀ g, images g = (actions g).images)
    (packedEq : ∀ g (i : Fin size), packedImage bits (data g) i.val = (images g)[i.val]!)
    (moves : List (Fin n)) (i j : Fin size) :
    (runPacked size bits data moves (i.val, j.val)).2 = (sizedRun sizeEq actions moves i j).2.val :=
  congrArg Prod.snd (runPacked_eq_sized sizeEq actions data images imagesEq packedEq moves i j)

theorem runPacked_column_eq_sized {bits : ℕ} (data : Fin n → ℕ) (images : Fin n → Array ℕ)
    (imagesEq : ∀ g, images g = (actions g).images)
    (packedEq : ∀ g (i : Fin size), packedImage bits (data g) i.val = (images g)[i.val]!)
    (moves : List (Fin n)) (i j : Fin size) :
    (runPacked size bits data moves (i.val, j.val)).2 % size =
      (sizedRun sizeEq actions moves i j).2.val := by
  rw [runPacked_eq_sized sizeEq actions data images imagesEq packedEq moves i j]
  exact Nat.mod_eq_of_lt (sizedRun sizeEq actions moves i j).2.isLt

theorem matrixAtFlags_eq_of_size {old new : ℕ} {α : Type*} (sizeEq : old = new)
    (matrix : Fin new → Fin new → α) (value : ℕ → ℕ → α)
    (checked : ∀ i j, matrix i j = value i.val j.val) (i j : Fin old) :
    matrix (i.cast sizeEq) (j.cast sizeEq) = value i.val j.val := by
  subst new
  exact checked i j

theorem replayBlockTerms_cast {old new : ℕ} (sizeEq : old = new)
    (matrix : Fin new → Fin new → ℚ) (keys : Fin new → Fin new → List PatternKey) :
    replayBlockTerms (fun i j : Fin old => matrix (i.cast sizeEq) (j.cast sizeEq))
      (reflectUpperKeys fun i j => keys (i.cast sizeEq) (j.cast sizeEq)) =
        replayBlockTerms matrix (reflectUpperKeys keys) := by
  subst new
  rfl

theorem replayBlockTermsSlice_cast {old new : ℕ} (sizeEq : old = new)
    (matrix : Fin new → Fin new → ℚ) (keys : Fin new → Fin new → List PatternKey)
    (start count : ℕ) (bound : start + count ≤ new) :
    replayBlockTermsSlice (fun i j : Fin old => matrix (i.cast sizeEq) (j.cast sizeEq))
      (reflectUpperKeys fun i j => keys (i.cast sizeEq) (j.cast sizeEq))
      start count (sizeEq.symm ▸ bound) =
        replayBlockTermsSlice matrix (reflectUpperKeys keys) start count bound := by
  subst new
  rfl

end EN.Certificate.VerifiedFlagAction
