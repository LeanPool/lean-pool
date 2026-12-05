/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109ControlledOrigin
public import Mathlib.Data.Fin.Embedding

/-! Ordered path coordinates for one actual subdivision. The marked old
edge can be carried on either half, and up to two marks can always be
carried backward to the two-edge seed. -/

@[expose] public section

open C109IsolatedIncidence C109CycleReduction

namespace C109MarkPositions

variable {n : ℕ}

/-- The extra hidden vertex is inserted between the old edge endpoints. -/
def middle (i : Path n) : Vertex (n + 1) := i.castSucc.succ

/-- Order-preserving embedding of old vertices that skips the new midpoint. -/
def oldVertex (i : Path n) : Vertex n ↪ Vertex (n + 1) := Fin.succAboveEmb (middle i)

/-- If the old control is carried on the right half, the new left half is the skipped edge. -/
def carryRight (i : Path n) : Path n ↪ Path (n + 1) := Fin.succAboveEmb i.castSucc

/-- If it is carried on the left half, the new right half is skipped. -/
def carryLeft (i : Path n) : Path n ↪ Path (n + 1) := Fin.succAboveEmb i.succ

private theorem skipped_val {m : ℕ} (k : Fin (m + 1)) (j : Fin m) :
    (k.succAbove j).val = if j.val < k.val then j.val else j.val + 1 := by
  by_cases h : j.val < k.val <;>
    simp [Fin.succAbove, Fin.lt_def, h]

theorem oldVertex_zero (i : Path n) : oldVertex i 0 = 0 := by
  apply Fin.ext
  change ((middle i).succAbove 0).val = 0
  rw [skipped_val]
  simp [middle]

theorem oldVertex_last (i : Path n) :
    oldVertex i (Fin.last (n + 2)) = Fin.last (n + 3) := by
  apply Fin.ext
  change ((middle i).succAbove (Fin.last (n + 2))).val = n + 3
  rw [skipped_val]
  have h := i.isLt
  simp [middle]

theorem right_tail (i j : Path n) (hne : j ≠ i) :
    (carryRight i j).castSucc = oldVertex i j.castSucc := by
  apply Fin.ext
  change (i.castSucc.succAbove j).val = ((middle i).succAbove j.castSucc).val
  rw [skipped_val,skipped_val]
  simp only [Fin.val_castSucc, middle, Fin.val_succ]
  have h := Fin.val_ne_iff.mpr hne
  by_cases hlt : j.val < i.val
  · have h' : j.val < i.val + 1 := by omega
    simp [hlt,h']
  · have h' : ¬ j.val < i.val + 1 := by omega
    simp [hlt,h']

theorem right_head (i j : Path n) :
    (carryRight i j).succ = oldVertex i j.succ := by
  apply Fin.ext
  change (i.castSucc.succAbove j).val + 1 = ((middle i).succAbove j.succ).val
  rw [skipped_val,skipped_val]
  simp only [Fin.val_castSucc, middle, Fin.val_succ]
  by_cases hl : j < i <;> simp [hl]

theorem right_new_tail (i : Path n) : i.castSucc.castSucc = oldVertex i i.castSucc := by
  apply Fin.ext
  change i.val = ((middle i).succAbove i.castSucc).val
  rw [skipped_val]
  simp [middle]

theorem right_old_tail (i : Path n) : (carryRight i i).castSucc = middle i := by
  apply Fin.ext
  change (i.castSucc.succAbove i).val = i.val + 1
  rw [skipped_val]
  simp

theorem left_tail (i j : Path n) :
    (carryLeft i j).castSucc = oldVertex i j.castSucc := by
  apply Fin.ext
  change (i.succ.succAbove j).val = ((middle i).succAbove j.castSucc).val
  rw [skipped_val,skipped_val]
  rfl

theorem left_head (i j : Path n) (hne : j ≠ i) :
    (carryLeft i j).succ = oldVertex i j.succ := by
  apply Fin.ext
  change (i.succ.succAbove j).val + 1 = ((middle i).succAbove j.succ).val
  rw [skipped_val,skipped_val]
  simp only [Fin.val_castSucc, middle, Fin.val_succ]
  have h := Fin.val_ne_iff.mpr hne
  by_cases hlt : j.val < i.val
  · have h' : j.val < i.val + 1 := by omega
    simp [hlt,h']
  · have h' : ¬ j.val < i.val + 1 := by omega
    simp [hlt,h']

theorem left_old_head (i : Path n) : (carryLeft i i).succ = middle i := by
  apply Fin.ext
  change (i.succ.succAbove i).val + 1 = i.val + 1
  rw [skipped_val]
  simp

theorem left_new_head (i : Path n) : i.succ.succ = oldVertex i i.succ := by
  apply Fin.ext
  change i.val + 2 = ((middle i).succAbove i.succ).val
  rw [skipped_val]
  simp [middle]

/-- Every new path with at least three edges has a deletable unmarked half.
All marks remain in the image of one of the two ordered embeddings. -/
theorem retain_marks (Q : Finset (Path (n + 1))) (hQ : Q.card ≤ 2) :
    ∃ (i : Path n) (s : Path n ↪ Path (n + 1)),
      (s = carryLeft i ∨ s = carryRight i) ∧ ∀ j ∈ Q, j ∈ Set.range s := by
  have hu : ∃ e : Path (n + 1), e ∉ Q := by
    by_contra he
    push Not at he
    have hh : (Finset.univ : Finset (Path (n + 1))) ⊆ Q := fun e _ ↦ he e
    have hh' := Finset.card_le_card hh
    simp at hh'
    omega
  obtain ⟨e,he⟩ := hu
  rcases Fin.eq_zero_or_eq_succ e with he0 | ⟨i,hi⟩
  · subst e
    refine ⟨0,carryRight 0,Or.inr rfl,?_⟩
    intro j hj
    change ∃ z : Path n, (0 : Path (n + 1)).succAbove z = j
    exact Fin.exists_succAbove_eq_iff.mpr (fun hh ↦ he (hh ▸ hj))
  · subst e
    refine ⟨i,carryLeft i,Or.inl rfl,?_⟩
    intro j hj
    apply Fin.exists_succAbove_eq_iff.mpr
    intro hh
    exact he (hh ▸ hj)

end C109MarkPositions

end
