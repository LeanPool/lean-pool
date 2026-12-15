/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LetterMeasureFacts

/-!
# Coordinates of the random fill

The random fill keeps the prescribed selected stream on the range of a strictly
increasing selector and uses the independent fill stream away from that range.
These are the pointwise coordinate identities used in Kamae (1973), statement
(4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

noncomputable section

/-- At a selected physical coordinate, the random fill returns the prescribed
selected letter.  Strict increase makes the range preimage unique.  This is the
selected-coordinate identity in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem randomFill_at_selected
    {b : ℕ} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y z : ℕ → Fin b) (j : ℕ) :
    randomFill τ y z (τ j) = y j := by
  classical
  have hj : τ j ∈ Set.range τ := ⟨j, rfl⟩
  unfold randomFill
  rw [dite_eq_left hj]
  have hindex : Classical.choose hj = j := by
    apply hτ.injective
    exact Classical.choose_spec hj
  exact congrArg y hindex

/-- Away from the selector range, the random fill returns the independent fill
letter.  This is the unselected-coordinate identity in Kamae (1973), statement
(4.9), pp. 142–147. -/
theorem randomFill_at_unselected
    {b : ℕ} (τ : ℕ → ℕ) (y z : ℕ → Fin b) {k : ℕ}
    (hk : k ∉ Set.range τ) :
    randomFill τ y z k = z k := by
  classical
  unfold randomFill
  rw [dite_eq_right hk]

/-- Composing the random fill with a strictly increasing selector recovers the
prescribed selected stream exactly.  This is the coordinatewise preservation
identity in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem randomFill_comp
    {b : ℕ} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y z : ℕ → Fin b) :
    (fun j => randomFill τ y z (τ j)) = y := by
  funext j
  exact randomFill_at_selected τ hτ y z j

end

end Agafonov.Kamae1973
