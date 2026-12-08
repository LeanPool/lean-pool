/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockFamilyDefs
public import Mathlib.Data.Set.Card

/-!
# Factor languages for Kamae's affine-floor example

The factor language and factor complexity used in Kamae (1973), Example 2,
p. 149. A length-`n` factor is a word beginning at an arbitrary natural-number
start, with the usual one-sided infinite-sequence convention.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

/-- All length-`n` factors of a binary sequence, the language used for the
complexity estimate in Kamae (1973), Example 2, p. 149. -/
def factorLanguage (x : ℕ → Bool) (n : ℕ) : Set (Fin n → Bool) :=
  {w | ∃ i : ℕ, w = fun j : Fin n => x (i + j.val)}

/-- The number of length-`n` factors of a binary sequence, denoted `p_x(n)` in
the proof of Kamae (1973), Example 2, p. 149. -/
noncomputable def factorComplexity
    (x : ℕ → Bool) (n : ℕ) : ℕ :=
  (factorLanguage x n).ncard

/-- The factor language is finite because its words belong to the finite type
`Fin n → Bool`, as used in Kamae (1973), Example 2, p. 149. -/
theorem factorLanguage_finite
    (x : ℕ → Bool) (n : ℕ) :
    (factorLanguage x n).Finite := by
  classical
  exact Set.toFinite _

/-- Every window beginning at a natural-number start belongs to the factor
language, by its definition in Kamae (1973), Example 2, p. 149. -/
theorem window_mem_factorLanguage
    (x : ℕ → Bool) (n i : ℕ) :
    (fun j : Fin n => x (i + j.val)) ∈ factorLanguage x n := by
  exact ⟨i, rfl⟩

/-- Factor complexity is positive, including at length zero, because the window
beginning at zero supplies a factor; this is the nonempty-language fact used in
Kamae (1973), Example 2, p. 149. -/
theorem factorComplexity_pos
    (x : ℕ → Bool) (n : ℕ) :
    0 < factorComplexity x n := by
  unfold factorComplexity
  refine (Set.ncard_pos (factorLanguage_finite x n)).2 ?_
  exact ⟨(fun j : Fin n => x (0 + j.val)),
    window_mem_factorLanguage x n 0⟩

end Kamae1973
end Agafonov
