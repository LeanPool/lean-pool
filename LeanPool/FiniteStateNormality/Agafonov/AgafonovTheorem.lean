/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.GamblingConverse
public import LeanPool.FiniteStateNormality.Agafonov.SelectionGambling

/-!
# Agafonov Theorem
-/

@[expose] public section

namespace Agafonov

/-- Agafonov's theorem: every infinite oblivious finite-state selection
of a normal stream is normal. All intermediate gambling facts are proved. -/
theorem agafonov : AgafonovTheorem := by
  intro b hb q M x y hx hI hy
  apply isNormal_of_no_exponential_growth hb y
  intro R _ G
  exact M.normal_selected_no_exponential_growth (by omega) hx hI hy G G.start

/-- The output stream exists uniquely, and it is normal whenever the input is normal. -/
theorem existsUnique_normal_output {b q : ℕ} (hb : 2 ≤ b)
    (M : Selector (Fin b) (Fin q)) {x : ℕ → Fin b}
    (hx : IsNormal x) (hI : M.InfiniteOutput x) :
    ∃! y : ℕ → Fin b, M.Produces x y ∧ IsNormal y := by
  obtain ⟨y, hy⟩ := hI.exists_produces
  refine ⟨y, ⟨hy, agafonov b hb q M x y hx hI hy⟩, ?_⟩
  intro z hz
  exact hz.1.unique hy hI

end Agafonov
