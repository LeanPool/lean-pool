/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:223-225
- step: the tile colour (0 on J₀, i + 1 on tile i) is monotone on J = J₀ + Σ_{i<m} (H_i × ℚ).
- excerpt: aec.tex 4726 "J = J₀ + Σ_{i<m} (H_i × Q), with lexicographic order on each product."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis
  beyond the lemma's data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_col_mono {J₀ : Type u} [LinearOrder J₀] {m : ℕ} {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] : Monotone (TiledTesting.tileCol (J₀ := J₀) (H := H)) := by
  intro x y hxy
  unfold TiledTesting.tileCol
  have ex : x = toLex (ofLex x) := rfl
  have ey : y = toLex (ofLex y) := rfl
  rcases hx : ofLex x with a | p <;> rcases hy : ofLex y with b | p' <;> rw [hx] at ex <;>
    rw [hy] at ey <;> subst ex <;> subst ey
  · simp
  · simp
  · simp at hxy
  · simp only [Sum.elim_inr]
    rw [Sum.Lex.toLex_le_toLex, Sum.lex_inr_inr] at hxy
    rw [Fin.succ_le_succ_iff]
    rcases (Sigma.Lex.le_def.mp hxy) with h | ⟨h, -⟩
    · exact h.le
    · exact h.le

end
end AEC
