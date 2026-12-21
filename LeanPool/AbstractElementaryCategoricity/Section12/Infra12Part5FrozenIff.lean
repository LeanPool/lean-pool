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
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:258
- step: an old position lies in F exactly when it lies in J₀ or in an exceptional fibre (a fibre
  containing a position of S is exceptional).
- excerpt: aec.tex 4738 "Call an old fiber exceptional if it contains a position of T"; 4740
  "Freeze the entire initial order J₀, every rational position of every exceptional fiber, and all
  positions of T."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis
  beyond the lemma's data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_frozen_iff {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ}
    {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L)
    (x : TiledOrder J₀ H) : e x ∈ TiledTesting.frozenSet e S ↔ TiledTesting.InFrozen e S x := by
  have fib_lt : ∀ (i : Fin m) (h : H i) (q q' : ℚ), q < q' →
      TiledTesting.fib (J₀ := J₀) i h q < TiledTesting.fib i h q' := by
    intro i h q q' hq
    simp only [TiledTesting.fib, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr]
    exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr
      (Or.inr ⟨rfl, (show (ULift.up.{u} q : ULift.{u} ℚ) < ULift.up q' from hq)⟩)⟩)
  constructor
  · rintro (hS | ⟨y, hy, hxy⟩)
    · intro p hp
      have ex : x = toLex (Sum.inr p) := by rw [← hp]; rfl
      subst ex
      have hfx : TiledTesting.fib (J₀ := J₀) (ofLex p).1 (ofLex (ofLex p).2).1
          (ofLex (ofLex p).2).2.down = toLex (Sum.inr p) := rfl
      refine ⟨(ofLex (ofLex p).2).2.down, (ofLex (ofLex p).2).2.down + 1, _, hS, ?_, ?_⟩
      · exact le_of_eq (congrArg e hfx)
      · rw [← hfx]
        exact e.lt_iff_lt.mpr (fib_lt _ _ _ _ (lt_add_one _))
    · rw [e.injective hxy] at hy
      exact hy
  · intro h
    exact Or.inr ⟨x, h, rfl⟩

end
end AEC
