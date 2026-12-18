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
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:278-280
- step: a nonexceptional old fibre lies wholly in one strict cut of F: every position of F lies
  below all or above all of its positions.
- excerpt: aec.tex 4742 "Every nonexceptional old fiber lies wholly in one strict cut of F: it
  contains no point of F, no candidate support splits it, and distinct exceptional fibers are
  convex and disjoint from it."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis
  beyond the lemma's data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_exc_cut {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m →
    Type u}
    [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L)
    (p : Σ i, H i) (hp : ¬ TiledTesting.Exc e S p) (q q' : ℚ) (y : L)
    (hy : y ∈ TiledTesting.frozenSet e S) :
    y < e (TiledTesting.fib p.1 p.2 q) ↔ y < e (TiledTesting.fib p.1 p.2 q') := by
  have lt_of : ∀ (i i' : Fin m) (h : H i) (h' : H i') (q q' : ℚ),
      (i < i' ∨ ∃ hi : i = i', hi ▸ h < h') →
      TiledTesting.fib (J₀ := J₀) i h q < TiledTesting.fib i' h' q' := by
    intro i i' h h' q q' hlt
    simp only [TiledTesting.fib, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr]
    rcases hlt with hi | ⟨rfl, hh⟩
    · exact Sigma.Lex.lt_def.mpr (Or.inl hi)
    · exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inl hh)⟩)
  have sep : ∀ p p' : Σ i, H i, p ≠ p' →
      (∀ q q', TiledTesting.fib (J₀ := J₀) p.1 p.2 q < TiledTesting.fib p'.1 p'.2 q') ∨
      (∀ q q', TiledTesting.fib (J₀ := J₀) p'.1 p'.2 q' < TiledTesting.fib p.1 p.2 q) := by
    rintro ⟨i, h⟩ ⟨i', h'⟩ hne
    rcases lt_trichotomy i i' with hi | rfl | hi
    · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
    · have hh : h ≠ h' := fun e => hne (by rw [e])
      rcases lt_or_gt_of_ne hh with hh | hh
      · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
      · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
    · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
  rcases hy with hS | ⟨x, hx, rfl⟩
  · constructor
    · intro h
      by_contra h'
      exact hp ⟨q', q, y, hS, not_lt.mp h', h⟩
    · intro h
      by_contra h'
      exact hp ⟨q, q', y, hS, not_lt.mp h', h⟩
  · rw [e.lt_iff_lt, e.lt_iff_lt]
    rcases hxx : ofLex x with a | p'
    · have ex : x = toLex (Sum.inl a) := by rw [← hxx]; rfl
      subst ex
      simp [TiledTesting.fib]
    · have ex : x = toLex (Sum.inr p') := by rw [← hxx]; rfl
      subst ex
      have hfx : TiledTesting.fib (J₀ := J₀) (ofLex p').1 (ofLex (ofLex p').2).1
          (ofLex (ofLex p').2).2.down = toLex (Sum.inr p') := rfl
      have hE := hx p' rfl
      have hne : p ≠ ⟨(ofLex p').1, (ofLex (ofLex p').2).1⟩ := fun h => hp (h ▸ hE)
      rw [← hfx]
      rcases sep _ _ hne with h | h
      · exact ⟨fun h1 => absurd (h q _) (not_lt.mpr h1.le),
          fun h1 => absurd (h q' _) (not_lt.mpr h1.le)⟩
      · exact ⟨fun _ => h q' _, fun _ => h q _⟩

end
end AEC
