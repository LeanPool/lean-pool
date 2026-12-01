/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneCore
public import LeanPool.BurnsideX.Proof.Rank.RankOneTriangles

/-!
# Rank-one extension with proved selected-side provenance

The new selected family uses the pointwise balanced product witnesses. It
preserves rank zero, realizes all thirteen rank-one invariants, and records
the monochromatic shape of its two incoming sides. No assertion is made
about arbitrary admissible rank-one triangles.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every completed rank-zero family has a completed rank-one extension whose
selected incoming sides are either trivial or powers of one signed letter. -/
theorem exists_rankHypotheses_one_extend (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hzero : RankHypotheses m n 0 triangles) :
    ∃ next, next 0 = triangles 0 ∧
      (∀ i, i ≤ 1 → RankHypotheses m n i next) ∧
      (∀ A ∈ canonicalWords n 1, ∀ B ∈ canonicalWords n 1,
        let (_, _, _, d₁, d₂, _) := next 1 A B
        (d₁ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ, a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
        (d₂ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ, a.toWord.length = 1 ∧ d₂ = a ^ k)) := by
  classical
  have hpoint : ∀ A ∈ canonicalWords n 1, ∀ B ∈ canonicalWords n 1,
      ∃ t : FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
          FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m),
        let (p, q, X, d₁, d₂, d₃) := t
        TriangleRealizes n 1 A B p q X d₁ d₂ d₃ ∧
          (let (p₀, q₀, X₀, e₁, e₂, e₃) := triangles 0 A B;
            X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
              (d₁ = e₁ → d₂ = e₂ → d₃ = e₃)) ∧
          (d₁ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
            a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
          (d₂ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
            a.toWord.length = 1 ∧ d₂ = a ^ k) := by
    intro A hA B hB
    rcases hparent : triangles 0 A B with ⟨p₀, q₀, X, e₁, e₂, e₃⟩
    have hz := hzero.triangle_zero rfl A B
    rw [hparent] at hz
    obtain ⟨rfl, rfl, rfl⟩ := hz
    have hA₀ : A ∈ canonicalWords n 0 := by rw [canonicalWords_zero]; exact Set.mem_univ A
    have hB₀ : B ∈ canonicalWords n 0 := by rw [canonicalWords_zero]; exact Set.mem_univ B
    have hreal := (hzero.triangle A hA₀ B hB₀).1
    rw [hparent] at hreal
    obtain ⟨p, q, d₁, d₂, d₃, htri, hp, hq, hcoh, hd₁, hd₂⟩ :=
      exists_rankOne_product_triangle n hn A B hA hB p₀ q₀ X hreal
    refine ⟨(p, q, X, d₁, d₂, d₃), ?_⟩
    exact ⟨htri, ⟨rfl, hp, hq, hcoh⟩, hd₁, hd₂⟩
  choose t ht using hpoint
  let next : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) :=
    fun r A B => if r = 1 then
      if hA : A ∈ canonicalWords n 1 then
        if hB : B ∈ canonicalWords n 1 then t A hA B hB else triangles r A B
      else triangles r A B
    else triangles r A B
  have hnextzero : next 0 = triangles 0 := by
    funext A B
    simp only [next, show (0 : ℕ) ≠ 1 by omega, ite_false]
  have hzeroNext : RankHypotheses m n 0 next := by
    apply hzero.congr_upto
    intro i hi
    have hi₀ : i = 0 := by omega
    subst i
    exact hnextzero.symm
  have htriangle : ∀ A ∈ canonicalWords n 1, ∀ B ∈ canonicalWords n 1,
      let (p, q, X, d₁, d₂, d₃) := next 1 A B
      TriangleRealizes n 1 A B p q X d₁ d₂ d₃ ∧
        (let (p₀, q₀, X₀, e₁, e₂, e₃) := next 0 A B;
          X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
            (d₁ = e₁ → d₂ = e₂ → d₃ = e₃)) := by
    intro A hA B hB
    have hs := ht A hA B hB
    simpa only [next, ite_eq_left rfl, dite_eq_left hA, dite_eq_left hB,
      ite_true, dite_true, show (0 : ℕ) ≠ 1 by omega, ite_false] using And.intro hs.1 hs.2.1
  have hcore := rankCoreHypotheses_one_of_triangle m n hm hn hbound next
    hzeroNext.toRankCoreHypotheses htriangle
  have hone := rankHypotheses_one_of_core m n hm hn hbound
    hzeroNext.toRankCoreHypotheses hcore
  refine ⟨next, hnextzero, ?_, ?_⟩
  · intro i hi
    by_cases hi₀ : i = 0
    · subst i
      exact hzeroNext
    · have hi₁ : i = 1 := by omega
      subst i
      exact hone
  · intro A hA B hB
    have hs := ht A hA B hB
    simpa only [next, ite_eq_left rfl, dite_eq_left hA, dite_eq_left hB,
      ite_true, dite_true] using And.intro hs.2.2.1 hs.2.2.2

end BurnsideX.Proof
