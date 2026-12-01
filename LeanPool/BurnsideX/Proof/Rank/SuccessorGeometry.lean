/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorGeometryIngredients

/-! # Successor-rank geometry: an explicit frontier ingredient -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Assemble successor geometry from periodic gluing, actual pointwise
coherent product witnesses and prefix triangles. Selection changes only the
new rank; the old selected family and its proved rank-one provenance persist.
The three named immediate ingredients retain their Higher placeholders. -/
theorem exists_rank_geometry_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1)) :
    ∃ next, (∀ i, i ≤ r → next i = triangles i) ∧ RankGeometryHypotheses m n (r + 1) next := by
  classical
  have hgluing := rank_periodic_gluing_succ m n hm hn hbound r hr triangles hprev hnormal
  have hpoint : ∀ A ∈ canonicalWords (m := m) n (r + 1), ∀ B ∈ canonicalWords n (r + 1),
      ∃ t : FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
          FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m),
        let (p, q, X, d₁, d₂, d₃) := t
        TriangleRealizes n (r + 1) A B p q X d₁ d₂ d₃ ∧
          (let (p₀, q₀, X₀, e₁, e₂, e₃) := triangles r A B;
            X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
              (d₁ = e₁ → d₂ = e₂ → d₃ = e₃)) := by
    intro A hA B hB
    exact exists_rank_product_triangle_succ m n hm hn hbound r hr triangles hprev hnormal
      hgluing A B hA hB
  choose t ht using hpoint
  let next : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) :=
    fun s A B => if s = r + 1 then
      if hA : A ∈ canonicalWords n (r + 1) then
        if hB : B ∈ canonicalWords n (r + 1) then t A hA B hB else triangles s A B
      else triangles s A B
    else triangles s A B
  have hprefix : ∀ i, i ≤ r → next i = triangles i := by
    intro i hi
    funext A B
    simp only [next, show i ≠ r + 1 by omega, ite_false]
  have hprevNext : ∀ i, i ≤ r → RankConstructionHypotheses m n i next := by
    intro i hi
    apply (hprev i hi).congr_upto
    intro j hj
    exact (hprefix j (hj.trans hi)).symm
  have hproducts : RankProductGeometryHypotheses m n (r + 1) next := by
    refine { toRankPeriodicGluingHypotheses := hgluing, triangle := ?_ }
    intro A hA B hB
    have hs := ht A hA B hB
    have hcurrent : next (r + 1) A B = t A hA B hB := by
      simp only [next, ite_eq_left rfl, dite_eq_left hA, dite_eq_left hB]
    have hparent : next (r + 1 - 1) A B = triangles r A B := by
      simpa only [show r + 1 - 1 = r by omega] using
        congrFun (congrFun (hprefix r le_rfl) A) B
    rw [hcurrent, hparent]
    rcases htuple : t A hA B hB with ⟨p, q, X, d₁, d₂, d₃⟩
    rw [htuple] at hs
    exact ⟨hs.1, fun _ => hs.2⟩
  have hprefixTriangle := rank_prefix_triangle_succ m n hm hn hbound r hr next hprevNext
    hnormal hproducts
  exact ⟨next, hprefix, {
    triangle := hproducts.triangle
    extend := hproducts.extend
    prefix_triangle := hprefixTriangle }⟩

end BurnsideX.Proof
