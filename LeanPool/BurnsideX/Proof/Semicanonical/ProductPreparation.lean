/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationStep

/-! # General semicanonical product preparation

The auxiliary group and the later canonical product construction use this
same selected seam history. This result depends only on preceding Core laws.
It supplies neither current canonical normalization nor a group operation.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher, the actual shrinking seam construction of the paper's mu-prime
semicanonical lemma. Its range includes the auxiliary 92 band. The output
has band kappa+46; auxiliary class laws must justify their subsequent
refinement separately rather than assume closure in a smaller band. -/
theorem exists_semicanonical_product_preparation_of_bounds (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : (n : ℚ) / 2 + 15 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 89)
    (A B p₀ q₀ X e₁ e₂ e₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hselected : triangles (s - 1) A B = (p₀, q₀, X, e₁, e₂, e₃)) :
    ∃ C L Q R U V : FreeGroup (Fin m),
      RankPreparedProductHypotheses m n s κ A B p₀ q₀ X C L Q R U V := by
  classical
  have hreal : TriangleRealizes n (s - 1) A B p₀ q₀ X e₁ e₂ e₃ := by
    have h := ((hprev (s - 1) le_rfl).triangle A hA B hB).1
    simpa only [hselected] using h
  have hinit := rank_product_preparation_initial_state (by omega : 0 < n)
    (by omega : 0 < s) (hprev (s - 1) le_rfl) κ A B p₀ q₀ X e₁ e₂ e₃ hreal
  let advance := fun (C L Q R U V : FreeGroup (Fin m))
      (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C L Q R U V)
      (hlarge : HasLargeRankPower n s (κ + 46) C) =>
    exists_rank_product_preparation_step m n hm hn hbound s hs hprev κ hmin hmax
      A B p₀ q₀ X C L Q R U V hA hB hsmallA hsmallB hstate hlarge
  obtain ⟨C, L, Q, R, U, V, hfinal, hsmall,
    N, H, P, M, S, hH₀, hP₀, _, hS₀, hH, hP, hM, hS, hstates, hlarge, hsteps⟩ :=
    exists_terminal_rank_product_preparation κ A B p₀ q₀ X advance
      (rankCanonicalForm n (s - 1) (A * B)) p₀ e₃ q₀ e₁ e₂ hinit
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hlong : κ + 46 ≤ (n : ℚ) - 46 := by linarith only [hnQ, hmax]
  have htrace : ∀ k, k ≤ N → Relation.ReflTransGen (IsRankTurnAtLeast n s (κ + 46))
      (H 0) (H k) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      have hturn := (hsteps k (by omega)).measured
      have hthreshold : κ + 46 ≤ (if k + 1 < N then (n : ℚ) - 46 else κ + 46) := by
        split
        · exact hlong
        · exact le_rfl
      exact (ih (by omega)).tail (hturn.mono_threshold hthreshold)
  refine ⟨C, L, Q, R, U, V, {
    old_triangle := hfinal.old_triangle
    canonical := hfinal.canonical
    bounded := hsmall
    coset := hfinal.coset
    word := hfinal.word
    left := hfinal.left
    right := hfinal.right
    reduced := hfinal.reduced
    retained_prefix := hfinal.retained_prefix
    suffix := hfinal.suffix
    middle := hfinal.middle
    trace := ?_
    aligned := hfinal.aligned
    selected_run := ?_ }⟩
  · simpa only [hH₀, hH] using htrace N le_rfl
  · refine ⟨N, H, P, M, S, hH₀, hP₀, hS₀, hH, hP, hM, hS, ?_, ?_, hsteps⟩
    · intro k hk
      obtain ⟨Uₖ, Vₖ, hstate⟩ := hstates k hk
      exact ⟨hstate.canonical, hstate.word, hstate.retained_prefix, hstate.suffix, hstate.middle⟩
    · intro k hk
      obtain ⟨Uₖ, Vₖ, hstate⟩ := hstates k (by omega)
      exact hstate.nonterminal_middle (hlarge k hk)

end BurnsideX.Proof
