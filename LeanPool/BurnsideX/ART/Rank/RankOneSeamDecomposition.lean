/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Rank.RankOneBalancedWords

/-!
# Literal decomposition of a rank-one meeting seam

The maximal constant runs at a reduced word boundary have the same sign
whenever their generators agree. No canonicalization or selected triangle
is assumed by these word statements.
-/

@[expose] public section

namespace ART.RankOneSeamDecomposition

/-- Reversing a freely reduced word without changing signs preserves free
reduction, since the adjacency condition is symmetric. -/
theorem isReduced_reverse {ι : Type*} (L : List (ι × Bool))
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced L.reverse := by
  apply List.isChain_reverse.mpr
  exact hL.imp (fun a b h hab => (h hab.symm).symm)

/-- A nonempty reduced word has an initial constant run with different
generator at the following boundary. Its initial letter is recorded explicitly. -/
theorem exists_initial_run {ι : Type*}
    (L : List (ι × Bool)) (hL : FreeGroup.IsReduced L) (hLn : L ≠ []) :
    ∃ c : ι × Bool, ∃ k : ℕ, ∃ R : List (ι × Bool),
      0 < k ∧ L = List.replicate k c ++ R ∧
      (∀ y ∈ R.head?, y.1 ≠ c.1) ∧ L.head? = some c := by
  cases L with
  | nil => exact False.elim (hLn rfl)
  | cons c T =>
    obtain ⟨k, R, hk, hword, hnext⟩ :=
      RankOneBalancedWords.exists_head_run c.1 c.2 T hL
    exact ⟨c, k, R, hk, hword, hnext, rfl⟩

/-- The final-run counterpart, obtained by reversing the initial-run theorem. -/
theorem exists_final_run {ι : Type*}
    (L : List (ι × Bool)) (hL : FreeGroup.IsReduced L) (hLn : L ≠ []) :
    ∃ c : ι × Bool, ∃ k : ℕ, ∃ P : List (ι × Bool),
      0 < k ∧ L = P ++ List.replicate k c ∧
      (∀ y ∈ P.getLast?, y.1 ≠ c.1) ∧ L.getLast? = some c := by
  have hrev : L.reverse ≠ [] := by
    intro h
    exact hLn (List.reverse_eq_nil_iff.mp h)
  obtain ⟨c, k, R, hk, hword, hnext, hhead⟩ :=
    exists_initial_run L.reverse (isReduced_reverse L hL) hrev
  refine ⟨c, k, R.reverse, hk, ?_, ?_, ?_⟩
  · have h := congrArg List.reverse hword
    simpa only [List.reverse_reverse, List.reverse_append, List.reverse_replicate] using h
  · intro y hy
    rw [List.getLast?_reverse] at hy
    exact hnext y hy
  · simpa only [List.head?_reverse] using hhead

/-- In a freely reduced concatenation, meeting runs in the same generator
must have the same sign. The outer neighboring generators differ from it. -/
theorem exists_same_letter_seam {ι : Type*}
    (U V : List (ι × Bool)) (hred : FreeGroup.IsReduced (U ++ V))
    (hU : U ≠ []) (hV : V ≠ [])
    (hgen : ∀ a ∈ U.getLast?, ∀ b ∈ V.head?, a.1 = b.1) :
    ∃ P Q : List (ι × Bool), ∃ c : ι × Bool, ∃ u v : ℕ,
      0 < u ∧ 0 < v ∧ U = P ++ List.replicate u c ∧
      V = List.replicate v c ++ Q ∧
      (∀ x ∈ P.getLast?, x.1 ≠ c.1) ∧
      (∀ x ∈ Q.head?, c.1 ≠ x.1) := by
  obtain ⟨a, u, P, hu, hUP, hprev, hlast⟩ :=
    exists_final_run U hred.left_of_append hU
  obtain ⟨b, v, Q, hv, hVQ, hnext, hhead⟩ :=
    exists_initial_run V hred.right_of_append hV
  have hfst : a.1 = b.1 := hgen a hlast b hhead
  have hsnd : a.2 = b.2 := (List.isChain_append.mp hred).2.2 a hlast b hhead hfst
  have hab : a = b := Prod.ext hfst hsnd
  subst b
  exact ⟨P, Q, a, u, v, hu, hv, hUP, hVQ, hprev,
    fun x hx => Ne.symm (hnext x hx)⟩

/-- Individual bounded-run hypotheses bound both meeting exponents. The
decomposition keeps the exact endpoint inequalities needed for replacement. -/
theorem exists_bounded_same_letter_seam {ι : Type*}
    (U V : List (ι × Bool)) (B : ℕ) (hred : FreeGroup.IsReduced (U ++ V))
    (hU : U ≠ []) (hV : V ≠ [])
    (hgen : ∀ a ∈ U.getLast?, ∀ b ∈ V.head?, a.1 = b.1)
    (hUb : ∀ i b k, List.replicate k (i, b) <:+: U → k ≤ B)
    (hVb : ∀ i b k, List.replicate k (i, b) <:+: V → k ≤ B) :
    ∃ P Q : List (ι × Bool), ∃ c : ι × Bool, ∃ u v : ℕ,
      0 < u ∧ 0 < v ∧ U = P ++ List.replicate u c ∧
      V = List.replicate v c ++ Q ∧
      (∀ x ∈ P.getLast?, x.1 ≠ c.1) ∧
      (∀ x ∈ Q.head?, c.1 ≠ x.1) ∧ u ≤ B ∧ v ≤ B := by
  obtain ⟨P, Q, c, u, v, hu, hv, hUP, hVQ, hleft, hright⟩ :=
    exists_same_letter_seam U V hred hU hV hgen
  refine ⟨P, Q, c, u, v, hu, hv, hUP, hVQ, hleft, hright, ?_, ?_⟩
  · apply hUb c.1 c.2 u
    rw [hUP]
    exact List.infix_append_right
  · apply hVb c.1 c.2 v
    rw [hVQ]
    exact List.infix_append_left

end ART.RankOneSeamDecomposition
