/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection

/-! # Strict suffix progress beyond a retained complement -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A later maximal occurrence of at least 47 periods must consume part of
the unchanged right tail beyond a retained complement. Its right context is
a strict suffix of that tail. This is the finite progress measure for the
left-to-right refinement, even if the intervening correction is nonempty. -/
theorem right_context_strict_suffix_after_retained_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (B : FreeGroup (Fin m)) (P X v Y S L u R L₀ v₀ R₀ : List (Fin m × Bool))
    (hword : B.toWord = P ++ X ++ v ++ Y ++ S)
    (hmax : IsMaximalRankOccurrence n r B L u R)
    (hmax₀ : IsMaximalRankOccurrence n r B L₀ v₀ R₀)
    (horder : L₀.length < L.length)
    (a b c : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (K J I : ℕ) (hv : v <+: (List.replicate K a.toWord).flatten)
    (hu : u <+: (List.replicate J b.toWord).flatten)
    (hv₀ : v₀ <+: (List.replicate I c.toWord).flatten)
    (hvlong : 16 * a.toWord.length ≤ v.length) (hulong : 47 * b.toWord.length ≤ u.length)
    (hstart : L₀.length ≤ P.length + X.length)
    (hend : P.length + X.length + v.length ≤ L₀.length + v₀.length)
    (hX : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
      ¬(List.replicate 15 d.toWord).flatten <:+: X)
    (hY : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
      ¬(List.replicate 15 d.toWord).flatten <:+: Y) :
    R <:+ S ∧ R.length < S.length := by
  have hne : ¬(L = L₀ ∧ u = v₀ ∧ R = R₀) := by
    intro heq
    have hlen := congrArg List.length heq.1
    omega
  have hgeometry := noncentral_complement_intersection_lt_thirtyone m n hm hn hbound r hr hprev
    B P X v Y S L u R L₀ v₀ R₀ hword hmax hmax₀ hne a b ha hb K J hv hu hvlong hstart hend hX hY
  have hmeet := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
    B L u R L₀ v₀ R₀ hmax hmax₀ hne b c hb hc J I hu hv₀).1
  have hstop : P.length + X.length + v.length + Y.length < L.length + u.length := by
    by_contra hnot
    omega
  have hmaxWord := ((isMaximalRankOccurrence_iff n r B L u R).mp hmax).2.1
  have htotal := congrArg List.length hword
  have htotal' := congrArg List.length hmaxWord
  simp only [List.length_append] at htotal htotal'
  have hRlen : R.length < S.length := by omega
  have hRsuf : R <:+ B.toWord := ⟨L ++ u, hmaxWord.symm⟩
  have hSsuf : S <:+ B.toWord := ⟨P ++ X ++ v ++ Y, hword.symm⟩
  exact ⟨List.suffix_of_suffix_length_le hRsuf hSsuf hRlen.le, hRlen⟩

/-- A long maximal occurrence to the left of the retained complement starts
inside the unchanged left context. It cannot lie entirely in the changed
middle, whose noncentral intersections are shorter than 31 periods. -/
theorem left_occurrence_starts_before_retained_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (B : FreeGroup (Fin m)) (P X v Y S L u R L₀ v₀ R₀ : List (Fin m × Bool))
    (hword : B.toWord = P ++ X ++ v ++ Y ++ S)
    (hmax : IsMaximalRankOccurrence n r B L u R)
    (hmax₀ : IsMaximalRankOccurrence n r B L₀ v₀ R₀)
    (horder : L.length < L₀.length)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hv : v <+: (List.replicate K a.toWord).flatten)
    (hu : u <+: (List.replicate J b.toWord).flatten)
    (hvlong : 16 * a.toWord.length ≤ v.length) (hulong : 47 * b.toWord.length ≤ u.length)
    (hstart : L₀.length ≤ P.length + X.length)
    (hend : P.length + X.length + v.length ≤ L₀.length + v₀.length)
    (hX : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
      ¬(List.replicate 15 d.toWord).flatten <:+: X)
    (hY : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
      ¬(List.replicate 15 d.toWord).flatten <:+: Y) : L.length < P.length := by
  have hne : ¬(L = L₀ ∧ u = v₀ ∧ R = R₀) := by
    intro heq
    have hlen := congrArg List.length heq.1
    omega
  have hstop : L.length + u.length < P.length + X.length + v.length := by
    by_contra hnot
    apply hne
    exact IsMaximalRankOccurrence.eq_of_contains_long_occurrence m n hm hn hbound r hprev B
      (P ++ X) v (Y ++ S) (by simpa only [List.append_assoc] using hword)
      a ha K hv hvlong L u R L₀ v₀ R₀ hmax hmax₀
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
  have hgeometry := noncentral_complement_intersection_lt_thirtyone m n hm hn hbound r hr hprev
    B P X v Y S L u R L₀ v₀ R₀ hword hmax hmax₀ hne a b ha hb K J hv hu hvlong hstart hend hX hY
  by_contra hnot
  omega

end BurnsideX.Proof
