/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeFragments

/-!
# Periodic material retained by an earlier-rank triangle

These estimates keep the occurrence's period explicit. A triangle side cannot
consume fifteen periods of a new-rank relator, even at a shifted phase.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If the left uncancelled input ends in at least fifteen new-rank periods,
an earlier-rank triangle preserves its outside context and removes strictly
less than fifteen periods from that end. -/
theorem periodic_suffix_retained_by_triangle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a p d₁ d₂ d₃ : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (htri : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (L w : List (Fin m × Bool)) (K : ℕ)
    (hperiod : w <:+: (List.replicate K a.toWord).flatten)
    (hlong : 15 * a.toWord.length ≤ w.length)
    (hleft : p.toWord ++ d₁.toWord = L ++ w) :
    ∃ w₀ : List (Fin m × Bool), p.toWord = L ++ w₀ ∧
      w = w₀ ++ d₁.toWord ∧ w.length < w₀.length + 15 * a.toWord.length := by
  rcases List.append_eq_append_iff.mp hleft with
    ⟨v, _, hd⟩ | ⟨w₀, hp, hw⟩
  · have hwsub : w <:+: d₁.toWord := ⟨v, [], by simpa using hd.symm⟩
    have hshort := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound r hr hprev a d₁ ha 15 K htri.free.1 w hwsub hperiod
    omega
  · have hdsub : d₁.toWord <:+: w := ⟨w₀, [], by simpa using hw.symm⟩
    have hshort := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound r hr hprev a d₁ ha 15 K htri.free.1 d₁.toWord
      ⟨[], [], by simp only [List.nil_append, List.append_nil]⟩ (hdsub.trans hperiod)
    refine ⟨w₀, hp, hw, ?_⟩
    rw [hw, List.length_append]
    omega

/-- The right-hand version: a triangle cannot consume the outside suffix
after a long new-rank fractional prefix. -/
theorem periodic_prefix_retained_by_triangle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a q d₁ d₂ d₃ : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (htri : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (w R : List (Fin m × Bool)) (K : ℕ)
    (hperiod : w <:+: (List.replicate K a.toWord).flatten)
    (hlong : 15 * a.toWord.length ≤ w.length)
    (hright : d₂.toWord ++ q.toWord = w ++ R) :
    ∃ w₀ : List (Fin m × Bool), q.toWord = w₀ ++ R ∧
      w = d₂.toWord ++ w₀ ∧ w.length < w₀.length + 15 * a.toWord.length := by
  rcases List.append_eq_append_iff.mp hright with
    ⟨w₀, hw, hq⟩ | ⟨v, hd, _⟩
  · have hdsub : d₂.toWord <:+: w := ⟨[], w₀, by simpa using hw.symm⟩
    have hshort := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound r hr hprev a d₂ ha 15 K htri.free.2.1 d₂.toWord
      ⟨[], [], by simp only [List.nil_append, List.append_nil]⟩ (hdsub.trans hperiod)
    refine ⟨w₀, hq, hw, ?_⟩
    rw [hw, List.length_append]
    omega
  · have hwsub : w <:+: d₂.toWord := ⟨[], v, by simpa using hd.symm⟩
    have hshort := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound r hr hprev a d₂ ha 15 K htri.free.2.1 w hwsub hperiod
    omega

end BurnsideX.Proof
