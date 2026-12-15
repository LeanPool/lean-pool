/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneInterface
public import LeanPool.BurnsideX.ART.Word.ConstantRuns

/-!
# Rank-one gluing along a primitive period

All constant runs lie at an old end or across one repeated seam. A primitive
period missing from rank-one relators is nonconstant, so a run cannot span it.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A supplied freely reduced context expression is its literal reduced word. -/
theorem toWord_mul_pow_of_isReduced {α : Type*} [DecidableEq α]
    (L a R : FreeGroup α) (N : ℕ)
    (hred : FreeGroup.IsReduced
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord)) :
    (L * a ^ N * R).toWord =
      L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord := by
  have hmk : FreeGroup.mk
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord) = L * a ^ N * R := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk,
      FreeGroup.mk_toWord, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  rw [← hmk, FreeGroup.toWord_mk]
  exact hred.reduce_eq

/-- IH 11 at rank one. This uses literal run bounds and gluing of freely
reduced words, without any new-rank existence theorem. -/
theorem rankOne_extend {m : ℕ} (n : ℕ) (hn : Odd n)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ 1, relators n i))
    (L₁ R₁ L₂ R₂ : FreeGroup (Fin m))
    (hred₁ : FreeGroup.IsReduced
      (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord))
    (hred₂ : FreeGroup.IsReduced
      (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord))
    (hcan₁ : L₁ * a ^ 15 * R₁ ∈ canonicalWords n 1)
    (hcan₂ : L₂ * a ^ 15 * R₂ ∈ canonicalWords n 1)
    (N : ℕ) (hN : 15 ≤ N) :
    L₁ * a ^ N * R₂ ∈ canonicalWords n 1 ∧
      FreeGroup.IsReduced
        (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord) := by
  have hanon : ∀ c, ¬∀ x ∈ a.toWord, x = c := by
    intro c hall
    have hrep : a.toWord = List.replicate a.toWord.length c :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hroot : (FreeGroup.mk [c]) ^ a.toWord.length = a := by
      rw [FreeGroup.pow_mk, List.flatten_replicate_singleton, ← hrep, FreeGroup.mk_toWord]
    have halen : a.toWord.length = 1 := ha.exponent_eq_one hroot
    exact hnot (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨le_rfl,
      (mem_relators_one_iff n (a ^ n)).mpr ⟨a, halen, rfl⟩⟩⟩)
  have hred := isReduced_glue_replicate a.toWord L₁.toWord R₁.toWord L₂.toWord R₂.toWord
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) hred₁ hred₂ N hN
  refine ⟨?_, hred⟩
  apply (canonicalWords_one_iff n hn _).mpr
  intro i b k hrun
  rw [toWord_mul_pow_of_isReduced L₁ a R₂ N hred] at hrun
  have hbound₁ := (canonicalWords_one_iff n hn _).mp hcan₁
  have hbound₂ := (canonicalWords_one_iff n hn _).mp hcan₂
  rw [toWord_mul_pow_of_isReduced L₁ a R₁ 15 hred₁] at hbound₁
  rw [toWord_mul_pow_of_isReduced L₂ a R₂ 15 hred₂] at hbound₂
  have hfirst : a.toWord <+: (List.replicate 15 a.toWord).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix a.toWord (show 1 ≤ 15 by omega)
  have hleft : L₁.toWord ++ a.toWord <:+:
      L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord := by
    exact ((List.prefix_append_right_inj L₁.toWord).mpr hfirst).isInfix.trans
      List.infix_append_left
  have hmiddle : a.toWord ++ a.toWord <:+:
      L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord := by
    have hp := flatten_replicate_prefix a.toWord (show 2 ≤ 15 by omega)
    have htwo : (List.replicate 2 a.toWord).flatten = a.toWord ++ a.toWord := by
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    rw [htwo] at hp
    exact hp.isInfix.trans ⟨L₁.toWord, R₁.toWord, rfl⟩
  have hright : a.toWord ++ R₂.toWord <:+:
      L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord := by
    have hlastword : (List.replicate 15 a.toWord).flatten =
        (List.replicate 14 a.toWord).flatten ++ a.toWord := by
      rw [show 15 = 14 + 1 by rfl, List.replicate_succ', List.flatten_append,
        List.flatten_singleton]
    refine ⟨L₂.toWord ++ (List.replicate 14 a.toWord).flatten, [], ?_⟩
    rw [hlastword]
    simp only [List.append_nil, List.append_assoc]
  exact bounded_runs_periodic_context L₁.toWord a.toWord R₂.toWord (n / 2) N
    (by omega) hanon
    (fun c t ht => hbound₁ c.1 c.2 t (ht.trans hleft))
    (fun c t ht => hbound₁ c.1 c.2 t (ht.trans hmiddle))
    (fun c t ht => hbound₂ c.1 c.2 t (ht.trans hright)) (i, b) k hrun

end BurnsideX.Proof
