/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneInterface
public import LeanPool.BurnsideX.ART.Word.Inverse

/-!
# Rank-one inversion and prefix witnesses

Bounded runs are inherited by subwords and preserved by inverse reversal.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Literal subwords of rank-one canonical words remain canonical. -/
theorem canonicalWords_one_subword {m : ℕ} (n : ℕ) (hn : Odd n)
    (A b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n 1)
    (hsub : b.toWord <:+: A.toWord) : b ∈ canonicalWords n 1 := by
  apply (canonicalWords_one_iff n hn b).mpr
  intro i c k hrun
  exact (canonicalWords_one_iff n hn A).mp hA i c k (hrun.trans hsub)

/-- Inverting a bounded-run word preserves the same run bound. -/
theorem canonicalWords_one_inv {m : ℕ} (n : ℕ) (hn : Odd n)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n 1) :
    A⁻¹ ∈ canonicalWords n 1 := by
  apply (canonicalWords_one_iff n hn A⁻¹).mpr
  intro i b k hrun
  have hinv := invRev_isInfix hrun
  rw [FreeGroup.toWord_inv, FreeGroup.invRev_invRev] at hinv
  simp only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate] at hinv
  exact (canonicalWords_one_iff n hn A).mp hA i (!b) k hinv

/-- IH 7 at rank one follows from uniqueness in the quotient and inversion
of bounded-run representatives. -/
theorem rankOne_inv {m : ℕ} (n : ℕ) (hn : Odd n) (x : FreeGroup (Fin m)) :
    rankCanonicalForm n 1 x⁻¹ = (rankCanonicalForm n 1 x)⁻¹ := by
  have hspec := rankCanonicalForm_one_spec n hn
    (RankOneRepresentatives.existsUnique_balanced_representative m n hn) x
  have hcan : rankCanonicalForm n 1 x ∈ canonicalWords n 1 :=
    (canonicalWords_one_iff n hn _).mpr hspec.1
  have hcaninv := canonicalWords_one_inv n hn _ hcan
  have hq : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) x⁻¹ =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i))
        (rankCanonicalForm n 1 x)⁻¹ := by
    rw [map_inv, map_inv, hspec.2]
  have heq := (rankOne_classify n hn x⁻¹ (rankCanonicalForm n 1 x)⁻¹).mpr hq
  rwa [rankOne_fixed n hn _ hcaninv] at heq

/-- IH 12 at rank one has trivial correcting sides: a prefix of a balanced
word is balanced and hence already fixed. -/
theorem rankOne_prefix_triangle {m : ℕ} (n : ℕ) (hn : Odd n)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n 1)
    (a : FreeGroup (Fin m)) (hprefix : a.toWord <+: A.toWord) :
    ∃ p d₁ d₃ : FreeGroup (Fin m), IsCanonicalTriangle n 1 d₁ 1 d₃ ∧
      a.toWord = p.toWord ++ d₁.toWord ∧
      (rankCanonicalForm n 1 a).toWord = p.toWord ++ d₃.toWord := by
  have hacan := canonicalWords_one_subword n hn A a hA hprefix.isInfix
  have hfree := isPowerFreeModulo_one (m := m) n 1 15 (by omega)
  refine ⟨a, 1, 1, (isCanonicalTriangle_iff n 1 1 1 1).mpr
    ⟨hfree, hfree, hfree, ?_⟩, ?_, ?_⟩
  · simpa only [one_mul, inv_one] using
      (Subgroup.one_mem (Subgroup.normalClosure (⋃ i ≤ 1, relators (m := m) n i)))
  · simp only [FreeGroup.toWord_one, List.append_nil]
  · rw [rankOne_fixed n hn a hacan, FreeGroup.toWord_one, List.append_nil]

end BurnsideX.Proof
