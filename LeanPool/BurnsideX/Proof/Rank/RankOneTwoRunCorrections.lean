/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneClosure
public import LeanPool.BurnsideX.Proof.Rank.RankOneSeamBounds

/-! # Two-run bounds for rank-one corrections with retained incoming shape -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A constant reduced word is rank-one canonical if its length is balanced. -/
theorem canonicalWords_one_of_constant_word {m : ℕ} (n : ℕ) (hn : Odd n)
    (A : FreeGroup (Fin m)) (c : Fin m × Bool) (K : ℕ)
    (hword : A.toWord = List.replicate K c) (hK : K ≤ n / 2) :
    A ∈ canonicalWords n 1 := by
  apply (canonicalWords_one_iff n hn A).mpr
  intro i b k hsub
  have hlength := hsub.length_le
  rw [hword, List.length_replicate, List.length_replicate] at hlength
  exact hlength.trans hK

/-- A reduced product of two balanced constant words is unchanged unless
the SAME signed letter overflows the balanced interval. In that case the
output is the nonempty opposite-sign constant complement. -/
theorem rankOne_product_two_constant_runs_dichotomy {m : ℕ} (n : ℕ) (hn : Odd n)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n 1) (hB : B ∈ canonicalWords n 1)
    (c d : Fin m × Bool) (K L : ℕ)
    (hAword : A.toWord = List.replicate K c)
    (hBword : B.toWord = List.replicate L d)
    (hred : FreeGroup.IsReduced (A.toWord ++ B.toWord)) :
    (rankCanonicalForm n 1 (A * B)).toWord = A.toWord ++ B.toWord ∨
      c = d ∧ n / 2 < K + L ∧ 0 < n - K - L ∧
        (rankCanonicalForm n 1 (A * B)).toWord =
          List.replicate (n - K - L) (c.1, !c.2) := by
  by_cases hK : K = 0
  · have hAone : A = 1 := FreeGroup.toWord_eq_nil_iff.mp (by
      rw [hAword, hK, List.replicate_zero])
    left
    rw [hAone, one_mul, rankOne_fixed n hn B hB, FreeGroup.toWord_one, List.nil_append]
  by_cases hL : L = 0
  · have hBone : B = 1 := FreeGroup.toWord_eq_nil_iff.mp (by
      rw [hBword, hL, List.replicate_zero])
    left
    rw [hBone, mul_one, rankOne_fixed n hn A hA, FreeGroup.toWord_one, List.append_nil]
  have hABword : (A * B).toWord = A.toWord ++ B.toWord := by
    rw [FreeGroup.toWord_mul, hred.reduce_eq]
  have hKbound : K ≤ n / 2 := (canonicalWords_one_iff n hn A).mp hA
    c.1 c.2 K (by rw [hAword])
  have hLbound : L ≤ n / 2 := (canonicalWords_one_iff n hn B).mp hB
    d.1 d.2 L (by rw [hBword])
  by_cases hgen : c.1 = d.1
  · have hKn : List.replicate K c ≠ [] := by
      simpa only [ne_eq, List.replicate_eq_nil_iff] using hK
    have hLn : List.replicate L d ≠ [] := by
      simpa only [ne_eq, List.replicate_eq_nil_iff] using hL
    have hlast : A.toWord.getLast? = some c := by
      rw [hAword, List.getLast?_eq_some_getLast hKn]
      exact congrArg some (List.eq_of_mem_replicate (List.getLast_mem hKn))
    have hhead : B.toWord.head? = some d := by
      rw [hBword, List.head?_eq_some_head hLn]
      exact congrArg some (List.eq_of_mem_replicate (List.head_mem hLn))
    have hcd : c = d := Prod.ext hgen
      ((List.isChain_append.mp hred).2.2 c hlast d hhead hgen)
    subst d
    have hsameword : (A * B).toWord = List.replicate (K + L) c := by
      rw [hABword, hAword, hBword, List.replicate_append_replicate]
    by_cases hsum : K + L ≤ n / 2
    · have hcan := canonicalWords_one_of_constant_word n hn (A * B) c (K + L)
        hsameword hsum
      exact Or.inl (by rw [rankOne_fixed n hn (A * B) hcan, hABword])
    · obtain ⟨hpositive, hcomplement, hsumN⟩ := RankOneSeamBounds.overflow_complement_bounds
        n hn K L hKbound hLbound (by omega)
      let g : FreeGroup (Fin m) := FreeGroup.mk [c]
      let Z : FreeGroup (Fin m) := g⁻¹ ^ (n - K - L)
      have hgword : g.toWord = [c] := by
        rw [show g = FreeGroup.mk [c] from rfl, FreeGroup.toWord_mk,
          FreeGroup.IsReduced.singleton.reduce_eq]
      have hgcyc : FreeGroup.IsCyclicallyReduced g.toWord := by
        rw [hgword]; exact FreeGroup.IsCyclicallyReduced.singleton
      have hZword : Z.toWord = List.replicate (n - K - L) (c.1, !c.2) := by
        rw [show Z = g⁻¹ ^ (n - K - L) from rfl,
          word_pow_of_cyclicallyReduced g⁻¹ (cyclicallyReduced_inv g hgcyc),
          FreeGroup.toWord_inv, hgword]
        change (List.replicate (n - K - L) [(c.1, !c.2)]).flatten = _
        exact List.flatten_replicate_singleton
      have hZcan := canonicalWords_one_of_constant_word n hn Z (c.1, !c.2)
        (n - K - L) hZword hcomplement
      have hquot := RankOneSeamBounds.rankOne_quotient_raw_complementary_seam
        n [] [] c K L (n - K - L) hsumN
      simp only [List.nil_append, List.append_nil, ← hAword, ← hBword,
        ← hZword, ← FreeGroup.mul_mk, FreeGroup.mk_toWord] at hquot
      have hnormal := (rankOne_classify n hn (A * B) Z).mpr hquot
      rw [rankOne_fixed n hn Z hZcan] at hnormal
      exact Or.inr ⟨rfl, by omega, hpositive, by rw [hnormal, hZword]⟩
  · have hcan : A * B ∈ canonicalWords n 1 := by
      apply (canonicalWords_one_iff n hn (A * B)).mpr
      rw [hABword]
      apply RankOneSeamBounds.signed_run_bound_append A.toWord B.toWord (n / 2)
        ((canonicalWords_one_iff n hn A).mp hA) ((canonicalWords_one_iff n hn B).mp hB)
      intro x hx y hy
      rw [hAword] at hx
      rw [hBword] at hy
      have hxc := List.eq_of_mem_replicate (List.mem_of_mem_getLast? hx)
      have hyd := List.eq_of_mem_replicate (List.mem_of_mem_head? hy)
      simpa only [hxc, hyd] using hgen
    exact Or.inl (by rw [rankOne_fixed n hn (A * B) hcan, hABword])

/-- The literal output of an actual realizing rank-one triangle has the
same unchanged/overflow dichotomy. Its canonicality comes from the actual
canonical ambient product, not from the standalone triangle predicate. -/
theorem rankOne_realizing_triangle_constant_runs_dichotomy {m : ℕ} (n : ℕ) (hn : Odd n)
    (A B p q X d₁ d₂ d₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n 1) (hB : B ∈ canonicalWords n 1)
    (hreal : TriangleRealizes n 1 A B p q X d₁ d₂ d₃)
    (c d : Fin m × Bool) (K L : ℕ)
    (hmono₁ : d₁.toWord = List.replicate K c)
    (hmono₂ : d₂.toWord = List.replicate L d) :
    d₃.toWord = d₁.toWord ++ d₂.toWord ∨
      c = d ∧ n / 2 < K + L ∧ 0 < n - K - L ∧
        d₃.toWord = List.replicate (n - K - L) (c.1, !c.2) := by
  obtain ⟨htri, hleft, hright, hred, houtput⟩ :=
    (triangleRealizes_iff n 1 A B p q X d₁ d₂ d₃).mp hreal
  have hd₁ : d₁ ∈ canonicalWords n 1 :=
    canonicalWords_one_subword n hn A d₁ hA ⟨p.toWord, X.toWord, hleft.symm⟩
  have hd₂ : d₂ ∈ canonicalWords n 1 :=
    canonicalWords_one_subword n hn B d₂ hB ⟨X⁻¹.toWord, q.toWord, hright.symm⟩
  have hC : rankCanonicalForm n 1 (A * B) ∈ canonicalWords n 1 := by
    rw [rankOne_image m n hn]
    exact Set.mem_range_self _
  have hd₃ : d₃ ∈ canonicalWords n 1 :=
    canonicalWords_one_subword n hn _ d₃ hC ⟨p.toWord, q.toWord, houtput.symm⟩
  have hinput : FreeGroup.IsReduced (d₁.toWord ++ d₂.toWord) := by
    apply hred.infix
    refine ⟨p.toWord, q.toWord, ?_⟩
    simp only [List.append_assoc]
  have hshape := rankOne_product_two_constant_runs_dichotomy n hn d₁ d₂ hd₁ hd₂ c d K L hmono₁
      hmono₂ hinput
  have hquot :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) (d₁ * d₂) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using
      ((isCanonicalTriangle_iff n 1 d₁ d₂ d₃).mp htri).2.2.2
  have hnormal := (rankOne_classify n hn (d₁ * d₂) d₃).mpr hquot
  rw [rankOne_fixed n hn d₃ hd₃] at hnormal
  rwa [hnormal] at hshape

/-- For an actual realizing rank-one triangle, the existing constant incoming
side data imply a two-run outgoing side. Canonicality comes from its literal
ambient product, rather than from the standalone triangle predicate. -/
theorem rankOne_triangle_outgoing_two_constant_runs {m : ℕ} (n : ℕ) (hn : Odd n)
    (A B p q X d₁ d₂ d₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n 1) (hB : B ∈ canonicalWords n 1)
    (hreal : TriangleRealizes n 1 A B p q X d₁ d₂ d₃)
    (hmono₁ : ∃ c : Fin m × Bool, ∃ K : ℕ, d₁.toWord = List.replicate K c)
    (hmono₂ : ∃ c : Fin m × Bool, ∃ K : ℕ, d₂.toWord = List.replicate K c) :
    ∃ c d : Fin m × Bool, ∃ K L : ℕ,
      d₃.toWord = List.replicate K c ++ List.replicate L d := by
  obtain ⟨c, K, hc⟩ := hmono₁
  obtain ⟨d, L, hd⟩ := hmono₂
  rcases rankOne_realizing_triangle_constant_runs_dichotomy n hn A B p q X d₁ d₂ d₃ hA hB hreal
    c d K L hc hd with hunchanged | ⟨_, _, _, hchanged⟩
  · exact ⟨c, d, K, L, by rw [hunchanged, hc, hd]⟩
  · exact ⟨(c.1, !c.2), (c.1, !c.2), n - K - L, 0, by
      simpa only [List.replicate_zero, List.append_nil] using hchanged⟩

/-- The same outgoing bound from precisely the incoming shape retained by
`RankConstructionHypotheses.rankOne_sides`. The invariant and the choice of
the selected family need no strengthening. -/
theorem rankOne_triangle_outgoing_two_runs_of_incoming_shape {m : ℕ}
    (hm : 0 < m) (n : ℕ) (hn : Odd n)
    (A B p q X d₁ d₂ d₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n 1) (hB : B ∈ canonicalWords n 1)
    (hreal : TriangleRealizes n 1 A B p q X d₁ d₂ d₃)
    (hshape₁ : d₁ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
      a.toWord.length = 1 ∧ d₁ = a ^ k)
    (hshape₂ : d₂ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
      a.toWord.length = 1 ∧ d₂ = a ^ k) :
    ∃ c d : Fin m × Bool, ∃ K L : ℕ,
      d₃.toWord = List.replicate K c ++ List.replicate L d := by
  have hmono (D : FreeGroup (Fin m))
      (hshape : D = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
        a.toWord.length = 1 ∧ D = a ^ k) :
      ∃ c : Fin m × Bool, ∃ K : ℕ, D.toWord = List.replicate K c := by
    rcases hshape with hD | ⟨a, k, ha, hD⟩
    · exact ⟨(⟨0, hm⟩, true), 0, by rw [hD]; rfl⟩
    · exact exists_monochromatic_word_of_zpow_single_letter a D ha (k : ℤ)
        (by rw [zpow_natCast]; exact hD)
  exact rankOne_triangle_outgoing_two_constant_runs n hn A B p q X d₁ d₂ d₃
    hA hB hreal (hmono d₁ hshape₁) (hmono d₂ hshape₂)

end BurnsideX.Proof
