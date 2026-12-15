/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneProducts
public import LeanPool.BurnsideX.ART.Rank.RankOneSeamDecomposition
public import LeanPool.BurnsideX.Proof.Rank.RankOneSeamBounds

/-!
# Rank-one product triangles and their incoming side shape

Balanced products either need no correction or replace exactly one same-letter
meeting run by its nonempty opposite-sign complement. The witness keeps the
rank-zero maximal cancellation and proves the actual incoming side provenance.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If the uncancelled rank-zero product is balanced, its trivial triangle
already realizes the rank-one product. -/
theorem triangleRealizes_one_trivial_of_bounded {m : ℕ} (n : ℕ) (hn : Odd n)
    (A B p q X : FreeGroup (Fin m))
    (hzero : TriangleRealizes n 0 A B p q X 1 1 1)
    (hbound : ∀ i b k, List.replicate k (i, b) <:+: p.toWord ++ q.toWord → k ≤ n / 2) :
    TriangleRealizes n 1 A B p q X 1 1 1 := by
  obtain ⟨_, hleft, hright, hred, _⟩ := (triangleRealizes_iff n 0 A B p q X 1 1 1).mp hzero
  have htri : IsCanonicalTriangle (m := m) n 1 1 1 1 := by
    apply (isCanonicalTriangle_iff n 1 1 1 1).mpr
    refine ⟨isPowerFreeModulo_one n 1 15 (by omega),
      isPowerFreeModulo_one n 1 15 (by omega),
      isPowerFreeModulo_one n 1 15 (by omega), ?_⟩
    simp only [one_mul, inv_one]
    exact Subgroup.one_mem _
  apply triangleRealizes_one_of_bounded_candidate n hn A B p q X 1 1 1 htri hleft hright hred
  · simpa only [FreeGroup.toWord_one, List.append_nil, List.nil_append] using hred
  · simpa only [FreeGroup.toWord_one, List.append_nil, List.nil_append] using hbound

/-- Rank-one balanced products admit coherent product triangles whose two
incoming sides are each either trivial or a positive power of one letter.
This proves that provenance for the constructed witnesses, rather than assuming
it for every admissible triangle. -/
theorem exists_rankOne_product_triangle {m : ℕ} (n : ℕ) (hn : Odd n)
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n 1) (hB : B ∈ canonicalWords n 1)
    (p₀ q₀ X : FreeGroup (Fin m)) (hzero : TriangleRealizes n 0 A B p₀ q₀ X 1 1 1) :
    ∃ p q d₁ d₂ d₃ : FreeGroup (Fin m),
      TriangleRealizes n 1 A B p q X d₁ d₂ d₃ ∧
      p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
      (d₁ = 1 → d₂ = 1 → d₃ = 1) ∧
      (d₁ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ, a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
      (d₂ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ, a.toWord.length = 1 ∧ d₂ = a ^ k) := by
  classical
  obtain ⟨_, hAword, hBword, hred, _⟩ :=
    (triangleRealizes_iff n 0 A B p₀ q₀ X 1 1 1).mp hzero
  simp only [FreeGroup.toWord_one, List.append_nil] at hAword hBword hred
  have hU (i : Fin m) (b : Bool) (k : ℕ)
      (hk : List.replicate k (i, b) <:+: p₀.toWord) : k ≤ n / 2 := by
    apply (canonicalWords_one_iff n hn A).mp hA i b k
    apply hk.trans
    rw [hAword]
    exact List.infix_append_left
  have hV (i : Fin m) (b : Bool) (k : ℕ)
      (hk : List.replicate k (i, b) <:+: q₀.toWord) : k ≤ n / 2 := by
    apply (canonicalWords_one_iff n hn B).mp hB i b k
    apply hk.trans
    rw [hBword]
    exact List.infix_append_right
  by_cases hbound : ∀ i b k, List.replicate k (i, b) <:+:
      p₀.toWord ++ q₀.toWord → k ≤ n / 2
  · exact ⟨p₀, q₀, 1, 1, 1,
      triangleRealizes_one_trivial_of_bounded n hn A B p₀ q₀ X hzero hbound,
      List.prefix_refl _, List.suffix_refl _, fun _ _ => rfl, Or.inl rfl, Or.inl rfl⟩
  · have hbad := hbound
    push Not at hbad
    obtain ⟨i, b, k, hsub, hk⟩ := hbad
    rcases List.infix_append_iff_ne_nil.mp hsub with hsubU | hsubV | hcross
    · exact False.elim (not_le_of_gt hk (hU i b k hsubU))
    · exact False.elim (not_le_of_gt hk (hV i b k hsubV))
    · obtain ⟨L, R, hLn, hRn, hsplit, hLsuff, hRpref⟩ := hcross
      obtain ⟨_, hLrep, hRrep⟩ := List.replicate_eq_append_iff.mp hsplit
      have hlastL : L.getLast hLn = (i, b) :=
        (List.eq_replicate_iff.mp hLrep).2 _ (List.getLast_mem hLn)
      have hheadR : R.head hRn = (i, b) :=
        (List.eq_replicate_iff.mp hRrep).2 _ (List.head_mem hRn)
      have hlast : p₀.toWord.getLast? = some (i, b) := by
        rw [List.getLast?_eq_some_getLast (hLsuff.ne_nil hLn), ← hLsuff.getLast hLn, hlastL]
      have hhead : q₀.toWord.head? = some (i, b) := by
        rw [List.head?_eq_some_head (hRpref.ne_nil hRn), ← hRpref.head hRn, hheadR]
      have hgen : ∀ a ∈ p₀.toWord.getLast?, ∀ c ∈ q₀.toWord.head?, a.1 = c.1 := by
        intro a ha c hc
        have ha' : a = (i, b) := by
          simpa only [hlast, Option.mem_def, Option.some.injEq] using ha.symm
        have hc' : c = (i, b) := by
          simpa only [hhead, Option.mem_def, Option.some.injEq] using hc.symm
        rw [ha', hc']
      obtain ⟨P, Q, c, u, v, hu, hv, hUP, hVQ, hleft, hright, hub, hvb⟩ :=
        RankOneSeamDecomposition.exists_bounded_same_letter_seam p₀.toWord q₀.toWord
          (n / 2) hred (hLsuff.ne_nil hLn) (hRpref.ne_nil hRn) hgen hU hV
      have hPred : FreeGroup.IsReduced P := by
        have h := hred.left_of_append
        rw [hUP] at h
        exact h.left_of_append
      have hQred : FreeGroup.IsReduced Q := by
        have h := hred.right_of_append
        rw [hVQ] at h
        exact h.right_of_append
      have hPb (j : Fin m) (e : Bool) (s : ℕ)
          (hs : List.replicate s (j, e) <:+: P) : s ≤ n / 2 := by
        apply hU j e s
        rw [hUP]
        exact hs.trans List.infix_append_left
      have hQb (j : Fin m) (e : Bool) (s : ℕ)
          (hs : List.replicate s (j, e) <:+: Q) : s ≤ n / 2 := by
        apply hV j e s
        rw [hVQ]
        exact hs.trans List.infix_append_right
      have hover : n / 2 < u + v := by
        by_contra hshort
        apply hbound
        rw [hUP, hVQ, ← List.append_assoc]
        exact RankOneSeamBounds.signed_run_bound_unchanged_seam P Q c n u v
          (by omega) (by omega) hPb hQb hleft hright
      obtain ⟨ht, _, hsum⟩ := RankOneSeamBounds.overflow_complement_bounds n hn u v hub hvb hover
      obtain ⟨houtput, houtputb, _⟩ :=
        RankOneSeamBounds.overflow_seam_closed n hn P Q c u v hub hvb hover
          hPred hQred hPb hQb hleft hright
      let p : FreeGroup (Fin m) := FreeGroup.mk P
      let q : FreeGroup (Fin m) := FreeGroup.mk Q
      let a : FreeGroup (Fin m) := FreeGroup.mk [c]
      have hpword : p.toWord = P := by rw [FreeGroup.toWord_mk, hPred.reduce_eq]
      have hqword : q.toWord = Q := by rw [FreeGroup.toWord_mk, hQred.reduce_eq]
      have haword : a.toWord = [c] := by
        rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
      have halen : a.toWord.length = 1 := by rw [haword]; rfl
      have hacyc : FreeGroup.IsCyclicallyReduced a.toWord := by
        rw [haword]
        exact FreeGroup.IsCyclicallyReduced.singleton
      have hapow (s : ℕ) : (a ^ s).toWord = List.replicate s c := by
        rw [word_pow_of_cyclicallyReduced a hacyc, haword, List.flatten_replicate_singleton]
      have hainvword : (a⁻¹).toWord = [(c.1, !c.2)] := by
        rw [FreeGroup.toWord_inv, haword]
        rfl
      have hainvpow (s : ℕ) : (a⁻¹ ^ s).toWord = List.replicate s (c.1, !c.2) := by
        rw [word_pow_of_cyclicallyReduced a⁻¹ (cyclicallyReduced_inv a hacyc),
          hainvword, List.flatten_replicate_singleton]
      refine ⟨p, q, a ^ u, a ^ v, a⁻¹ ^ (n - u - v), ?_, ?_, ?_, ?_,
        Or.inr ⟨a, u, halen, rfl⟩, Or.inr ⟨a, v, halen, rfl⟩⟩
      · apply triangleRealizes_one_of_bounded_candidate n hn
          A B p q X (a ^ u) (a ^ v) (a⁻¹ ^ (n - u - v))
          (isCanonicalTriangle_complementary_powers_of_single_letter n a halen u v _ hsum)
        · rw [hAword, hUP, hpword, hapow]
        · rw [hBword, hVQ, hqword, hapow, List.append_assoc]
        · rw [hpword, hqword, hapow, hapow]
          rw [hUP, hVQ] at hred
          simpa only [List.append_assoc] using hred
        · rwa [hpword, hqword, hainvpow]
        · rwa [hpword, hqword, hainvpow]
      · rw [hpword, hUP]
        exact List.prefix_append _ _
      · rw [hqword, hVQ]
        exact List.suffix_append _ _
      · intro hfirst _
        have hlen := congrArg (fun z : FreeGroup (Fin m) => z.toWord.length) hfirst
        rw [hapow, FreeGroup.toWord_one, List.length_replicate, List.length_nil] at hlen
        omega

end BurnsideX.Proof
