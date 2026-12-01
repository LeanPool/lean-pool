/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection

/-! # Extracting the periodic suffix cancelled in a canonical product -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If fewer than 31 periods of an old occurrence survive in the product
prefix, the first correcting side can account for fewer than 15 more. Thus
the cancelled suffix leaves a remainder shorter than 46 periods. A source
occurrence of at least 61 periods supplies the long marker in that suffix. -/
theorem exists_cancelled_rank_suffix_of_short_product_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A C p q X d₁ d₂ d₃ a : FreeGroup (Fin m))
    (hreal : TriangleRealizes n (r - 1) A C p q X d₁ d₂ d₃)
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool)) (K : ℕ)
    (hword : A.toWord = L ++ u ++ R) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlong : 61 * a.toWord.length ≤ u.length)
    (hshort : (u.take (p.toWord.length - L.length)).length < 31 * a.toWord.length) :
    ∃ s c T : List (Fin m × Bool), u = s ++ c ∧
      C.toWord = FreeGroup.invRev R ++ FreeGroup.invRev c ++ T ∧
      s.length < 46 * a.toWord.length ∧ 15 * a.toWord.length < c.length := by
  obtain ⟨htri, hA, hC, _, _⟩ := (triangleRealizes_iff n (r - 1) A C p q X d₁ d₂ d₃).mp hreal
  have hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: d₁.toWord := by
    intro b hb
    exact (isPowerFreeModulo_iff n (r - 1) 15 d₁).mp htri.free.1 b
      (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1
      (relator_not_mem_earlier_of_definition n r (by omega) hr (b ^ n) hb)
  have hside := rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev a ha K 15
    (by omega) A.toWord L u R p.toWord d₁.toWord X.toWord hword hA hu hfree
  simp only [List.length_take] at hshort
  have hprefixBound : min (p.toWord.length + d₁.toWord.length - L.length) u.length < 46 *
      a.toWord.length := by omega
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
  have hcut : p.toWord.length + d₁.toWord.length < L.length + u.length := by omega
  have htotal := congrArg List.length hA
  have htotal' := congrArg List.length hword
  simp only [List.length_append] at htotal htotal'
  have hRsuf : R <:+ A.toWord := ⟨L ++ u, hword.symm⟩
  have hXsuf : X.toWord <:+ A.toWord := ⟨p.toWord ++ d₁.toWord, hA.symm⟩
  obtain ⟨Q, hQ⟩ := List.suffix_of_suffix_length_le hRsuf hXsuf (by omega : R.length ≤
      X.toWord.length)
  have hQleft : (p.toWord ++ d₁.toWord) ++ Q = L ++ u := by
    apply List.append_cancel_right (bs := R)
    simpa only [← hQ, List.append_assoc] using hA.symm.trans hword
  have hQlen := congrArg List.length hQleft
  simp only [List.length_append] at hQlen
  have hQsuf : Q <:+ L ++ u := ⟨p.toWord ++ d₁.toWord, hQleft⟩
  rw [FreeGroup.toWord_inv, ← hQ, FreeGroup.invRev_append] at hC
  by_cases hQshort : Q.length ≤ u.length
  · obtain ⟨s, hsc⟩ := List.suffix_of_suffix_length_le hQsuf (List.suffix_append L u) hQshort
    have hlen := congrArg List.length hsc
    simp only [List.length_append] at hlen
    exact ⟨s, Q, d₂.toWord ++ q.toWord, hsc.symm,
      by simpa only [List.append_assoc] using hC, by omega, by omega⟩
  · obtain ⟨V, hV⟩ := List.suffix_of_suffix_length_le (List.suffix_append L u) hQsuf (by omega)
    refine ⟨[], u, FreeGroup.invRev V ++ d₂.toWord ++ q.toWord, by simp only [List.nil_append],
        ?_, ?_, ?_⟩
    · simpa only [← hV, FreeGroup.invRev_append, List.append_assoc] using hC
    · simp only [List.length_nil]
      omega
    · omega

end BurnsideX.Proof
