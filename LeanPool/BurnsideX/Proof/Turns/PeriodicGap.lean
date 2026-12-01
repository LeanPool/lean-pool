/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Alignment
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntervals
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # A periodic trace survives in a gap after bounded endpoint losses -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A periodic interval losing at most l letters on its left and t letters
on its right leaves q whole aligned periods in the gap. The losses are
actual positioned bounds; either may be zero when isolation protects that
endpoint. The middle interval need not be maximal. -/
theorem exists_rank_power_in_gap_of_periodic_trace (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (L₁ u₁ R₁ L w R L₂ u₂ R₂ : List (Fin m × Bool)) (K q l t : ℕ)
    (hword₁ : A.toWord = L₁ ++ u₁ ++ R₁)
    (hword : A.toWord = L ++ w ++ R)
    (hword₂ : A.toWord = L₂ ++ u₂ ++ R₂)
    (hperiod : w <+: (List.replicate K a.toWord).flatten)
    (hq : 0 < q) (hlong : q * a.toWord.length + l + t ≤ w.length)
    (hleft : L₁.length + u₁.length ≤ L.length + l)
    (hright : L.length + w.length ≤ L₂.length + t) :
    ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
      d ^ n ∈ relators n r ∧ d.toWord.length = a.toWord.length ∧
      L₂ = L₁ ++ u₁ ++ M ∧ R₁ = M ++ u₂ ++ R₂ ∧
      (List.replicate q d.toWord).flatten <:+: M := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hqd : 0 < q * a.toWord.length := Nat.mul_pos hq hapos
  have horder : L₁.length + u₁.length ≤ L₂.length := by omega
  have hpre₁ : L₁ ++ u₁ <+: A.toWord := ⟨R₁, hword₁.symm⟩
  have hpre₂ : L₂ <+: A.toWord := ⟨u₂ ++ R₂, by simpa only [List.append_assoc] using hword₂.symm⟩
  obtain ⟨M, hM⟩ := List.prefix_of_prefix_length_le hpre₁ hpre₂
    (by simpa only [List.length_append] using horder)
  have hMlen := congrArg List.length hM
  simp only [List.length_append] at hMlen
  have hR₁ : R₁ = M ++ u₂ ++ R₂ := by
    apply List.append_cancel_left (as := L₁ ++ u₁)
    simpa only [← hM, List.append_assoc] using hword₁.symm.trans hword₂
  have hgapWord : A.toWord = (L₁ ++ u₁) ++ M ++ (u₂ ++ R₂) := by
    simpa only [hR₁, List.append_assoc] using hword₁
  let s := max L.length (L₁.length + u₁.length)
  let e := min (L.length + w.length) L₂.length
  have hse : s ≤ e := by dsimp only [s, e]; omega
  have hcoreLong : q * a.toWord.length ≤ e - s := by dsimp only [s, e]; omega
  have htotal := congrArg List.length hword
  simp only [List.length_append] at htotal
  obtain ⟨P, v, S, hvWord, hPlen, hvlen⟩ := exists_literal_interval_decomposition A.toWord s e hse
    (by dsimp only [e]; omega)
  have hvMid : v <:+: w := isInfix_of_literal_interval_containment A.toWord P v S L w R
    hvWord hword (by rw [hPlen]; dsimp only [s]; omega)
    (by rw [hPlen, hvlen]; dsimp only [s, e] at *; omega)
  have hvGap : v <:+: M := isInfix_of_literal_interval_containment A.toWord P v S
    (L₁ ++ u₁) M (u₂ ++ R₂) hvWord hgapWord
    (by rw [hPlen, List.length_append]; dsimp only [s]; omega)
    (by rw [hPlen, hvlen, List.length_append]; dsimp only [s, e] at *; omega)
  obtain ⟨d, N, hd, hdlen, hvPeriod⟩ := exists_aligned_rank_period m n hm hn hbound r hr hprev
    a ha v K (hvMid.trans hperiod.isInfix)
  have hpower : (List.replicate q d.toWord).flatten <+: v := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix d.toWord (by omega : q ≤ N + q))
      (hvPeriod.trans (flatten_replicate_prefix d.toWord (by omega : N ≤ N + q)))
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
      Nat.cast_id, hdlen, hvlen]
    exact hcoreLong
  exact ⟨M, d, hd, hdlen, hM.symm, hR₁, hpower.isInfix.trans hvGap⟩

end BurnsideX.Proof
