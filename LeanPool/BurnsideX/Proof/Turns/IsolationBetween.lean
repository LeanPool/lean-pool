/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MaximalIntersection
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntervals

/-! # A long middle occurrence isolates its two outer neighbours -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Removing the two overlaps costs fewer than sixteen periods on each side.
Thus a middle occurrence of at least q+32 periods leaves a q-th rank power
in the literal gap between the two outer occurrences. In particular q=15
gives isolation, and q=45 gives three consecutive isolating fifteenth powers. -/
theorem exists_rank_power_in_gap_of_long_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a b c : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (L₁ u₁ R₁ L₂ u₂ R₂ L₃ u₃ R₃ : List (Fin m × Bool)) (K₁ K₂ K₃ q : ℕ)
    (h₁ : IsMaximalRankOccurrence n r A L₁ u₁ R₁)
    (h₂ : IsMaximalRankOccurrence n r A L₂ u₂ R₂)
    (h₃ : IsMaximalRankOccurrence n r A L₃ u₃ R₃)
    (hp₁ : u₁ <+: (List.replicate K₁ a.toWord).flatten)
    (hp₂ : u₂ <+: (List.replicate K₂ b.toWord).flatten)
    (hp₃ : u₃ <+: (List.replicate K₃ c.toWord).flatten)
    (horder₁ : L₁.length < L₂.length) (horder₂ : L₂.length < L₃.length)
    (hq : 0 < q) (hlong : (q + 32) * b.toWord.length ≤ u₂.length) :
    ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
      d ^ n ∈ relators n r ∧ d.toWord.length = b.toWord.length ∧
      L₃ = L₁ ++ u₁ ++ M ∧ R₁ = M ++ u₃ ++ R₃ ∧
      (List.replicate q d.toWord).flatten <:+: M := by
  have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hend₁ : L₁.length + u₁.length < L₂.length + u₂.length := by
    by_contra hnot
    obtain ⟨heq, _, _⟩ := h₁.eq_of_interval_containment A L₁ u₁ R₁ L₂ u₂ R₂ h₂ (by omega) (by omega)
    have hlen := congrArg List.length heq
    omega
  have hend₂ : L₂.length + u₂.length < L₃.length + u₃.length := by
    by_contra hnot
    obtain ⟨heq, _, _⟩ := h₂.eq_of_interval_containment A L₂ u₂ R₂ L₃ u₃ R₃ h₃ (by omega) (by omega)
    have hlen := congrArg List.length heq
    omega
  have hne₁ : ¬(L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂) := by
    intro h; have heq := congrArg List.length h.1; omega
  have hne₂ : ¬(L₂ = L₃ ∧ u₂ = u₃ ∧ R₂ = R₃) := by
    intro h; have heq := congrArg List.length h.1; omega
  have hover₁ := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
    A L₁ u₁ R₁ L₂ u₂ R₂ h₁ h₂ hne₁ a b ha hb K₁ K₂ hp₁ hp₂).2
  have hover₂ := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
    A L₂ u₂ R₂ L₃ u₃ R₃ h₂ h₃ hne₂ b c hb hc K₂ K₃ hp₂ hp₃).1
  simp only [min_eq_left hend₁.le, max_eq_right horder₁.le] at hover₁
  simp only [min_eq_left hend₂.le, max_eq_right horder₂.le] at hover₂
  rw [Nat.add_mul] at hlong
  have hqd : 0 < q * b.toWord.length := Nat.mul_pos hq hbpos
  have hgapOrder : L₁.length + u₁.length ≤ L₃.length := by omega
  have hw₁ := ((isMaximalRankOccurrence_iff n r A L₁ u₁ R₁).mp h₁).2.1
  have hw₂ := ((isMaximalRankOccurrence_iff n r A L₂ u₂ R₂).mp h₂).2.1
  have hw₃ := ((isMaximalRankOccurrence_iff n r A L₃ u₃ R₃).mp h₃).2.1
  have hpLeft : L₁ ++ u₁ <+: A.toWord := ⟨R₁, hw₁.symm⟩
  have hpRight : L₃ <+: A.toWord := ⟨u₃ ++ R₃, by simpa only [List.append_assoc] using hw₃.symm⟩
  obtain ⟨M, hM⟩ := List.prefix_of_prefix_length_le hpLeft hpRight (by simpa only
      [List.length_append] using hgapOrder)
  have hMlen := congrArg List.length hM
  simp only [List.length_append] at hMlen
  have hR₁ : R₁ = M ++ u₃ ++ R₃ := by
    apply List.append_cancel_left (as := L₁ ++ u₁)
    simpa only [← hM, List.append_assoc] using hw₁.symm.trans hw₃
  have hgapWord : A.toWord = (L₁ ++ u₁) ++ M ++ (u₃ ++ R₃) := by
    simpa only [hR₁, List.append_assoc] using hw₁
  let s := max L₂.length (L₁.length + u₁.length)
  let t := min (L₂.length + u₂.length) L₃.length
  have hst : s ≤ t := by dsimp only [s, t]; omega
  have hcoreLong : q * b.toWord.length ≤ t - s := by dsimp only [s, t]; omega
  have htotal := congrArg List.length hw₂
  simp only [List.length_append] at htotal
  obtain ⟨P, v, S, hcoreWord, hPlen, hvlen⟩ := exists_literal_interval_decomposition A.toWord s t
      hst (by dsimp only [t]; omega)
  have hvMid : v <:+: u₂ := isInfix_of_literal_interval_containment A.toWord P v S L₂ u₂ R₂
    hcoreWord hw₂ (by rw [hPlen]; dsimp only [s]; omega)
    (by rw [hPlen, hvlen]; dsimp only [s, t] at *; omega)
  have hvGap : v <:+: M := isInfix_of_literal_interval_containment A.toWord P v S
    (L₁ ++ u₁) M (u₃ ++ R₃) hcoreWord hgapWord
    (by rw [hPlen, List.length_append]; dsimp only [s]; omega)
    (by rw [hPlen, hvlen, List.length_append]; dsimp only [s, t] at *; omega)
  obtain ⟨d, N, hd, hdlen, hperiod⟩ := exists_aligned_rank_period m n hm hn hbound r hr hprev
    b hb v K₂ (hvMid.trans hp₂.isInfix)
  have hpower : (List.replicate q d.toWord).flatten <+: v := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix d.toWord (by omega : q ≤ N + q))
      (hperiod.trans (flatten_replicate_prefix d.toWord (by omega : N ≤ N + q)))
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
      Nat.cast_id, hdlen, hvlen]
    exact hcoreLong
  exact ⟨M, d, hd, hdlen, hM.symm, hR₁, hpower.isInfix.trans hvGap⟩

end BurnsideX.Proof
