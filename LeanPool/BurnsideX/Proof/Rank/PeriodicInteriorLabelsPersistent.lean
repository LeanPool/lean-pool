/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryPeriodicWindows
public import LeanPool.BurnsideX.Proof.Turns.PeriodicInteriorMaximality
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationLabelIndex

/-! # Eligible interior marks persist in every long literal ambient power

The same maximal body and its two actual neighbours are placed into fifteen
copies of the ambient period. Completeness identifies its actual source label.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_certification_interior_label_in_other_power
    {m n s J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n s J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hA : A ∈ canonicalWords n (s - 1))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (P Q : List (Fin m × Bool)) (N : ℕ) (hN : 15 ≤ N)
    (hAword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (B b : FreeGroup (Fin m)) (L u R head tail : List (Fin m × Bool)) (M K : ℕ)
    (hBword : B.toWord = head ++ (List.replicate M a.toWord).flatten ++ tail)
    (hMax : IsMaximalRankOccurrence n s B L u R)
    (hb : b ^ n ∈ relators n s)
    (hFraction : u <+: (List.replicate K b.toWord).flatten)
    (hLong : 78 * b.toWord.length ≤ u.length)
    (hLeft : head.length < L.length)
    (hRight : L.length + u.length < head.length + M * a.toWord.length) :
    ∃ j : Fin J, ∃ phase : ℕ,
      0 < phase ∧ phase ≤ a.toWord.length ∧
      (familyOcc ∅ j).2.1 = u ∧ familyRoots ∅ j = b ∧
      (familyOcc ∅ j).1.length = P.length + 6 * a.toWord.length + phase ∧
      u.length < 2 * a.toWord.length ∧
      P.length < (familyOcc ∅ j).1.length ∧
      (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length < P.length + N * a.toWord.length := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hnotOld : a ^ n ∉ (⋃ i ≤ s - 1, relators n i) := by
    rintro hOld
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨his, hai⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hai⟩⟩)
  have hCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hN).isInfix.trans ⟨P, Q, hAword.symm⟩⟩
  have hMarkWord := ((isMaximalRankOccurrence_iff n s B L u R).mp hMax).2.1
  obtain ⟨P₀, Q₀, hL, hR, hPower⟩ := exists_pieces_of_literal_interval_containment
    B.toWord L u R head (List.replicate M a.toWord).flatten tail hMarkWord hBword hLeft.le
    (by simpa only [PowerRemainder.length_flatten_replicate] using hRight.le)
  have hShort : u.length < 2 * a.toWord.length :=
    new_relator_overlap_lt_two_periods m n hm hn hbound s hs hprev a b ha hCan hnot hb M K u
      ⟨P₀, Q₀, hPower.symm⟩ hFraction.isInfix
  have hP₀ : P₀ ≠ [] := by
    intro hz
    have hLen := congrArg List.length hL
    simp only [hz, List.append_nil] at hLen
    omega
  have hQ₀ : Q₀ ≠ [] := by
    intro hz
    have hLen := congrArg List.length hPower
    have hStart := congrArg List.length hL
    simp only [hz, List.append_nil, List.length_append,
      PowerRemainder.length_flatten_replicate] at hLen hStart
    omega
  let rest := (List.replicate (N - 15) a.toWord).flatten ++ Q
  have hRefWord : A.toWord = P ++ (List.replicate 15 a.toWord).flatten ++ rest := by
    have hSplit : (List.replicate N a.toWord).flatten =
        (List.replicate 15 a.toWord).flatten ++ (List.replicate (N - 15) a.toWord).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hN]
    simpa only [rest, hSplit, List.append_assoc] using hAword
  have hMax' : IsMaximalRankOccurrence n s B (head ++ P₀) u (Q₀ ++ tail) := by
    simpa only [hL, hR] using hMax
  obtain ⟨_q, p, left, right, _Q₁, localTail, _hp, hplen, _hPword, _hQword, _hfour, hNewMax⟩ :=
    hMax'.in_periodic_interior m n hm hn hbound s hprev B A
      a.toWord head tail P rest P₀ u Q₀ M
      (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)) hPower hP₀ hQ₀ hShort hRefWord
  obtain ⟨j, hj, _hUnique⟩ := exists_unique_rank_certification_label_index (by omega : 16 ≤ n)
    hFamily ((P ++ (List.replicate 6 a.toWord).flatten ++ p ++ [left], u,
      [right] ++ localTail ++ (List.replicate 5 a.toWord).flatten ++ rest)) b K
    hNewMax hb hFraction hLong
  have hBody : (familyOcc ∅ j).2.1 = u := congrArg (fun z => z.2.1) hj.1
  have hStart : (familyOcc ∅ j).1.length = P.length + 6 * a.toWord.length + (p.length + 1) := by
    rw [hj.1]
    simp only [List.length_append, List.length_singleton, PowerRemainder.length_flatten_replicate]
    omega
  have hCopies := Nat.mul_le_mul_right a.toWord.length hN
  refine ⟨j, p.length + 1, by omega, by omega, hBody, hj.2, hStart, hShort, ?_, ?_⟩
  · omega
  · rw [hBody]
    omega

end BurnsideX.Proof
