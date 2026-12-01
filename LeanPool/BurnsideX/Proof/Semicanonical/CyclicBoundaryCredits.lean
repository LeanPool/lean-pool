/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.Cost
public import LeanPool.BurnsideX.Proof.Turns.ThresholdBoundaryCredits

/-! # Actual counted threshold-47 credits at the matched contraction cuts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The long common-prefix trace gives a counted old boundary credit, whose
weight covers the whole trace and whose position excludes the removed item. -/
theorem exists_prefix_cyclic_cost_credit (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (P T Q S : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T ++ S) (hwordB : B.toWord = P ++ Q ++ S)
    (turned p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m))
    (hturned : P.length ≤ turned.1.1.length)
    (hmax : IsMaximalRankOccurrence n r B p.1.1 p.1.2.1 p.1.2.2)
    (ha : p.2 ^ n ∈ relators n r) (K : ℕ)
    (hu : p.1.2.1 <+: (List.replicate K p.2.toWord).flatten)
    (hcross : P.length ≤ p.1.1.length + p.1.2.1.length)
    (hlong : p.1.1.length + 47 * p.2.toWord.length ≤ P.length) :
    let old := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
        (by norm_num)).toFinset.filter
      (fun q => P.length ≤ q.1.1.length + q.1.2.1.length ∧ q.1.1.length ≤ P.length + T.length)
    ∃ q ∈ old, q ≠ turned ∧
      ((P.length - p.1.1.length : ℕ) : ℚ) / p.2.toWord.length ≤
        (q.1.2.1.length : ℚ) / q.2.toWord.length ∧ q.1.1.length < P.length := by
  classical
  intro old
  obtain ⟨L', v, R', b, N, hm', hb', hv, hlen, hstart, hend, h47, htrace⟩ :=
    exists_old_credit_at_prefix_cut_at_least m n hm hn hbound r hr hprev 47 (by omega) A B P
        (T ++ S) (Q ++ S)
      p.1.1 p.1.2.1 p.1.2.2
      (by simpa only [List.append_assoc] using hwordA)
      (by simpa only [List.append_assoc] using hwordB) hmax p.2 ha K hu hcross hlong
  let q := ((L', v, R'), b)
  have hq : q ∈ old := by
    apply Finset.mem_filter.mpr
    refine ⟨(finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
      (by norm_num)).mem_toFinset.mpr ⟨hm', hb', N, hv, by exact_mod_cast h47⟩, ?_⟩
    exact ⟨hend, hstart.le.trans (Nat.le_add_right _ _)⟩
  have hne : q ≠ turned := by
    intro heq
    have h := congrArg (fun z => z.1.1.length) heq
    change L'.length = turned.1.1.length at h
    omega
  refine ⟨q, hq, hne, ?_, hstart⟩
  change ((P.length - p.1.1.length : ℕ) : ℚ) / p.2.toWord.length ≤
    (v.length : ℚ) / b.toWord.length
  rw [hlen]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr htrace) (Nat.cast_nonneg _)

/-- The common-suffix trace gives the corresponding counted old credit.
Its endpoint is strictly beyond the old middle cut, so it is unspent. -/
theorem exists_suffix_cyclic_cost_credit (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (P T Q S : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T ++ S) (hwordB : B.toWord = P ++ Q ++ S)
    (turned p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m))
    (hturned : turned.1.1.length + turned.1.2.1.length ≤ P.length + T.length)
    (hmax : IsMaximalRankOccurrence n r B p.1.1 p.1.2.1 p.1.2.2)
    (ha : p.2 ^ n ∈ relators n r) (K : ℕ)
    (hu : p.1.2.1 <+: (List.replicate K p.2.toWord).flatten)
    (hcross : p.1.1.length ≤ P.length + Q.length)
    (hlong : P.length + Q.length + 47 * p.2.toWord.length ≤ p.1.1.length + p.1.2.1.length) :
    let old := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
        (by norm_num)).toFinset.filter
      (fun q => P.length ≤ q.1.1.length + q.1.2.1.length ∧ q.1.1.length ≤ P.length + T.length)
    ∃ q ∈ old, q ≠ turned ∧
      ((p.1.1.length + p.1.2.1.length - (P.length + Q.length) : ℕ) : ℚ) / p.2.toWord.length ≤
        (q.1.2.1.length : ℚ) / q.2.toWord.length ∧ P.length + T.length < q.1.1.length +
            q.1.2.1.length := by
  classical
  intro old
  obtain ⟨L', v, R', b, N, hm', hb', hv, hlen, hstart, hend, h47, htrace⟩ :=
    exists_old_credit_at_suffix_cut_at_least m n hm hn hbound r hr hprev 47 (by omega) A B
        (P ++ T) (P ++ Q) S
      p.1.1 p.1.2.1 p.1.2.2 hwordA hwordB hmax p.2 ha K hu
        (by simpa only [List.length_append] using hcross)
        (by simpa only [List.length_append] using hlong)
  simp only [List.length_append] at hstart hend htrace
  let q := ((L', v, R'), b)
  have hq : q ∈ old := by
    apply Finset.mem_filter.mpr
    refine ⟨(finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
      (by norm_num)).mem_toFinset.mpr ⟨hm', hb', N, hv, by exact_mod_cast h47⟩, ?_⟩
    exact ⟨(Nat.le_add_right _ _).trans hend.le, hstart⟩
  have hne : q ≠ turned := by
    intro heq
    have h := congrArg (fun z => z.1.1.length + z.1.2.1.length) heq
    change L'.length + v.length = turned.1.1.length + turned.1.2.1.length at h
    omega
  refine ⟨q, hq, hne, ?_, hend⟩
  change ((p.1.1.length + p.1.2.1.length - (P.length + Q.length) : ℕ) : ℚ) /
    p.2.toWord.length ≤ (v.length : ℚ) / b.toWord.length
  rw [hlen]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr htrace) (Nat.cast_nonneg _)

end BurnsideX.Proof
