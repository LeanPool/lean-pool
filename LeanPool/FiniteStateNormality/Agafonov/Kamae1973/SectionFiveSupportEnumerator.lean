/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveBinaryOperations

/-!
# Enumeration of the support of a binary sequence

For a binary sequence with infinitely many true entries, `kthOne` enumerates
those entries strictly increasingly.  Its index is recovered by the prefix
rank, and its range indicator is the original sequence.  These are the support
enumerator identities used in Kamae (1973), Section 5, pp. 147–149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

noncomputable section

/-- The predicate defining the support of a sequence is infinite whenever the
sequence has infinitely many true entries.  This is the set form used by the
support enumeration in Kamae (1973), Section 5. -/
private theorem supportSet_infinite
    (x : ℕ → Bool) (hx : HasInfiniteOnes x) :
    {i : ℕ | x i = true}.Infinite := by
  simpa only [HasInfiniteOnes] using hx

/-- The `k`-th enumerated support position is a true entry.  This is the
membership property of the support enumerator in Kamae (1973), Section 5,
p. 147. -/
theorem kthOne_mem
    (x : ℕ → Bool) (hx : HasInfiniteOnes x) (k : ℕ) :
    x (kthOne x k) = true := by
  unfold kthOne
  exact Nat.nth_mem_of_infinite (supportSet_infinite x hx) k

/-- The enumerated support positions increase strictly.  This is the ordering
property of the support enumerator in Kamae (1973), Section 5, p. 147. -/
theorem kthOne_strictMono
    (x : ℕ → Bool) (hx : HasInfiniteOnes x) :
    StrictMono (kthOne x) := by
  unfold kthOne
  exact Nat.nth_strictMono (supportSet_infinite x hx)

/-- Exactly `k` true entries precede the `k`-th true entry.  This is the rank
identity used in Kamae (1973), equation (5.1) and Lemma 5.2. -/
theorem oneRank_kthOne
    (x : ℕ → Bool) (hx : HasInfiniteOnes x) (k : ℕ) :
    oneRank x (kthOne x k) = k := by
  unfold oneRank kthOne
  rw [← Nat.count_eq_card_filter_range]
  exact Nat.count_nth_of_infinite (supportSet_infinite x hx) k

/-- Including the `k`-th true entry raises its prefix rank to `k + 1`.  This is
the successor rank identity used in Kamae (1973), Section 5. -/
theorem oneRank_succ_kthOne
    (x : ℕ → Bool) (hx : HasInfiniteOnes x) (k : ℕ) :
    oneRank x (kthOne x k + 1) = k + 1 := by
  unfold oneRank kthOne
  rw [← Nat.count_eq_card_filter_range]
  exact Nat.count_nth_succ_of_infinite (supportSet_infinite x hx) k

/-- The range indicator of the support enumerator is the original binary
sequence.  This identifies an infinite-support sequence with the indicator of
its increasing support enumeration in Kamae (1973), Section 5. -/
theorem rangeIndicator_kthOne
    (x : ℕ → Bool) (hx : HasInfiniteOnes x) :
    rangeIndicator (kthOne x) = x := by
  classical
  have hrange :
      Set.range (kthOne x) = {i : ℕ | x i = true} := by
    unfold kthOne
    exact Nat.range_nth_of_infinite (supportSet_infinite x hx)
  funext i
  cases hxi : x i with
  | false =>
      have hnot : i ∉ Set.range (kthOne x) := by
        rw [hrange]
        simp [hxi]
      simp [rangeIndicator, hnot]
  | true =>
      have hmem : i ∈ Set.range (kthOne x) := by
        rw [hrange]
        simp [hxi]
      simp [rangeIndicator, hmem]

end

end Kamae1973
end Agafonov
