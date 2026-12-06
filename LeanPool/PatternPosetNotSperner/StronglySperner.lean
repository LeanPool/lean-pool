/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import LeanPool.PatternPosetNotSperner.Defs
public import LeanPool.PatternPosetNotSperner.SevenPoint
public import LeanPool.PatternPosetNotSperner.Family

/-!
# Strongly Sperner Property in the Permutation Pattern Poset

Formalizes the `k`-Sperner and strongly Sperner properties for finite subsets `S`
of the classical permutation pattern poset:
- `largestKRankSum S k`: sum of the `k` largest rank sizes of `S` (maximum sum of
  at most `k` distinct rank-level cardinalities of `S`).
- `IsKSperner S k`: every union of `k` antichains in `S` has cardinality at most
  `largestKRankSum S k`.
- `IsStronglySperner S`: `∀ k ≥ 1, IsKSperner S k`.
- `largestKRankSum_one`: `largestKRankSum S 1 = largestRank S`.
- `isKSperner_one_iff_isSperner`: `IsKSperner S 1 ↔ IsSperner S`.
- `IsStronglySperner.isSperner`: every strongly Sperner finite subset is Sperner.
- `not_stronglySperner_interval7`, `mcnamara_steingrimsson_Q9_5_strongly_sperner_false`,
  and `family_not_stronglySperner`: refuting both the Sperner and strongly Sperner
  parts of McNamara–Steingrímsson (2015) Question 9.5 in pure-kernel Lean 4.
-/

@[expose] public section

namespace PatternPoset

/-- Sum of the `k` largest rank sizes of `S` (equivalently, maximum sum of at most `k`
distinct rank-level cardinalities of `S`). -/
def largestKRankSum (S : Finset Perm) (k : ℕ) : ℕ :=
  ((S.image Perm.len).powerset.filter (fun R => R.card ≤ k)).sup
    (fun R => Finset.sum R (fun r => (RankLevel S r).card))

/-- Any set of at most `k` ranks has total cardinality at most `largestKRankSum S k`. -/
theorem sum_rankLevel_le_largestKRankSum (S : Finset Perm) (k : ℕ)
    (R : Finset ℕ) (hR : R.card ≤ k) :
    Finset.sum R (fun r => (RankLevel S r).card) ≤ largestKRankSum S k := by
  let R' := R.filter (fun r => r ∈ S.image Perm.len)
  have hsub : R' ⊆ S.image Perm.len := by
    intro r hr
    exact (Finset.mem_filter.mp hr).2
  have hcard : R'.card ≤ k := (Finset.card_filter_le R _).trans hR
  have hsum : Finset.sum R (fun r => (RankLevel S r).card) =
      Finset.sum R' (fun r => (RankLevel S r).card) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ R)
    intro r hr hnr
    rw [Finset.mem_filter] at hnr
    have hnot : r ∉ S.image Perm.len := fun hm => hnr ⟨hr, hm⟩
    have hemp : RankLevel S r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      rw [RankLevel, Finset.mem_filter] at hπ
      exact hnot (Finset.mem_image.mpr ⟨π, hπ.1, hπ.2⟩)
    rw [hemp, Finset.card_empty]
  rw [hsum]
  unfold largestKRankSum
  have hmem : R' ∈ (S.image Perm.len).powerset.filter (fun R => R.card ≤ k) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hsub, hcard⟩
  exact Finset.le_sup (f := fun R => Finset.sum R (fun r => (RankLevel S r).card)) hmem

/-- For `k = 1`, the sum of the `1` largest rank size equals `largestRank S`. -/
theorem largestKRankSum_one (S : Finset Perm) : largestKRankSum S 1 = largestRank S := by
  apply le_antisymm
  · unfold largestKRankSum
    apply Finset.sup_le
    intro R hR
    rw [Finset.mem_filter, Finset.mem_powerset] at hR
    have h01 : R.card = 0 ∨ R.card = 1 := by omega
    rcases h01 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      exact Nat.zero_le _
    · rcases Finset.card_eq_one.mp h1 with ⟨r, rfl⟩
      rw [Finset.sum_singleton]
      exact rankLevel_card_le_largestRank S r
  · unfold largestRank
    apply Finset.sup_le
    intro r hr
    have hmem : ({r} : Finset ℕ) ∈ (S.image Perm.len).powerset.filter (fun R => R.card ≤ 1) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.singleton_subset_iff.mpr hr, by simp⟩
    have hle := Finset.le_sup (f := fun R => Finset.sum R (fun r => (RankLevel S r).card)) hmem
    simpa [largestKRankSum] using hle

/-- A finite subset `S` of the permutation pattern poset is **`k`-Sperner** if every union
of `k` antichains in `S` has cardinality at most the sum of the `k` largest rank sizes of `S`. -/
def IsKSperner (S : Finset Perm) (k : ℕ) : Prop :=
  ∀ U : Finset Perm,
    (∃ A : Fin k → Finset Perm,
      (∀ i : Fin k, A i ⊆ S ∧ IsAntichain (A i)) ∧
      (∀ x : Perm, x ∈ U ↔ ∃ i : Fin k, x ∈ A i)) →
    U.card ≤ largestKRankSum S k

/-- A finite subset `S` of the permutation pattern poset is **strongly Sperner** if it is
`k`-Sperner for every `k ≥ 1`. -/
def IsStronglySperner (S : Finset Perm) : Prop :=
  ∀ k : ℕ, 1 ≤ k → IsKSperner S k

/-- `1`-Sperner is equivalent to Sperner. -/
theorem isKSperner_one_iff_isSperner (S : Finset Perm) :
    IsKSperner S 1 ↔ IsSperner S := by
  constructor
  · intro h1
    apply le_antisymm
    · apply width_le_of_forall_antichain
      intro B hB hanti
      have hcard := h1 B ⟨fun _ => B, fun _ => ⟨hB, hanti⟩, fun x =>
        ⟨fun hx => ⟨⟨0, Nat.zero_lt_one⟩, hx⟩, fun ⟨_, hx⟩ => hx⟩⟩
      rwa [largestKRankSum_one] at hcard
    · exact largestRank_le_width S
  · intro hsp U ⟨A, hA, hU⟩
    rw [largestKRankSum_one]
    have hEq : U = A ⟨0, Nat.zero_lt_one⟩ := by
      ext x
      rw [hU]
      constructor
      · rintro ⟨i, hi⟩
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        exact hi0 ▸ hi
      · intro hx
        exact ⟨⟨0, Nat.zero_lt_one⟩, hx⟩
    rw [hEq, ← hsp]
    exact card_le_width_of_antichain (hA ⟨0, Nat.zero_lt_one⟩).1 (hA ⟨0, Nat.zero_lt_one⟩).2

/-- Every strongly Sperner finite subset of the permutation pattern poset is Sperner. -/
theorem IsStronglySperner.isSperner {S : Finset Perm} (h : IsStronglySperner S) :
    IsSperner S :=
  (isKSperner_one_iff_isSperner S).mp (h 1 (le_refl 1))

/-- Any non-Sperner finite subset is also not strongly Sperner. -/
theorem not_stronglySperner_of_not_sperner {S : Finset Perm} (h : ¬ IsSperner S) :
    ¬ IsStronglySperner S :=
  fun hs => h hs.isSperner

/-- `[213, 2574613]` is not strongly Sperner. -/
theorem not_stronglySperner_interval7 : ¬ IsStronglySperner (Interval σ₇ τ₇) :=
  not_stronglySperner_of_not_sperner not_sperner_interval7

/-- **Refutation of both parts of McNamara–Steingrímsson (2015) Question 9.5**:
Not every interval in the classical permutation pattern poset is Sperner or strongly Sperner. -/
theorem mcnamara_steingrimsson_Q9_5_strongly_sperner_false :
    ∃ σ τ : Perm, σ ≤ τ ∧ ¬ IsSperner (Interval σ τ) ∧ ¬ IsStronglySperner (Interval σ τ) :=
  ⟨σ₇, τ₇, sigma7_le_tau7, not_sperner_interval7, not_stronglySperner_interval7⟩

/-- Every member of the infinite family `tau k` (`k ≥ 1`) has a principal downset that is
not strongly Sperner. -/
theorem family_not_stronglySperner (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsStronglySperner (Downset (tau k)) :=
  not_stronglySperner_of_not_sperner (family_not_sperner k hk)

end PatternPoset
