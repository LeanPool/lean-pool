/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerCantorCenters

/-!
# Endpoint identifications in binary inverse-branch coding

Interior initial values determine every branch bit uniquely. At the upper
endpoint only the first bit is lost. At the lower endpoint the first true
bit identifies a level, after which the same upper-endpoint identification
occurs. These are the precise pairings used by the plane arches.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.BucketHandle

open MillerCantor

/-- The left branch fixes the lower endpoint. -/
theorem leftBranch_zero : leftBranch 0 = 0 := by
  apply Subtype.ext
  norm_num [leftBranch]

/-- The right branch sends the lower endpoint to the upper endpoint. -/
theorem rightBranch_zero : rightBranch 0 = 1 := by
  apply Subtype.ext
  norm_num [rightBranch]

/-- After one prefixed bit, coding continues with the tail and the new initial coordinate. -/
theorem binaryCoordinate_prepend (b : Bool) (s : ℕ → Bool) (t : I) (n : ℕ) :
    binaryCoordinate (n + 1) (prepend b s, t) =
      binaryCoordinate n (s, if b then rightBranch t else leftBranch t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if s n then rightBranch (binaryCoordinate (n + 1) (prepend b s, t))
      else leftBranch (binaryCoordinate (n + 1) (prepend b s, t))) = _
    rw [ih]
    rfl

/-- A zero prefix at initial value zero delays the remaining coordinates exactly. -/
theorem binaryCoordinate_zeroPrefix (n k : ℕ) (s : ℕ → Bool) :
    binaryCoordinate (n + k) (zeroPrefix n s, 0) = binaryCoordinate k (s, 0) := by
  induction n with
  | zero => simp [zeroPrefix]
  | succ n ih =>
    rw [zeroPrefix, show n + 1 + k = (n + k) + 1 by omega, binaryCoordinate_prepend]
    simpa only [Bool.false_eq_true, ite_false, leftBranch_zero] using ih

/-- All coordinates preceding the first nonzero branch stay at zero. -/
theorem binaryCoordinate_zeroPrefix_le {n k : ℕ} (s : ℕ → Bool) (hk : k ≤ n) :
    binaryCoordinate k (zeroPrefix n s, 0) = 0 := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [zeroPrefix, binaryCoordinate_prepend]
      simpa only [Bool.false_eq_true, ite_false, leftBranch_zero] using ih (by omega)

/-- A first true bit gives a run of zero coordinates. -/
theorem firstTrue_coordinates_zero {s : ℕ → Bool} {n : ℕ} (hn : FirstTrue s n)
    (k : ℕ) (hk : k ≤ n) : binaryCoordinate k (s, 0) = 0 := by
  conv_lhs => rw [hn.decomposition]
  exact binaryCoordinate_zeroPrefix_le _ hk

/-- After the first true bit, coding restarts from the upper endpoint. -/
theorem firstTrue_coordinates_after {s : ℕ → Bool} {n : ℕ} (hn : FirstTrue s n) (k : ℕ) :
    binaryCoordinate (n + 1 + k) (s, 0) =
      binaryCoordinate k ((fun j ↦ s (n + 1 + j)), 1) := by
  conv_lhs => rw [hn.decomposition]
  rw [show n + 1 + k = n + (k + 1) by omega, binaryCoordinate_zeroPrefix,
    binaryCoordinate_prepend]
  simp only [ite_true, rightBranch_zero]

/-- The coordinate after the first true bit is exactly one. -/
theorem firstTrue_coordinate_one {s : ℕ → Bool} {n : ℕ} (hn : FirstTrue s n) :
    binaryCoordinate (n + 1) (s, 0) = 1 := by
  simpa only [Nat.add_zero, binaryCoordinate] using firstTrue_coordinates_after hn 0

/-- The all-zero sequence codes the all-zero inverse-limit point. -/
theorem binaryCoordinate_zero_sequence (n : ℕ) :
    binaryCoordinate n ((fun _ ↦ false), 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [binaryCoordinate, Bool.false_eq_true, ite_false, ih] using leftBranch_zero

/-- Coding over an interior height is injective in its binary sequence. -/
theorem binaryCoding_injective_interior {s r : ℕ → Bool} {t : I}
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1) (he : binaryCoding (s, t) = binaryCoding (r, t)) : s = r := by
  funext n
  apply branch_tag_unique (binaryCoordinate_interior n s ht).2
    (binaryCoordinate_interior n r ht).2
  exact congrArg (fun x : Space ↦ x.val (n + 1)) he

/-- From initial height one, the first coordinate is the midpoint independently of the bit. -/
theorem binaryCoordinate_one_first (s : ℕ → Bool) : binaryCoordinate 1 (s, 1) = midpoint := by
  apply Subtype.ext
  cases hs : s 0 <;> norm_num [binaryCoordinate, hs, leftBranch, rightBranch, midpoint]

/-- All later coordinates starting from height one are interior. -/
theorem binaryCoordinate_one_interior (s : ℕ → Bool) (n : ℕ) :
    0 < (binaryCoordinate (n + 1) (s, 1) : ℝ) ∧
      (binaryCoordinate (n + 1) (s, 1) : ℝ) < 1 := by
  induction n with
  | zero => rw [binaryCoordinate_one_first]; norm_num [midpoint]
  | succ n ih => exact branch_interior (s (n + 1)) ih

/-- At height one, equality loses precisely the first bit. -/
theorem binaryCoding_one_eq_iff (s r : ℕ → Bool) :
    binaryCoding (s, 1) = binaryCoding (r, 1) ↔ ∀ n, s (n + 1) = r (n + 1) := by
  constructor
  · intro he n
    apply branch_tag_unique (binaryCoordinate_one_interior s n).2
      (binaryCoordinate_one_interior r n).2
    exact congrArg (fun x : Space ↦ x.val (n + 2)) he
  · intro h
    have he (n : ℕ) : binaryCoordinate (n + 1) (s, 1) = binaryCoordinate (n + 1) (r, 1) := by
      induction n with
      | zero => rw [binaryCoordinate_one_first, binaryCoordinate_one_first]
      | succ n ih =>
        change (if s (n + 1) then rightBranch (binaryCoordinate (n + 1) (s, 1))
          else leftBranch (binaryCoordinate (n + 1) (s, 1))) = _
        rw [h n, ih]
        rfl
    apply Subtype.ext
    funext n
    cases n with
    | zero => rfl
    | succ n => exact he n

/-- Equal lower-endpoint codes with first true bits have the same first-true index. -/
theorem firstTrue_eq_of_binaryCoding_zero_eq {s r : ℕ → Bool} {n m : ℕ}
    (hs : FirstTrue s n) (hr : FirstTrue r m)
    (he : binaryCoding (s, 0) = binaryCoding (r, 0)) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · have hh := congrArg (fun x : Space ↦ x.val (n + 1)) he
    change binaryCoordinate (n + 1) (s, 0) = binaryCoordinate (n + 1) (r, 0) at hh
    rw [firstTrue_coordinate_one hs, firstTrue_coordinates_zero hr _ (by omega)] at hh
    exact False.elim (one_ne_zero hh)
  · exact h
  · have hh := congrArg (fun x : Space ↦ x.val (m + 1)) he
    change binaryCoordinate (m + 1) (s, 0) = binaryCoordinate (m + 1) (r, 0) at hh
    rw [firstTrue_coordinate_one hr, firstTrue_coordinates_zero hs _ (by omega)] at hh
    exact False.elim (zero_ne_one hh)

/-- Equal codes at zero cannot pair a first-true sequence with the exceptional sequence. -/
theorem binaryCoding_zero_ne_exceptional {s : ℕ → Bool} {n : ℕ} (hs : FirstTrue s n) :
    binaryCoding (s, 0) ≠ binaryCoding ((fun _ ↦ false), 0) := by
  intro he
  have hh := congrArg (fun x : Space ↦ x.val (n + 1)) he
  change binaryCoordinate (n + 1) (s, 0) = binaryCoordinate (n + 1) ((fun _ ↦ false), 0) at hh
  rw [firstTrue_coordinate_one hs, binaryCoordinate_zero_sequence] at hh
  exact one_ne_zero hh

/-- Within one first-true level, zero-endpoint equality is the upper-endpoint tail pairing. -/
theorem binaryCoding_zero_eq_iff_tail {s r : ℕ → Bool} {n : ℕ}
    (hs : FirstTrue s n) (hr : FirstTrue r n) :
    binaryCoding (s, 0) = binaryCoding (r, 0) ↔
      binaryCoding ((fun k ↦ s (n + 1 + k)), 1) =
        binaryCoding ((fun k ↦ r (n + 1 + k)), 1) := by
  constructor
  · intro he
    apply Subtype.ext
    funext k
    change binaryCoordinate k ((fun j ↦ s (n + 1 + j)), 1) =
      binaryCoordinate k ((fun j ↦ r (n + 1 + j)), 1)
    have hh := congrArg (fun x : Space ↦ x.val (n + 1 + k)) he
    change binaryCoordinate (n + 1 + k) (s, 0) = binaryCoordinate (n + 1 + k) (r, 0) at hh
    simpa only [firstTrue_coordinates_after hs, firstTrue_coordinates_after hr] using hh
  · intro he
    apply Subtype.ext
    funext k
    by_cases hk : k ≤ n
    · exact (firstTrue_coordinates_zero hs k hk).trans (firstTrue_coordinates_zero hr k hk).symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ k by omega)
      change binaryCoordinate (n + 1 + j) (s, 0) = binaryCoordinate (n + 1 + j) (r, 0)
      rw [firstTrue_coordinates_after hs, firstTrue_coordinates_after hr]
      exact congrArg (fun x : Space ↦ x.val j) he

end TopologyByExample.BucketHandle
