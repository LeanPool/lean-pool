/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PartialCancellation

/-!
# Proper right tails of turn outputs

Aligned periodic cancellation consumes more than the initial segment outside
the source's short right tail. The second triangle only shortens the surviving
right context further. No canonical-form construction is assumed here.
-/

@[expose] public section

namespace ART

/-- A long enough aligned inverse tail forces the final right context to be
a proper suffix of the prescribed short periodic tail, even when the full
cancellation extends into the correction sides or outside contexts. -/
theorem right_context_proper_suffix_of_aligned_periodic_tails
    {α : Type*} [DecidableEq α] (A B : FreeGroup α)
    (L U Y R a a₁ P E Q X : List (α × Bool))
    (ha : 0 < a.length) (ha₁ : a₁ <+: a)
    (N m J : ℕ) (hm : 0 < m) (hmN : m ≤ N)
    (hleft : A.toWord = L ++ U ++ FreeGroup.invRev Y)
    (hright : B.toWord = Y ++ (List.replicate N a).flatten ++ a₁ ++ R)
    (hU : FreeGroup.invRev U <+: (List.replicate J a).flatten)
    (hUlong : (N - m) * a.length < U.length)
    (hA : A.toWord = P ++ X)
    (hB : B.toWord = FreeGroup.invRev X ++ E ++ Q)
    (hred : FreeGroup.IsReduced (P ++ E ++ Q)) :
    Q <:+ (List.replicate m a).flatten ++ a₁ ++ R ∧
      Q.length < ((List.replicate m a).flatten ++ a₁ ++ R).length := by
  have hV : (List.replicate N a).flatten ++ a₁ <+:
      (List.replicate (N + 1) a).flatten := by
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr ha₁
  have hcancel := cancellation_length_ge_aligned_periodic_tails A B L U Y
    ((List.replicate N a).flatten ++ a₁) R a P (E ++ Q) X hleft
      (by simpa only [List.append_assoc] using hright) J (N + 1) hU hV hA
      (by simpa only [List.append_assoc] using hB)
      (by simpa only [List.append_assoc] using hred)
  have hlength (t : ℕ) : (List.replicate t a).flatten.length = t * a.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hsplitlen : N * a.length = (N - m) * a.length + m * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hmN]
  have hmpos : 0 < m * a.length := Nat.mul_pos hm ha
  have hVlong : (N - m) * a.length <
      ((List.replicate N a).flatten ++ a₁).length := by
    rw [List.length_append, hlength, hsplitlen]
    omega
  have hXlong : Y.length + (N - m) * a.length < X.length := by
    have hmin : (N - m) * a.length <
        min U.length ((List.replicate N a).flatten ++ a₁).length :=
      lt_min hUlong hVlong
    omega
  have hsplit : (List.replicate N a).flatten =
      (List.replicate (N - m) a).flatten ++ (List.replicate m a).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hmN]
  have hS : (List.replicate m a).flatten ++ a₁ ++ R <:+ B.toWord := by
    refine ⟨Y ++ (List.replicate (N - m) a).flatten, ?_⟩
    simp only [hright, hsplit, List.append_assoc]
  apply right_context_proper_suffix_of_cancellation_length B X E Q
    ((List.replicate m a).flatten ++ a₁ ++ R) hB hS
  have hBlen := congrArg List.length hright
  simp only [List.length_append, hlength] at hBlen ⊢
  omega

/-- The source's two choices of m supply precisely the strict length needed
for its proper-suffix conclusion. The strict first-triangle loss makes the
boundary k=n−1 valid with m=14. -/
theorem turn_tail_length_bounds (d N n k ulen : ℕ)
    (hN : 30 ≤ N) (hk : k < n + 15)
    (hfirst : (N + n - k) * d < ulen + 15 * d) :
    (k < n → (N - 14) * d < ulen) ∧
      (n ≤ k → (N - (15 + k - n)) * d < ulen) := by
  constructor
  · intro hkn
    have hmul := Nat.mul_le_mul_right d (show N - 14 + 15 ≤ N + n - k by omega)
    rw [Nat.add_mul] at hmul
    omega
  · intro hnk
    have hindex : N + n - k = (N - (15 + k - n)) + 15 := by omega
    rw [hindex, Nat.add_mul] at hfirst
    omega

/-- The proper right tail in the turn lemma, with both source exponent
branches explicit. It applies to any actual full second cancellation and its
final triangle context Q. -/
theorem turn_right_context_proper_suffix {α : Type*} [DecidableEq α]
    (A B : FreeGroup α) (L U Y R a a₁ P E Q X : List (α × Bool))
    (ha : 0 < a.length) (ha₁ : a₁ <+: a)
    (N n k J : ℕ) (hN : 30 ≤ N) (hk : k < n + 15)
    (hleft : A.toWord = L ++ U ++ FreeGroup.invRev Y)
    (hright : B.toWord = Y ++ (List.replicate N a).flatten ++ a₁ ++ R)
    (hU : FreeGroup.invRev U <+: (List.replicate J a).flatten)
    (hfirst : (N + n - k) * a.length < U.length + 15 * a.length)
    (hA : A.toWord = P ++ X)
    (hB : B.toWord = FreeGroup.invRev X ++ E ++ Q)
    (hred : FreeGroup.IsReduced (P ++ E ++ Q)) :
    (k < n ∧ Q <:+ (List.replicate 14 a).flatten ++ a₁ ++ R ∧
      Q.length < ((List.replicate 14 a).flatten ++ a₁ ++ R).length) ∨
    (n ≤ k ∧ Q <:+ (List.replicate (15 + k - n) a).flatten ++ a₁ ++ R ∧
      Q.length < ((List.replicate (15 + k - n) a).flatten ++ a₁ ++ R).length) := by
  obtain ⟨hsmall, hlarge⟩ := turn_tail_length_bounds a.length N n k U.length hN hk hfirst
  by_cases hkn : k < n
  · left
    exact ⟨hkn, right_context_proper_suffix_of_aligned_periodic_tails
      A B L U Y R a a₁ P E Q X ha ha₁ N 14 J (by omega) (by omega)
        hleft hright hU (hsmall hkn) hA hB hred⟩
  · right
    have hnk : n ≤ k := by omega
    exact ⟨hnk, right_context_proper_suffix_of_aligned_periodic_tails
      A B L U Y R a a₁ P E Q X ha ha₁ N (15 + k - n) J (by omega) (by omega)
        hleft hright hU (hlarge hnk) hA hB hred⟩

end ART
