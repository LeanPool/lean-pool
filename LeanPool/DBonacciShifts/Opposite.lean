/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Triple

/-!
# Reversing the order in substitution images

Reading a finite right-conjugate window inside any sufficiently large prefix.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

/-- Iterate the substitution with the order in each image reversed. -/
def revBlock (d : ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | r + 1, x => (if x + 1 < d then revBlock d r (x + 1) else []) ++ revBlock d r 0

/-- Apply the reversed substitution r times to a word. -/
def revMap (d r : ℕ) (xs : List ℕ) := xs.flatMap (revBlock d r)

theorem rev_sum (r : ℕ) (u v : List ℕ) : revMap d r (u ++ v) =
    revMap d r u ++ revMap d r v := List.flatMap_append

theorem rev_letter (r a : ℕ) : block d r a ++ stem d r = stem d r ++ revBlock d r a := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [block, subst, stem, revBlock]
    by_cases h : a + 1 < d
    · simp only [ite_true, h, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rw [ih 0, ← List.append_assoc (block d r (a + 1)), ih (a + 1), List.append_assoc]
    · simp only [ite_false, h, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append,
        List.append_assoc]
      rw [ih 0]

theorem rev_len (d r a : ℕ) : (revBlock d r a).length = (block d r a).length := by
  have h := congrArg List.length (rev_letter (d := d) r a)
  simp only [List.length_append] at h
  omega

theorem conjugate (r : ℕ) (v : List ℕ) :
    v.flatMap (block d r) ++ stem d r = stem d r ++ revMap d r v := by
  induction v with
  | nil => simp [revMap]
  | cons a v ih =>
    rw [List.flatMap_cons, List.append_assoc, ih, ← List.append_assoc, rev_letter]
    simp only [List.append_assoc, revMap, List.flatMap_cons]

theorem rev_depth (r i a : ℕ) :
    revMap d r (revBlock d i a) = revBlock d (r + i) a := by
  induction i generalizing a with
  | zero => simp [revMap, revBlock]
  | succ i ih =>
    rw [revBlock, rev_sum, ih, Nat.add_succ r i, revBlock.eq_2 d a (r + i)]
    split
    · rw [ih]
    · rfl

theorem rev_prefix {x y : List ℕ} (r : ℕ) (p : x <+: y) :
    revMap d r x <+: revMap d r y := by
  obtain ⟨z, rfl⟩ := p
  exact ⟨_, (rev_sum _ _ _).symm⟩

/-- Length of a prefix expanded through r substitution steps. -/
def base (d r : ℕ) (z : List ℕ) := (z.flatMap (block d r)).length

/-- The letter j positions after the expanded prefix. -/
def sample (d r j : ℕ) (z : List ℕ) := letterAt d (base d r z + j)

/-- The word xs occurs immediately after z in some finite block. -/
def Occ (d : ℕ) (z xs : List ℕ) : Prop := ∃ n, z ++ xs <+: block d n 0

variable {z xs : List ℕ}

theorem Occ.weaken {ys : List ℕ} (e : Occ d z xs) (p : ys <+: xs) : Occ d z ys := by
  obtain ⟨n, h⟩ := e
  exact ⟨n, (put z p).trans h⟩

theorem read (hd : 2 ≤ d) (e : Occ d z xs) (r j : ℕ)
    (h : j < (stem d r ++ revMap d r xs).length) :
    sample d r j z = (stem d r ++ revMap d r xs)[j]? := by
  obtain ⟨n, pre⟩ := e
  let m := n + (base d r z + j)
  obtain ⟨u, hu⟩ := pre.trans (prefix_depth hd (show n ≤ m by unfold m; omega))
  have lt : base d r z + j < (block d (r + m) 0).length := by
    have := grow hd (r + m)
    unfold m at *
    omega
  unfold sample
  rw [stable hd lt, ← List.getElem?_append_left (l₂ := stem d r) lt, ← expand_depth, ← hu,
      List.append_assoc, List.flatMap_append, List.append_assoc, conjugate, rev_sum,
      ← List.append_assoc (stem d r)]
  unfold base
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left h]

theorem beyond (hd : 2 ≤ d) (e : Occ d z xs) (r k : ℕ)
    (h : k < (revMap d r xs).length) :
    sample d r (cut d r + k) z = (revMap d r xs)[k]? := by
  rw [read hd e _ _ (by simp [stem_length, h]), List.getElem?_append_right
    (by rw [stem_length]; omega), stem_length, Nat.add_sub_cancel_left]

end Multinacci.Probes
