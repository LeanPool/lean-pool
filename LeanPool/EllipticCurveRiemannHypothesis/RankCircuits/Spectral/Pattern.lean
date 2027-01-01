/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Words

/-! # Patterns of subsets and stamps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Pattern

variable {K X I J C : Type} [Field K]

open scoped Classical in
/-- Total weight of the active word. -/
def accent (w : I → ℕ) (s r : I → Prop) :=
  ∑ᶠ i, if s i ∧ r i then w i else 0

open scoped Classical in
lemma accent_empty (w : I → ℕ) (r) :
    accent w (fun _ => False) r = 0 := by simp [accent]

open scoped Classical in
lemma accent_next [Finite I] (w : I → ℕ) (s r) (i : I) (hi : ¬ s i) :
    accent w (fun j => j = i ∨ s j) r =
      (if r i then w i else 0) + accent w s r := by
  let := Fintype.ofFinite I
  simp only [accent,finsum_eq_sum_of_fintype]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => if s j ∧ r j then w j else 0)
        (Finset.mem_univ i)]
  simp only [hi, or_false, true_and, false_and, ↓reduceIte, zero_add, Nat.add_left_cancel_iff]
  exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

open scoped Classical in
/-- The word `word x r` if `u r` holds, and `0` otherwise. -/
def stamp (x : I → X → K) (u : (I → Prop) → Prop) (r : I → Prop) : X → K :=
  if u r then word x r else 0

open scoped Classical in
/-- Pages: patch fastest, high-book index slowest. -/
def score (c : X → C) (h : J → X → K) (x : I → X → K) (u : (I → Prop) → Prop) :=
  overlays h (overlays (stamp x u) (patches _ c))

open scoped Classical in
private lemma word_swap [Finite I] {x y : I → X → K}
    (i : I) (h : ∀ j, j ≠ i → x j = y j) (one : y i = 1)
    (r : I → Prop) :
    word x r = (if r i then x i else 1) * word y r := by
  let := Fintype.ofFinite I
  simp only [word,finprod_eq_prod_of_fintype]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => if r j then y j else 1) (Finset.mem_univ i)]
  simp only [one,ite_self,one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [h _ (Finset.mem_erase.mp hj).1]

open scoped Classical in
/-- The pairs `r` with `u r` and `accent w s r = n`. -/
def slice (w : I → ℕ) (u : (I → Prop) → Prop) (s : I → Prop) (n : ℕ) (r : I → Prop) : Prop :=
  u r ∧ accent w s r = n

open scoped Classical in
/-- The sets `r` with `u r` and `r i`. -/
def through (i : I) (u : (I → Prop) → Prop) (r : I → Prop) : Prop := u r ∧ r i
open scoped Classical in
/-- The sets `r` with `u r` and not `r i`. -/
def away (i : I) (u : (I → Prop) → Prop) (r : I → Prop) : Prop := u r ∧ ¬r i

open scoped Classical in
lemma stamp_swap [Finite I] {x y : I → X → K}
    (i : I) (h : ∀ j, j ≠ i → x j = y j) (one : y i = 1)
    {w : I → ℕ} {s t : I → Prop} {d : ℕ}
    (shift : ∀ r, accent w t r = (if r i then d else 0) + accent w s r)
    (u : (I → Prop) → Prop) (n) (r : I → Prop) :
    stamp x (slice w u t n) r =
      stamp y (slice w (away i u) s n) r +
      (if d ≤ n then x i else 0) * stamp y (slice w (through i u) s (n-d)) r := by
  simp only [stamp,slice,through,away,shift,word_swap i h one r]
  by_cases m : r i
  · by_cases l : d ≤ n
    · have e : d + accent w s r = n ↔ accent w s r = n - d := by omega
      simp [m,l,e,mul_ite]
    · have e : d + accent w s r ≠ n := by omega
      simp [m,l,e]
  · simp [m]

end OAI.NumberTheory.RankCircuits.Spectral.Pattern
