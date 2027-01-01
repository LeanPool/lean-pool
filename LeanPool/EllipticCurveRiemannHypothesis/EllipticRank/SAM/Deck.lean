/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Balance

/-! # Decks: write, cap and get -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally

variable {G : Scale}
variable {I J K : Obj.{0}} {n : ℕˢ}

/-- Random history. `cap` keeps prefix, `refresh` for averaging
over fresh randomness at a slot. -/
abbrev Deck (n : ℕˢ) (J : Obj.{0}) := HFin n ⟶ᵢ J

namespace Deck

open scoped Classical in
/-- The deck `x` with its entry at position `t` replaced by `j`. -/
@[internal] def write (x : Deck n J) (t : ℕˢ) (j : J) : Deck n J :=
  ★(fun i => if i.val = t then j else x i)
open scoped Classical in
/-- The deck `x` truncated at `t`: entries before `t` are kept and the rest are replaced by `j₀`. -/
@[internal] def cap (j₀ : J) (x : Deck n J) (t : ℕˢ) : Deck n J :=
  ★(fun i => if i.val < t then x i else j₀)
open scoped Classical in
/-- The entry of the deck `x` at position `t`, or `j₀` when `t` is out of range. -/
@[internal] def get (j₀ : J) (x : Deck n J) (t : ℕˢ) : J :=
  ★(if h : t < n then x ⟨t,h⟩ else j₀)

open scoped Classical in
@[simp] theorem cap_write (j₀ : J) (x : Deck n J) (t : ℕˢ) (j : J) :
    cap j₀ (write x t j) t = cap j₀ x t := by
  standardize; funext i; grind

open scoped Classical in
@[simp] theorem get_write (j₀ : J) (x : Deck n J) {t : ℕˢ} (h : t < n) (j : J) :
    get j₀ (write x t j) t = j := by standardize with h; simp [h]

open scoped Classical in
theorem write_get (j₀ : J) (x : Deck n J) (t : ℕˢ) :
    write x t (get j₀ x t) = x := by standardize; funext i; grind

open scoped Classical in
theorem cap_cap (j₀ : J) (x : Deck n J) {t s : ℕˢ} (h : t ≤ s) :
    cap j₀ (cap j₀ x s) t = cap j₀ x t := by
  standardize with h; funext i; grind

open scoped Classical in
theorem get_cap (j₀ : J) (x : Deck n J) {t s : ℕˢ} (h : t < s) :
    get j₀ (cap j₀ x s) t = get j₀ x t := by
  standardize with h; split_ifs <;> simp_all

open scoped Classical in
theorem get_write_ne (j₀ : J) (x : Deck n J) {t s : ℕˢ} (h : t ≠ s) (j : J) :
    get j₀ (write x s j) t = get j₀ x t := by standardize with h; split_ifs <;> simp_all

open scoped Classical in
theorem refresh [Testable (Deck n J)] [Testable J] [Nonempty J]
    (t : ℕˢ) (f : Deck n J → G.R) (lf : Legal f := by legal) :
    ravg f = ravg fun x => ravg fun j => f (write x t j) := by
  rcases lt_or_ge t n with h|h
  · let j : J := Classical.ofNonempty
    exact ravg_refresh (fun x => get j x t) _ (by
      generalize j = k
      standardize with h; intro x _; funext i; grind)
      (fun x => get_write _ x h) _
  have w (x : Deck n J) j : write x t j = x := by standardize with h; funext i; grind
  simp [w]

end Deck

end OAI.NumberTheory.EllipticRank.SAM
