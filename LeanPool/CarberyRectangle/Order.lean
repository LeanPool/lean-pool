/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev

/-! The digit order on either axis, from the last paragraph of the proof.
Mathlib's `finFunctionFinEquiv` reads ternary digits from least to most significant. -/

@[expose] public section

namespace Carbery.Order

private theorem close_of_common_tail {n k : ℕ} (hk : k ≤ n)
    (f g : Fin n → Fin 3) (agree : ∀ i, k ≤ i.val → f i = g i) :
    (finFunctionFinEquiv f).val + 1 ≤ (finFunctionFinEquiv g).val + 3 ^ k := by
  induction n with
  | zero =>
    have e : k = 0 := by omega
    subst k
    have := (finFunctionFinEquiv f).isLt
    simp at this
    omega
  | succ n ih =>
    by_cases h : k = n + 1
    · subst k
      have := (finFunctionFinEquiv f).isLt
      omega
    have hkn : k ≤ n := by omega
    have hrec := ih hkn (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc)
      (fun i hi ↦ agree i.castSucc hi)
    have last := agree (Fin.last n) hkn
    simp only [finFunctionFinEquiv_apply] at hrec ⊢
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, last]
    omega

/-- A label's least significant digits are the reversed digits of its second coordinate.
The most significant digits are the ordinary digits of its first coordinate. -/
def label {F : Type*} {n : ℕ} (digits : F ≃ (Fin n → Fin 3)) :
    F × F ≃ Fin (3 ^ (n + n)) :=
  let rev : (Fin n → Fin 3) ≃ (Fin n → Fin 3) :=
    ⟨fun f i ↦ f i.rev, fun f i ↦ f i.rev, by intro; simp, by intro; simp⟩
  (Equiv.prodComm _ _).trans <|
    ((digits.trans rev).prodCongr digits).trans <|
      (Fin.appendEquiv n n).trans finFunctionFinEquiv

private theorem common_tail_span {n k : ℕ} (hk : k ≤ n) (f g : Fin n → Fin 3)
    (agree : ∀ i, k ≤ i.val → f i = g i) :
    max (finFunctionFinEquiv f).val (finFunctionFinEquiv g).val -
      min (finFunctionFinEquiv f).val (finFunctionFinEquiv g).val + 1 ≤ 3 ^ k := by
  have := close_of_common_tail hk f g agree
  have := close_of_common_tail hk g f (fun i hi ↦ (agree i hi).symm)
  omega

/-- Equality of the high first-coordinate digits places both indices in a block
of length `3 ^ (n + k)`, with no restriction on the second coordinate. -/
theorem high_block {F : Type*} {n k : ℕ} (digits : F ≃ (Fin n → Fin 3))
    (hk : k ≤ n) (s t : F × F) (h : ∀ i, k ≤ i.val → digits s.1 i = digits t.1 i) :
    max (label digits s).val (label digits t).val -
      min (label digits s).val (label digits t).val + 1 ≤ 3 ^ (n + k) := by
  apply common_tail_span (by omega)
  intro i
  refine Fin.addCases (fun j hj ↦ ?_) (fun j hj ↦ ?_) i
  · change n + k ≤ j.val at hj
    omega
  · change n + k ≤ n + j.val at hj
    exact (Fin.append_right _ _ _).trans ((h j (by omega)).trans (Fin.append_right _ _ _).symm)

/-- A common first coordinate and the same first `k` digits of the second coordinate
place both indices in a block of length `3 ^ (n - k)`. -/
theorem low_block {F : Type*} {n k : ℕ} (digits : F ≃ (Fin n → Fin 3))
    (hk : k ≤ n) (s t : F × F) (h₁ : s.1 = t.1)
    (h₂ : ∀ i, i.val < k → digits s.2 i = digits t.2 i) :
    max (label digits s).val (label digits t).val -
      min (label digits s).val (label digits t).val + 1 ≤ 3 ^ (n - k) := by
  apply common_tail_span (by omega)
  intro i
  refine Fin.addCases (fun j hj ↦ ?_) (fun j _ ↦ ?_) i
  · change n - k ≤ j.val at hj
    have hr : j.rev.val < k := by change n - (j.val + 1) < k; omega
    change Fin.append (fun i ↦ digits s.2 i.rev) (digits s.1) (Fin.castAdd n j) =
      Fin.append (fun i ↦ digits t.2 i.rev) (digits t.1) (Fin.castAdd n j)
    simpa only [Fin.append_left] using h₂ j.rev hr
  · exact (Fin.append_right _ _ _).trans ((congrArg (fun a ↦ digits a j) h₁).trans
        (Fin.append_right _ _ _).symm)

end Carbery.Order
