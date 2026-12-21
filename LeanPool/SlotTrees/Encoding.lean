/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Main

/-!
# Bit complexity (§5, before optional contraction)

Use a common denominator and n numerators. The record consists of n
unary header bits followed by a stop bit, then n+1 fixed-width binary
words. Decoding the words recovers the actual capacity and every weight.
This is a bound on representation size, not on the runtime of the proof.
-/

@[expose] public section

namespace SlotTree
open Bins Finset Filter Topology
noncomputable section

/-- The fixed width used to encode the denominator and each item numerator. -/
def wordBits (n : ℕ) := 3 * n + 7

theorem denominator_lt {n : ℕ} (hn : 3 ≤ n) :
    denominator n ((n - 3) / 3) < 2 ^ wordBits n := by
  let k := (n - 3) / 3
  have maxExponent : n + 10 + (6 * k + 3) ≤ wordBits n := by unfold k wordBits; omega
  calc
    _ = (n + 1) * 576 * 2 ^ (6 * k + 3) := by unfold denominator k; ring
    _ < 2 ^ n * 2 ^ 10 * 2 ^ (6 * k + 3) := by
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
      apply lt_of_le_of_lt (Nat.mul_le_mul_right 576 (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self))
      exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) maxExponent

namespace Encoding

/-- Index zero is the capacity. The remaining fields are the numerators
in order of their labels. All fields are little-endian. -/
def fields {n : ℕ} (C : ℕ) (w : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) C w

/-- The bit at the given position in the fixed-width fields of the encoding. -/
def binary {n : ℕ} (C : ℕ) (w : Fin n → ℕ) (i : Fin ((n + 1) * wordBits n)) : Bool :=
  let a := finProdFinEquiv.symm i
  (BitVec.ofNat (wordBits n) (fields C w a.1)).getLsbD a.2.val

/-- The item count in unary followed by the fixed-width denominator and numerators. -/
def record {n : ℕ} (C : ℕ) (w : Fin n → ℕ) : List Bool :=
  List.replicate n true ++ false :: List.ofFn (binary C w)

theorem length {n C : ℕ} (w : Fin n → ℕ) :
    (record C w).length = (n + 1) * (3 * n + 8) := by
  simp only [record, List.length_append, List.length_replicate, List.length_cons,
    List.length_ofFn]
  unfold wordBits
  ring

theorem header {n C : ℕ} (w : Fin n → ℕ) :
    ((record C w).takeWhile id).length = n := by
  suffices ∀ (m : ℕ) (l : List Bool),
      ((List.replicate m true ++ false :: l).takeWhile id).length = m from this _ _
  intro m l
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ]

theorem field_bound {n C : ℕ} {w : Fin n → ℕ} (h : TwoThree C w)
    (bound : C < 2 ^ wordBits n) (i : Fin (n + 1)) :
    fields C w i < 2 ^ wordBits n := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [fields] using bound
  · simp only [fields, Fin.cons_succ]
    have := h j
    omega

/-- Reading every bit of a field recovers its natural number exactly. -/
theorem faithful {n C D : ℕ} {w v : Fin n → ℕ}
    (h : TwoThree C w) (g : TwoThree D v)
    (bc : C < 2 ^ wordBits n) (bd : D < 2 ^ wordBits n)
    (eq : record C w = record D v) : C = D ∧ w = v := by
  have data := List.ofFn_injective (List.cons.inj (List.append_cancel_left eq)).2
  have same (i : Fin (n + 1)) : fields C w i = fields D v i := by
    have H : BitVec.ofNat (wordBits n) (fields C w i) =
        BitVec.ofNat (wordBits n) (fields D v i) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have e := congrFun data (finProdFinEquiv (i, ⟨j, hj⟩))
      simpa only [binary, Equiv.symm_apply_apply] using e
    have hh := congrArg BitVec.toNat H
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (field_bound h bc i),
      Nat.mod_eq_of_lt (field_bound g bd i)] at hh
  exact ⟨by simpa [fields] using same 0, funext (fun i => by simpa [fields] using same i.succ)⟩

end Encoding

/-- The same witnesses have the prescribed optimum, both fractional
optima and a quadratic binary encoding. The enumeration only numbers
the labels; it imposes no restrictions on a packing. -/
theorem bit_complexity :
    (∀ᶠ n : ℕ in atTop,
      ∃ (I : Type) (_ : Fintype I) (C : ℕ) (w : I → ℕ) (e : Fin n ≃ I),
        Fintype.card I = n ∧ 0 < C ∧ TwoThree C w ∧ Function.Injective w ∧
        IsLeast {d | Packs C w d} (binCount n) ∧
        (∀ M : Model, IsLeast (Costs M C w) ((n : ℝ) / 3)) ∧
        C = denominator n ((n - 3) / 3) ∧ C < 2 ^ wordBits n ∧
        C.log2 + 1 ≤ 3 * n + 7 ∧ (∀ i, (w i).log2 + 1 ≤ 3 * n + 7) ∧
        (Encoding.record C (w ∘ e)).length = (n + 1) * (3 * n + 8) ∧
        (Encoding.record C (w ∘ e)).length ≤ 8 * n ^ 2) ∧
      Tendsto (fun n => ((binCount n : ℝ) - (n : ℝ) / 3) / F n) atTop (𝓝 (1 / 4)) := by
  refine ⟨?_, main_at.2⟩
  filter_upwards [main_at.1, eventually_ge_atTop 3] with n hn ge
  let C := denominator n ((n - 3) / 3)
  obtain ⟨I, hI, w, card, pos, range, inj, opt, cost⟩ := hn
  let e : Fin n ≃ I := (Fintype.equivFinOfCardEq card).symm
  have bound : C < 2 ^ wordBits n := denominator_lt ge
  refine ⟨I, hI, C, w, e, card, pos, range, inj, opt, cost, rfl, bound,
    (Nat.log2_lt pos.ne').mpr bound, ?_, Encoding.length _, ?_⟩
  · intro i
    have := range i
    exact (Nat.log2_lt (show w i ≠ 0 by omega)).mpr
      (show w i < 2 ^ wordBits n from lt_trans (by omega : w i < C) bound)
  · rw [Encoding.length]
    nlinarith

end
end SlotTree
