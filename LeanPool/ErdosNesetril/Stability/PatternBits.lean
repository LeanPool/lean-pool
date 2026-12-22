/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.ExtendPattern

/-! Encoding simple adjacency matrices for the small cycle extensions. -/

@[expose] public section

namespace EN.Stability

/-- Encode the Boolean vector with coordinate zero as the least significant bit. -/
def packBits : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, bits => (bits 0).toNat + 2 * packBits n (fun i => bits i.succ)

theorem packBits_lt (n : ℕ) (bits : Fin n → Bool) : packBits n bits < 2 ^ n := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    rw [packBits, pow_succ]
    have h := ih (fun i => bits i.succ)
    cases bits 0 <;> simp <;> omega

theorem testBit_packBits (n : ℕ) (bits : Fin n → Bool) (i : Fin n) :
    (packBits n bits).testBit i.val = bits i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [packBits]
      change Nat.testBit ((bits 0).toNat + 2 * packBits n (fun i => bits i.succ)) 0 = bits 0
      cases bits 0 <;> simp [Nat.add_mod]
    | succ j =>
      rw [packBits, Fin.val_succ, Nat.testBit_succ]
      have h :
          ((bits 0).toNat + 2 * packBits n (fun i => bits i.succ)) / 2 =
            packBits n (fun i => bits i.succ) := by
        cases bits 0
        · simp
        · simp
          omega
      rw [h]
      exact ih (fun i => bits i.succ) j

/-- The sorted pairs of distinct positions. -/
abbrev IndexedPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- On sorted pairs of a graph with at most seven active positions,
the pair index is injective and stays within the mask. -/
theorem pairIndex_spec_small (n : Fin 6) :
    (∀ p : IndexedPair (n.val + 2),
      LabelledPattern.pairIndex p.val.1 p.val.2 < (n.val + 2).choose 2) ∧
    Function.Injective
      (fun p : IndexedPair (n.val + 2) => LabelledPattern.pairIndex p.val.1 p.val.2) := by
  revert n
  decide

/-- For each undirected adjacency bit, identify the sorted pair recorded there. -/
def labeledBit {n : ℕ} (adj : Fin n → Fin n → Bool) (b : Fin (n.choose 2)) : Bool :=
  decide (∃ p : IndexedPair n, LabelledPattern.pairIndex p.val.1 p.val.2 = b.val ∧
    adj p.val.1 p.val.2 = true)

/-- Encode a symmetric loopless adjacency matrix using the bit positions of
Definition 3.1. -/
def encodeMask {n : ℕ} (adj : Fin n → Fin n → Bool) : Fin (2 ^ (n.choose 2)) :=
  ⟨packBits _ (labeledBit adj), packBits_lt _ _⟩

theorem encodeMask_correct {n : Fin 6}
    (adj : Fin (n.val + 2) → Fin (n.val + 2) → Bool)
    (hs : ∀ i j, adj i j = adj j i) (hl : ∀ i, adj i i = false) (i j : Fin (n.val + 2)) :
    ((i != j) && (encodeMask adj).val.testBit (LabelledPattern.pairIndex i j)) = adj i j := by
  have hcomm (i j : Fin (n.val + 2)) :
      LabelledPattern.pairIndex i j = LabelledPattern.pairIndex j i := by
    simp [LabelledPattern.pairIndex, min_comm, max_comm]
  have hord (i j : Fin (n.val + 2)) (h : i < j) :
      (encodeMask adj).val.testBit (LabelledPattern.pairIndex i j) = adj i j := by
    let p : IndexedPair (n.val + 2) := ⟨(i, j), h⟩
    let b : Fin ((n.val + 2).choose 2) :=
      ⟨LabelledPattern.pairIndex i j, (pairIndex_spec_small n).1 p⟩
    change (packBits _ (labeledBit adj)).testBit b.val = adj i j
    rw [testBit_packBits]
    unfold labeledBit
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨q, heq, hq⟩
      have hqp : q = p := (pairIndex_spec_small n).2 heq
      subst q
      exact hq
    · intro htrue
      exact ⟨p, rfl, htrue⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hord i j hij]
  · simp [hl]
  · rw [hcomm, hord j i hji, hs j i]
    simp [hji.ne']

end EN.Stability
