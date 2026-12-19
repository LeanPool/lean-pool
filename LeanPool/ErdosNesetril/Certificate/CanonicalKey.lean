/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.Canonical
public import LeanPool.ErdosNesetril.Certificate.Input

/-! The serialized key determines the canonical pattern, with the same mask
and pair numbering as the independent generator. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

local notation "pairIndex" => LabelledPattern.pairIndex

theorem pairIndex_surj_small (n : Fin 6) :
    ∀ b : Fin ((n.val + 2).choose 2), ∃ p : Stability.IndexedPair (n.val + 2),
      pairIndex p.val.1 p.val.2 = b.val := by
  revert n
  decide

/-- Identify active pairs in increasing order with their consecutive indices. -/
noncomputable def pairIndexEquiv (n : Fin 6) :
    Stability.IndexedPair (n.val + 2) ≃ Fin ((n.val + 2).choose 2) :=
  Equiv.ofBijective
    (fun p => ⟨pairIndex p.val.1 p.val.2, (Stability.pairIndex_spec_small n).1 p⟩)
    ⟨fun _ _ h => (Stability.pairIndex_spec_small n).2 (congrArg Fin.val h),
      fun b => (pairIndex_surj_small n b).imp fun _ h => Fin.ext h⟩

private theorem packBits_eq_sum (m : ℕ) (bits : Fin m → Bool) :
    Stability.packBits m bits = ∑ b : Fin m, if bits b then 2 ^ b.val else 0 := by
  induction m with
  | zero => simp [Stability.packBits]
  | succ m ih =>
    rw [Stability.packBits, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', mul_ite, mul_zero]
    cases bits 0 <;> simp

private theorem reconstruct_mask (m : ℕ) (x : Fin (2 ^ m)) :
    (∑ b : Fin m, if x.val.testBit b.val then 2 ^ b.val else 0) = x.val := by
  rw [← packBits_eq_sum]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < m
  · exact Stability.testBit_packBits m (fun b => x.val.testBit b.val) ⟨i, h⟩
  · have hm : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow ((Stability.packBits_lt m _).trans_le hm),
      Nat.testBit_lt_two_pow (x.isLt.trans_le hm)]

/-- The graph mask computed by the identity permutation is the stored mask. -/
theorem key_mask_refl {n : Fin 6} (T : LabelledPattern (n.val + 2)) :
    (∑ i, ∑ j, if i < j ∧ T.adjacent i j = true then 2 ^ pairIndex i j else 0) = T.mask.val := by
  let f (p : Fin (n.val + 2) × Fin (n.val + 2)) :=
    if T.adjacent p.1 p.2 then 2 ^ pairIndex p.1 p.2 else 0
  simp only [ite_and]
  rw [← Fintype.sum_prod_type (fun p : Fin (n.val + 2) × Fin (n.val + 2) =>
    if p.1 < p.2 then f p else 0)]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rw [← reconstruct_mask ((n.val + 2).choose 2) T.mask]
  apply Fintype.sum_equiv (pairIndexEquiv n)
  intro p
  change f p.val = if T.mask.val.testBit (pairIndex p.val.1 p.val.2) then
    2 ^ pairIndex p.val.1 p.val.2 else 0
  simp [f, LabelledPattern.adjacent, ne_of_lt p.property]

/-- For the supported sizes, the active adjacency determines the stored mask. -/
theorem mask_eq_of_adj_eq {n : Fin 6} {S T : LabelledPattern (n.val + 2)}
    (h : S.adjacent = T.adjacent) : S.mask = T.mask := by
  apply Fin.ext
  rw [← key_mask_refl S, ← key_mask_refl T, h]

theorem key_refl {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (horder : pairIndex T.firstMark.1 T.firstMark.2 ≤ pairIndex T.secondMark.1 T.secondMark.2) :
    T.key (Equiv.refl _) =
      [T.mask.val, pairIndex T.firstMark.1 T.firstMark.2, pairIndex T.secondMark.1
        T.secondMark.2] ++
        List.ofFn (fun i => (T.leaves i).val) := by
  simp [LabelledPattern.key, min_eq_left horder, max_eq_right horder, key_mask_refl]

private theorem eq_of_key_refl {n : Fin 6} {S T : LabelledPattern (n.val + 2)}
    (hs : S.firstMark.1 < S.firstMark.2) (hs' : S.secondMark.1 < S.secondMark.2)
    (hsort : pairIndex S.firstMark.1 S.firstMark.2 ≤ pairIndex S.secondMark.1 S.secondMark.2)
    (ht : T.firstMark.1 < T.firstMark.2) (ht' : T.secondMark.1 < T.secondMark.2)
    (htort : pairIndex T.firstMark.1 T.firstMark.2 ≤ pairIndex T.secondMark.1 T.secondMark.2)
    (heq : S.key (Equiv.refl _) = T.key (Equiv.refl _)) : S = T := by
  rw [key_refl S hsort, key_refl T htort] at heq
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
  obtain ⟨hm, hp, hq, hl⟩ := heq
  have hp' : S.firstMark = T.firstMark :=
    congrArg Subtype.val ((Stability.pairIndex_spec_small n).2
      (show pairIndex (⟨S.firstMark, hs⟩ : Stability.IndexedPair _).val.1
          (⟨S.firstMark, hs⟩ : Stability.IndexedPair _).val.2 =
        pairIndex (⟨T.firstMark, ht⟩ : Stability.IndexedPair _).val.1
          (⟨T.firstMark, ht⟩ : Stability.IndexedPair _).val.2 from hp))
  have hq' : S.secondMark = T.secondMark :=
    congrArg Subtype.val ((Stability.pairIndex_spec_small n).2
      (show pairIndex (⟨S.secondMark, hs'⟩ : Stability.IndexedPair _).val.1
          (⟨S.secondMark, hs'⟩ : Stability.IndexedPair _).val.2 =
        pairIndex (⟨T.secondMark, ht'⟩ : Stability.IndexedPair _).val.1
          (⟨T.secondMark, ht'⟩ : Stability.IndexedPair _).val.2 from hq))
  have hl' : S.leaves = T.leaves :=
    funext fun i => Fin.ext (congrFun (List.ofFn_injective hl) i)
  cases S
  cases T
  congr
  exact Fin.ext hm

/-- The canonicalization is the identity on data satisfying Definition 3.1. -/
theorem canonicalData_eq_self {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (hT : T.valid) : canonicalData T = T := by
  obtain ⟨hs, hc, hp, hep, hq, heq, hord, hmin⟩ := hT
  obtain ⟨_, _, hp', _, hq', _, hord', _⟩ := canonicalData_valid T hs hc hep heq
  apply eq_of_key_refl hp' hq' hord' hp hq hord
  unfold canonicalData
  rw [relabel_key, Equiv.trans_refl]
  exact le_antisymm (canonicalPerm_min T _) (hmin (canonicalPerm T))

/-- The text certificate's tuple of graph mask, ordered marks and leaf counts. -/
def serialize (K : Pattern) : PatternKey :=
  ⟨K.val.1.val + 2, K.data.mask.val,
    pairIndex K.data.firstMark.1 K.data.firstMark.2,
    pairIndex K.data.secondMark.1 K.data.secondMark.2,
    Array.ofFn fun i => (K.data.leaves i).val⟩

/-- Equality of certificate keys is equality of canonical patterns. -/
theorem serialize_injective : Function.Injective serialize := by
  rintro ⟨⟨n, T⟩, hT⟩ ⟨⟨m, S⟩, hS⟩ h
  have hsize := congrArg PatternKey.activeSize h
  change n.val + 2 = m.val + 2 at hsize
  have hnm : n = m := Fin.ext (Nat.add_right_cancel hsize)
  subst m
  have hm := congrArg PatternKey.mask h
  have hp := congrArg PatternKey.firstMark h
  have hq := congrArg PatternKey.secondMark h
  have hl := congrArg (fun p => p.leaves.toList) h
  change T.mask.val = S.mask.val at hm
  change pairIndex T.firstMark.1 T.firstMark.2 = pairIndex S.firstMark.1 S.firstMark.2 at hp
  change pairIndex T.secondMark.1 T.secondMark.2 = pairIndex S.secondMark.1 S.secondMark.2 at hq
  change (Array.ofFn fun i => (T.leaves i).val).toList =
    (Array.ofFn fun i => (S.leaves i).val).toList at hl
  simp only [Array.toList_ofFn] at hl
  obtain ⟨_, _, ht, _, ht', _, htord, _⟩ := hT
  obtain ⟨_, _, hs, _, hs', _, hsord, _⟩ := hS
  have hdata : T = S := by
    apply eq_of_key_refl ht ht' htord hs hs' hsord
    rw [key_refl T htord, key_refl S hsord, hm, hp, hq, hl]
  subst S
  rfl

end EN.Certificate
