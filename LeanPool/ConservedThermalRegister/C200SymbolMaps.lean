/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WordDecoder

/-! # Actual finite node and retained-message embeddings, without choice or abstract inversion
Both maps use the published finite arrays: binary word order for outer nodes and a linear
pass through the 2q raw candidate positions for the retained symbols. -/

@[expose] public section

namespace C200.Coding.Resource.Binary
open Polynomial
/-- No duplicate is produced by the bit-extension enumeration. -/
theorem alphabet_nodup (w : ℕ) : (alphabet w).Nodup := by
  induction w with
  | zero => simp [alphabet]
  | succ w
    ih =>
    have hinj (c : Bit) : Function.Injective (fun a : Word w => a.push c) := by
      intro a b h
      simpa using congrArg Vector.pop h
    apply List.nodup_append.mpr
    refine ⟨ih.map (hinj 0), ih.map (hinj 1), ?_⟩
    intro a ha b hb h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    have := congrArg (fun p : Word (w + 1) => p[w]) h
    simp at this
/-- Native index of a word in the full explicit word alphabet. -/
def wordRank {w : ℕ} (a : Word w) : Fin (2 ^ w) :=
  ⟨(alphabet w).idxOf a, (alphabet_length w) ▸ List.idxOf_lt_length_of_mem (mem_alphabet a)⟩
/-- Word lookup at an explicit alphabet index. -/
def wordAt {w : ℕ} (i : Fin (2 ^ w)) : Word w :=
  (alphabet w)[i.val]'(by rw [alphabet_length]; exact i.isLt)
/-- Every binary residue has a unique native index. -/
theorem rank_word {w : ℕ} (i : Fin (2 ^ w)) : wordRank (wordAt i) = i :=
  by
  apply Fin.ext
  exact List.get_idxOf (alphabet_nodup w) ⟨i.val, by rw [alphabet_length]; exact i.isLt⟩
theorem word_rank {w : ℕ} (a : Word w) : wordAt (wordRank a) = a :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_alphabet a))
/-- Distinct RS evaluation points in a finite physical block. -/
def nodes {w n : ℕ} (space : n ≤ 2 ^ w) : Fin n ↪ Word w
    where
  toFun i := wordAt ⟨i.val, i.isLt.trans_le space⟩
  inj' := by
    intro i j eq
    have h := congrArg wordRank eq
    simp only [rank_word] at h
    exact Fin.ext (congrArg (fun x : Fin (2 ^ w) => x.val) h)
/-- Candidate indices listed in native ordinal order and filtered against the retained set. -/
def keptList {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) :=
  (List.finRange (2 * 2 ^ w)).filter fun i => decide (i ∈ S)
private theorem mem_kept {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) (i : Fin (2 * 2 ^ w)) :
    i ∈ keptList S ↔ i ∈ S := by simp [keptList, List.mem_finRange]
theorem kept_nodup {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) : (keptList S).Nodup :=
  (List.nodup_finRange _).filter _
theorem kept_length {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) : (keptList S).length = S.card :=
  by
  have eq : (keptList S).toFinset = S := by ext i; simp [mem_kept]
  rw [← List.toFinset_card_of_nodup (kept_nodup S), eq]
/-- Assign a field word to its ranked kept raw candidate, without an existence choice. -/
def keptMap {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) (room : 2 ^ w ≤ S.card) :
    Word w ↪ Fin (2 * 2 ^ w)
    where
  toFun
    a :=
    (keptList
        S)[(wordRank a).val]'(by rw [kept_length]; exact (wordRank a).isLt.trans_le room)
  inj' := by
    intro a b h
    have he : wordRank a = wordRank b := Fin.ext ((kept_nodup S).getElem_inj_iff.mp h)
    exact (word_rank a).symm.trans ((congrArg wordAt he).trans (word_rank b))
theorem kept_in {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) (room : 2 ^ w ≤ S.card) (a : Word w) :
    keptMap S room a ∈ S :=
  (mem_kept S _).mp (List.getElem_mem _)
/-- Decode a raw index by its first retained rank when this rank belongs to the field;
out-of-image hard decisions are mapped to zero, without invoking a hidden transmitted word. -/
def backMap {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) (i : Fin (2 * 2 ^ w)) : Word w :=
  let z := (keptList S).idxOf i
  if hz : z < 2 ^ w then wordAt ⟨z, hz⟩ else zeroWord w
theorem back_left {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) (room : 2 ^ w ≤ S.card) :
    Function.LeftInverse (backMap S) (keptMap S room) :=
  by
  intro a
  have hb : (wordRank a).val < (keptList S).length := by
    rw [kept_length]
    exact (wordRank a).isLt.trans_le room
  have h : (keptList S).idxOf (keptMap S room a) = (wordRank a).val :=
    List.get_idxOf (kept_nodup S) ⟨_, hb⟩
  simp [backMap, h, (wordRank a).isLt, word_rank]
end C200.Coding.Resource.Binary
