/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200KeptSelect

/-! # Exact metered bridges between the retained physical alphabet and the actual outer field
The input bit map is supplied by the expurgation algorithm. No uncosted calculation of
set rank, set cardinality, or inverse map is used by the two scanners. -/

@[expose] public section

namespace C200.Coding.InnerBits.Maps
open C200.Coding.Resource.Binary
/-- Coordinate wiring between a native field word and binary gate inputs. -/
def fieldBits {w : ℕ} (a : Word w) : List Bool :=
  a.toList.map (fun x => decide (x = 1))
@[simp]
theorem fieldBits_len {w : ℕ} (a : Word w) : (fieldBits a).length = w := by simp [fieldBits]
private theorem fieldBits_inj {w : ℕ} : Function.Injective (@fieldBits w) :=
  by
  intro a b eq
  have bi : Function.Injective (fun x : Bit => decide (x = 1)) :=
    by
    have two (x : Bit) : x = 0 ∨ x = 1 := by
      fin_cases x <;>
        first
        | exact Or.inl rfl
        | exact Or.inr rfl
    intro x y h;
    rcases two x with rfl | rfl <;> rcases two y with rfl | rfl <;>
      first
      | rfl
      | contradiction
  apply Vector.ext; intro i hi
  have he := congrArg (fun l : List Bool => l[i]?) eq
  simp only [fieldBits, List.getElem?_map, Vector.getElem?_toList] at he
  apply bi; simpa [hi] using he
private theorem idfit {w : ℕ} (i : Fin (2 * 2 ^ w)) : i.val < 2 ^ (w + 2) := by
  rw [pow_add]
  norm_num; nlinarith only [i.isLt, Nat.zero_le (2 ^ w)]
private theorem countFit (w : ℕ) : 2 * 2 ^ w < 2 ^ (w + 2) := by
  rw [pow_add]; norm_num
  have := Nat.two_pow_pos w; omega
private theorem wordlength (h n : ℕ) : (word h n).length = h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => simp [word, ih]
/-- Natural identifier in the full raw 2q-word physical alphabet. -/
def idBits {w : ℕ} (i : Fin (2 * 2 ^ w)) : List Bool :=
  word (w + 2) i.val
private theorem idBits_inj {w : ℕ} : Function.Injective (@idBits w) :=
  by
  intro a b eq; apply Fin.ext
  exact
    ((word_spec _ _ (idfit a)).1.symm.trans (congrArg value eq)).trans
      (word_spec _ _ (idfit b)).1
private theorem equalKeys {V : Type} [DecidableEq V] (key : V) {tag : V → List Bool}
    (inj : Function.Injective tag) (i : V) :
    (eqBits (tag i) (tag key)).1 = decide (i = key) := by
  simp only [(eqBits_spec ..).1, inj.eq_iff]
/-- Full alphabet scan recovers the rank of a word; no field equality is called as an oracle.
-/
def rawRank {w : ℕ} (a : Word w) : EndpointWord :=
  rank (w + 2) (fun _ => true) (fun v => eqBits (fieldBits v) (fieldBits a)) (alphabet w)
theorem rawRank_ok {w : ℕ} (a : Word w) :
    value (rawRank a).bits = (wordRank a).val ∧
      (rawRank a).bits.length ≤ w + 2 ∧
        (rawRank a).pay ≤ 1 + 2 ^ w * ((3 * w + 1) + 8 * (w + 2) + 3) :=
  by
  have sr :=
    rank_ok a (fun _ => true) _ (w + 2) (3 * w + 1) (by omega) (equalKeys a fieldBits_inj)
      (fun v => (eqBits_spec ..).2.trans_eq (by rw [fieldBits_len])) (alphabet w)
      (by rw [alphabet_length]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  simpa [rawRank, wordRank, alphabet_length] using sr
/-- Actual writer label: look up the computed field rank among the physical kept entries. -/
def writeMap {w : ℕ} (keep : Vector Bool (2 * 2 ^ w)) (a : Word w) : EndpointWord :=
  let r := rawRank a
  let k :=
    select (w + 2) (w + 2) (fun i => keep[i]) idBits [] (List.finRange (2 * 2 ^ w)) r.bits
  ⟨k.bits, r.pay + k.pay⟩
/-- Scalar gate cap for the forward conversion from a field word to a physical index. -/
def writeFee (w : ℕ) : ℕ :=
  1 + 2 ^ w * ((3 * w + 1) + 8 * (w + 2) + 3) +
    ((w + 2) + 1 + 2 * 2 ^ w * (24 * (w + 2) + (w + 2) + 20))
theorem writeMap_ok {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) (room : 2 ^ w ≤ S.card)
    (keep : Vector Bool (2 * 2 ^ w))
    (bitmap : ∀ i : Fin (2 * 2 ^ w), keep[i] = decide (i ∈ S)) (a : Word w) :
    (writeMap keep a).bits = idBits (keptMap S room a) ∧ (writeMap keep a).pay ≤ writeFee w :=
  by
  obtain ⟨val', len, rc⟩ := rawRank_ok a
  have ss :=
    select_ok (w + 2) (w + 2) (by omega) (fun i : Fin (2 * 2 ^ w) => keep[i]) idBits []
      (List.finRange (2 * 2 ^ w)) _ len
  have eq : (fun i : Fin (2 * 2 ^ w) => keep[i]) = (fun i => decide (i ∈ S)) := funext bitmap
  have ib : (wordRank a).val < (keptList S).length := by
    rw [kept_length]
    exact (wordRank a).isLt.trans_le room
  constructor
  · have e := ss.1
    rw [val'] at e
    conv_rhs at e => rw [eq]
    change _ = (((keptList S)[(wordRank a).val]?).map idBits).getD [] at e
    rw [List.getElem?_eq_getElem ib] at e; exact e
  · have sc := ss.2; simp only [List.length_finRange] at sc; exact Nat.add_le_add rc sc
/-- Inverse reads the stable retained rank (including its missing-key sentinel), then returns
the native word or the zero-word default when the rank lies outside q. -/
def readMap {w : ℕ} (keep : Vector Bool (2 * 2 ^ w)) (i : Fin (2 * 2 ^ w)) : EndpointWord :=
  let r :=
    rank (w + 2) (fun a : Fin (2 * 2 ^ w) => keep[a]) (fun a => eqBits (idBits a) (idBits i))
      (List.finRange (2 * 2 ^ w))
  let y :=
    select (w + 2) w (fun _ => true) fieldBits (fieldBits (zeroWord w)) (alphabet w) r.bits
  ⟨y.bits, r.pay + y.pay⟩
/-- Inverse converter bound including equality and the fixed default behavior on hard errors.
-/
def readFee (w : ℕ) : ℕ :=
  1 + 2 * 2 ^ w * ((3 * (w + 2) + 1) + 8 * (w + 2) + 3) +
    (w + 1 + 2 ^ w * (24 * (w + 2) + w + 20))
theorem readMap_ok {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) (keep : Vector Bool (2 * 2 ^ w))
    (bitmap : ∀ i : Fin (2 * 2 ^ w), keep[i] = decide (i ∈ S)) (i : Fin (2 * 2 ^ w)) :
    (readMap keep i).bits = fieldBits (backMap S i) ∧ (readMap keep i).pay ≤ readFee w :=
  by
  let f := fun j : Fin (2 * 2 ^ w) => keep[j]
  have rr :=
    rank_ok i f _ (w + 2) (3 * (w + 2) + 1) (by omega) (equalKeys i idBits_inj)
      (fun a => (eqBits_spec ..).2.trans_eq (by rw [idBits, wordlength]))
      (List.finRange (2 * 2 ^ w)) (by rw [List.length_finRange]; exact countFit w)
  have ss :=
    select_ok (w + 2) w (by omega) (fun _ => true) fieldBits (fieldBits (zeroWord w))
      (alphabet w) _ rr.2.1
  have eq : f = (fun i => decide (i ∈ S)) := funext bitmap
  constructor
  · have e := ss.1
    conv_rhs at e => rw [rr.1, eq]
    rw [show (List.filter (fun _ => true) (alphabet w)) = alphabet w by simp] at e
    let j := (keptList S).idxOf i
    change _ = (((alphabet w)[j]?).map fieldBits).getD _ at e
    by_cases small : j < 2 ^ w
    · have lt' : j < (alphabet w).length := (alphabet_length w).symm ▸ small
      rw [List.getElem?_eq_getElem lt'] at e
      change _ = fieldBits (if hz : j < 2 ^ w then wordAt ⟨j, hz⟩ else zeroWord w)
      rw [dite_eq_left small]; exact e
    · have ge : (alphabet w).length ≤ j := (alphabet_length w).symm ▸ Nat.le_of_not_gt small
      rw [List.getElem?_eq_none ge] at e
      change _ = fieldBits (if hz : j < 2 ^ w then wordAt ⟨j, hz⟩ else zeroWord w)
      rw [dite_eq_right small]; exact e
  · have c := rr.2.2; have d := ss.2
    rw [List.length_finRange] at c; rw [alphabet_length] at d
    exact Nat.add_le_add c d
end C200.Coding.InnerBits.Maps
