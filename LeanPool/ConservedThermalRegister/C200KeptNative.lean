/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200KeptField
public import LeanPool.ConservedThermalRegister.C200RetainedGates
public import LeanPool.ConservedThermalRegister.C200OuterOriginalCost

/-! # Native expurgation to the outer-field reader, writer and evaluation nodes
Stable retained-set maps have actual bounded gates and the *same* original nodes and default. -/

@[expose] public section

namespace C200.Coding.InnerBits.Maps
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.Resource C200.Coding.Resource.Binary
  Finset
/-- Materialize the source alphabet's literal bit representations, by width extension with
public bits. The budget charges copying both branches and the append/traversal. -/
def wordLabels : (w : ℕ) → List (List Bool) × ℕ
  | 0 => ([[]], 1)
  | w + 1 =>
    let r := wordLabels w
    let a := r.1.map (fun xs => xs ++ [false]);
    let b := r.1.map (fun xs => xs ++ [true])
    (a ++ b, r.2 + r.1.length * (4 * (w + 1) + 4) + 1)
private theorem wordLabels_eq (w : ℕ) : (wordLabels w).1 = (alphabet w).map fieldBits := by
  induction w with
  | zero => rfl
  | succ w
    ih =>
    simp only [wordLabels, alphabet, ih, List.map_append, List.map_map]; congr 1
    · apply List.map_congr_left; intro x _; simp [fieldBits, Vector.toList, Vector.push]
    · apply List.map_congr_left; intro x _; simp [fieldBits, Vector.toList, Vector.push]
/--
Total setup cost is polynomial in the genuine public field size, with no per-word field oracle.
-/
theorem wordLabels_ok (w : ℕ) :
    (wordLabels w).1 = (alphabet w).map fieldBits ∧
      (wordLabels w).2 ≤ 2 ^ w * (8 * (w + 1) + 1) :=
  by
  refine ⟨wordLabels_eq w, ?_⟩
  induction w with
  | zero => decide
  | succ w
    ih =>
    simp only [wordLabels, wordLabels_eq, List.length_map, alphabet_length, pow_succ]
    have := Nat.two_pow_pos w; nlinarith
/-- Access the exact native evaluation node from its public, properly zero-padded address. -/
def nodeMap {n : ℕ} (w : ℕ) (j : Fin n) : EndpointWord :=
  select (w + 2) w (fun _ => true) fieldBits (fieldBits (zeroWord w)) (alphabet w)
    (word (w + 2) j.val)
/-- Node scan bound for fixed width. -/
def nodeFee (w : ℕ) : ℕ :=
  w + 1 + 2 ^ w * (24 * (w + 2) + w + 20)
theorem nodeMap_ok {w n : ℕ} (space : n ≤ 2 ^ w) (j : Fin n) :
    (nodeMap w j).bits = fieldBits (nodes space j) ∧ (nodeMap w j).pay ≤ nodeFee w :=
  by
  have jf : j.val < 2 ^ (w + 2) :=
    j.isLt.trans_le (space.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨jw, jl⟩ := word_spec (w + 2) j.val jf
  have s :=
    select_ok (w + 2) w (by omega) (fun _ => true) fieldBits (fieldBits (zeroWord w))
      (alphabet w) _ jl.le
  have lt' : j.val < (alphabet w).length := (alphabet_length w).symm ▸ j.isLt.trans_le space
  have v := s.1
  rw [jw, show List.filter (fun _ => true) (alphabet w) = alphabet w by simp,
    List.getElem?_eq_getElem lt'] at v
  have c := s.2; rw [alphabet_length] at c; exact ⟨v, c⟩
/-- Both directions with no separate membership assumption, on the actual output of
expurgation of the native code's score vector and candidate array. -/
theorem native_retained_maps {L w : ℕ} (H W : ℕ) (pos : 0 < W) (hw : H ≤ W)
    (t : Fin (2 ^ L) → List Bool) (wid : ∀ i, (t i).length = H) (c : Fin (2 * 2 ^ w) → G L)
    (fit : ∀ i, wordNum (riskNum t) c i < 2 ^ W) (all : (∑ x : G L, riskNum t x) < 2 ^ W)
    (lcoef : 2 ^ L < 2 ^ W) (rcoef : 2 * (2 * 2 ^ w - 1) < 2 ^ W)
    (room : 2 ^ w ≤ (intRetained (riskNum t) c).card) :
    let v := (retainedWire H W t c).1;
    let S := intRetained (riskNum t) c
    (∀ a : Word w,
        (writeMap v a).bits = idBits (keptMap S room a) ∧ (writeMap v a).pay ≤ writeFee w) ∧
      (∀ i : Fin (2 * 2 ^ w),
        (readMap v i).bits = fieldBits (backMap S i) ∧ (readMap v i).pay ≤ readFee w) :=
  by
  have f := (retainedWire_spec H W pos hw t wid c fit all lcoef rcoef).1
  exact ⟨writeMap_ok _ room _ f, readMap_ok _ _ f⟩
/-- One public alphabet setup and up to d lookups of each of the three kinds, expressed
as a polynomial in *original specimen depth* for fixed packing constant M. -/
def originalMapsFee (M d : ℕ) : ℕ :=
  let Q := (2 * (d + 1)) ^ M
  let node := Q + 1 + Q * (24 * (Q + 2) + Q + 20)
  let rank := 1 + Q * ((3 * Q + 1) + 8 * (Q + 2) + 3)
  let select := (Q + 2) + 1 + 2 * Q * (24 * (Q + 2) + (Q + 2) + 20)
  let inv := 1 + 2 * Q * ((3 * (Q + 2) + 1) + 8 * (Q + 2) + 3)
  Q * (8 * (Q + 1) + 1) + d * ((rank + select) + (inv + node) + node)
theorem original_maps_bound {w M d n : ℕ} (width : w ≤ geom M d) (nlim : n ≤ d) :
    (wordLabels w).2 + n * (writeFee w + readFee w + nodeFee w) ≤ originalMapsFee M d :=
  by
  have q := alphabet_bound_geom width
  have ww := Nat.lt_two_pow_self.le.trans q
  have p := (wordLabels_ok w).2
  apply (Nat.add_le_add_right p _).trans
  dsimp only [writeFee, readFee, nodeFee, originalMapsFee]
  gcongr
end C200.Coding.InnerBits.Maps
