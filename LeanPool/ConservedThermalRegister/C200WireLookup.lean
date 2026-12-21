/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireNativeIO

/-! # Native membership lookup with no unit-cost RAM oracle -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 InnerScan C200.Coding

/-- Boolean multiplexer; one NOT, two ANDs and one OR. -/
def chooseBit (s a b : Bool) :=
  ((!s) && a) || (s && b)

/-- Even or odd branch at the bottom wire of the memory address. -/
def branchIndex {h : ℕ} (i : Fin (2 ^ h)) (b : Bool) : Fin (2 ^ (h + 1)) :=
  ⟨2 * i.val + b.toNat, by have := i.isLt; rw [pow_succ]; cases b <;> simp <;> omega⟩

/-- Binary ROM read from a materialized Boolean table. Both children are
evaluated, then a literal 4-gate mux selects one, ensuring arbitrary memory
access has an honest worst-case charge in a pure circuit model. -/
def wireRead : (h : ℕ) → (Fin (2 ^ h) → Bool) → List Bool → Bool × ℕ
  | 0, t, _ => (t ⟨0, by decide⟩, 0)
  | n + 1, t, bs =>
    let a := wireRead n (fun i => t (branchIndex i false)) bs.tail
    let b := wireRead n (fun i => t (branchIndex i true)) bs.tail
    (chooseBit (lowBit bs) a.1 b.1, a.2 + b.2 + 4)

/-- The multiplexer reads precisely the cell indexed by the low h bits and
charges strictly fewer than 4·2^h Boolean gates, even at the native full-state scale. -/
theorem wireRead_spec (h : ℕ) (t : Fin (2 ^ h) → Bool) (bs : List Bool)
    (fit : value bs < 2 ^ h) :
    (wireRead h t bs).1 = t ⟨value bs, fit⟩ ∧ (wireRead h t bs).2 + 4 = 4 * 2 ^ h := by
  induction h generalizing bs with
  | zero =>
    have z : value bs = 0 := by simpa using fit
    simp [wireRead, z]
  | succ n ih =>
    have step := tail_id bs
    have small : value bs.tail < 2 ^ n := by rw [pow_succ] at fit; omega
    have a := ih (fun i => t (branchIndex i false)) bs.tail small
    have b := ih (fun i => t (branchIndex i true)) bs.tail small
    unfold wireRead
    simp only
    constructor
    · rw [a.1, b.1]
      cases e : lowBit bs <;>
        simp only [chooseBit, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
          Bool.or_false, Bool.false_or] <;> congr 1 <;> apply Fin.ext <;>
        simp [branchIndex]
      all_goals simp [e] at step; omega
    · rw [pow_succ]; omega

/-- Join already-computed fixed-width limbs by copying them, not by converting
through powers of the base or a large-integer accumulator. -/
def limbs : (n : ℕ) → (Fin n → List Bool) → List Bool
  | 0, _ => []
  | n + 1, f => f 0 ++ limbs n (fun i => f i.succ)

/-- Packed bits have the actual flattened address for any inputs that
represent the original residues. -/
theorem limbs_spec {L n : ℕ} (f : Fin n → List Bool) (v : Fin n → G L)
    (fit : ∀ i, (f i).length = L) (sem : ∀ i, residue L (f i) = v i) :
    (limbs n f).length = n * L ∧
      value (limbs n f) = ∑ i : Fin n, (v i).val * (2 ^ L) ^ i.val :=
  by
  have ex (i) : value (f i) = (v i).val := by
    rw [← sem i, residue, ZMod.val_natCast_of_lt]
    simpa [fit] using value_fits (f i)
  induction n with
  | zero => simp [limbs, value]
  | succ n
    ih =>
    have tail :=
      ih (fun i => f i.succ) (fun i => v i.succ) (fun i => fit i.succ) (fun i => sem i.succ)
        (fun i => ex i.succ)
    constructor
    · simp [limbs, fit, tail.1, Nat.add_mul, Nat.add_comm]
    · rw [Fin.sum_univ_succ, limbs, value_append, fit, ex, tail.2]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring

/-- The three native subtractions in a flagged lookup collapse exactly to
v_j − h_j − x. This identity includes the j=0 limb and all signed carries. -/
theorem flagged_index {L k : ℕ} (v h : Bundle L k) (x : G L) :
    packReports (differences (v - h)) (v 0 - h 0 - x) = fun i => v i - h i - x :=
  by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [packReports, differences]

/-- Full query circuit for one addressed native fiber bitmap. Two h-bit
subtractions per report limb and a pure Boolean ROM lookup, without an unknown
address oracle or access to the true hidden noise. Coordinate inputs to this
interface are physical group residues, encoded by their L small words. -/
def flagW {L k : ℕ} (tab : Vector Bool (nativeAlphabet L k).size) (v h : Bundle L k)
    (x : G L) : Bool × ℕ :=
  let rw := word L x.val
  let q :=
    Vector.ofFn fun i : Fin (k + 1) =>
      let a := minusMod L (word L (v i).val) (word L (h i).val)
      let b := minusMod L a.1 rw
      (b.1, a.2 + b.2 + 5 * L + 1)
  let address := limbs (k + 1) (fun i => q[i].1)
  let cells := fun i : Fin (2 ^ ((k + 1) * L)) =>
    tab[i.val]'(by simpa [nativeAlphabet, pow_mul, Nat.mul_comm] using i.isLt)
  let go := wireRead ((k + 1) * L) cells address
  (go.1, go.2 + ∑ i : Fin (k + 1), q[i].2)

/-- Same tested native table cell and explicit Boolean cost, including, if
necessary, scanning the entire ROM rather than assuming random access. -/
theorem flagW_spec {L k : ℕ} (tab : Vector Bool (nativeAlphabet L k).size) (v h : Bundle L k)
    (x : G L) :
    (flagW tab v h x).1 = InnerScan.flagged (lookup tab) v h x ∧
      (flagW tab v h x).2 ≤ 4 * (nativeAlphabet L k).size + (k + 1) * (23 * L + 3) :=
  by
  let W := fun (g : G L) => word L g.val
  have ws (g : G L) : residue L (W g) = g ∧ (W g).length = L := by
    simp [W, residue, (word_spec L g.val g.val_lt).1, (word_spec L g.val g.val_lt).2]
  let A := fun i => minusMod L (W (v i)) (W (h i))
  let B := fun i => minusMod L (A i).1 (W x)
  have aa (i) := minusMod_spec L (W (v i)) (W (h i)) (ws _).2 (ws _).2
  have bb (i) := minusMod_spec L (A i).1 (W x) (aa i).2.1 (ws _).2
  let vv := fun i => v i - h i - x
  let address := limbs (k + 1) (fun i => (B i).1)
  have ad :=
    limbs_spec (fun i => (B i).1) vv (fun i => (bb i).2.1)
      (fun i => by rw [(bb i).1, (aa i).1, (ws _).1, (ws _).1, (ws _).1])
  have eqIdx : value address = ((nativeAlphabet L k).index vv).val := ad.2
  have fit : value address < 2 ^ ((k + 1) * L) := by
    rw [eqIdx]
    simpa [nativeAlphabet, pow_mul, Nat.mul_comm] using ((nativeAlphabet L k).index vv).isLt
  let tab' := fun i : Fin (2 ^ ((k + 1) * L)) =>
    tab[i.val]'(by simpa [nativeAlphabet, pow_mul, Nat.mul_comm] using i.isLt)
  have rom := wireRead_spec ((k + 1) * L) tab' address fit
  have all (i) : (A i).2 + (B i).2 + 5 * L + 1 ≤ 23 * L + 3 := by
    have g1 := (aa i).2.2
    have g2 := (bb i).2.2; change (A i).2 ≤ _ at g1; change (B i).2 ≤ _ at g2; omega
  have costs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => all i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at costs
  simp only [flagW, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, InnerScan.flagged, lookup,
    flagged_index, tab', address, B, A, W] at rom ⊢
  constructor
  · exact rom.1.trans (by congr 1)
  · have target : 4 * (2 ^ L) ^ (k + 1) = 4 * 2 ^ ((k + 1) * L) := by
      rw [← pow_mul, Nat.mul_comm L]
    dsimp only [A, B, W] at costs
    change _ ≤ 4 * (2 ^ L) ^ (k + 1) + _
    omega

end C200.Coding.InnerBits
