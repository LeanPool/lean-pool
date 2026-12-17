/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ROMWords

/-! # Stable native fiber ranking on stored numerator bit words -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- Encode each scalar using its L bits at the native width. -/
def inWord {L : ℕ} (g : G L) :=
  word L g.val
theorem inWord_spec {L : ℕ} (g : G L) : residue L (inWord g) = g ∧ (inWord g).length = L :=
  ⟨by simp [inWord, residue, (word_spec L g.val g.val_lt).1], (word_spec L g.val g.val_lt).2⟩

/-- Original scalar-plus-side coordinates, assembled via the wire-level
cyclic adder; every successive native report is x+s_j. -/
def packWJoint {L k : ℕ} (s : Side L k) (x : G L) : Bundle L k × ℕ :=
  let cols := Vector.ofFn fun j : Fin k => plusMod L (inWord x) (inWord (s j))
  (Fin.cons x (fun j => residue L cols[j].1), ∑ j : Fin k, cols[j].2)

theorem packWJoint_spec {L k : ℕ} (s : Side L k) (x : G L) :
    (packWJoint s x).1 = packReports s x ∧ (packWJoint s x).2 ≤ k * (8 * L + 1) :=
  by
  have spec (j : Fin k) :=
    plusMod_spec L (inWord x) (inWord (s j)) (inWord_spec _).2 (inWord_spec _).2
  constructor
  · funext j; refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · simp [packWJoint, packReports, (spec i).1, (inWord_spec _).1]
  · have c := sum_le_sum (s := univ) (fun (j : Fin k) _ => (spec j).2.2)
    simpa [packWJoint] using c

/-- Actual displacement differences at each side coordinate of the original report. -/
def sideW {L k : ℕ} (v : Bundle L k) : Side L k × ℕ :=
  let out := Vector.ofFn fun j : Fin k => minusMod L (inWord (v j.succ)) (inWord (v 0))
  (fun j => residue L out[j].1, ∑ j : Fin k, out[j].2)

theorem sideW_spec {L k : ℕ} (v : Bundle L k) :
    (sideW v).1 = differences v ∧ (sideW v).2 ≤ k * (9 * L + 1) :=
  by
  have spec (j : Fin k) :=
    minusMod_spec L (inWord (v j.succ)) (inWord (v 0)) (inWord_spec _).2 (inWord_spec _).2
  constructor
  · funext j; simp [sideW, differences, (spec j).1, (inWord_spec _).1]
  · have c := sum_le_sum (s := univ) (fun (j : Fin k) _ => (spec j).2.2)
    simpa [sideW] using c

/-- Larger mass sorts first, retaining the exact manuscript's deterministic
tie order. Each comparison performs two native word-ROM reads and a serial
bit comparator on their complete H-bit numerators. -/
def keyCmp {L k : ℕ} (H : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool) (s : Side L k)
    (a b : G L) : Bool × ℕ :=
  let x := packWJoint s b;
  let y := packWJoint s a
  let u := fetchWord H t x.1;
  let v := fetchWord H t y.1
  let test := leWire u.1 v.1
  (test.1, x.2 + y.2 + u.2 + v.2 + test.2)

/-- One bound per actual compare, uniform in the observed side and the two
challenger keys; array addresses do not receive free arithmetic. -/
def rankPrice (L k H : ℕ) : ℕ :=
  2 * (k * (8 * L + 1)) + 2 * (H * (4 * (nativeAlphabet L k).size) + 2 * ((k + 1) * L) + 1) +
    6 * H

theorem keyCmp_spec {L k : ℕ} (H : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool)
    (width : ∀ i, (t i).length = H) (s : Side L k) (a b : G L) :
    let n := fun v => value (t ((nativeAlphabet L k).index v))
    (keyCmp H t s a b).1 = decide (n (packReports s b) ≤ n (packReports s a)) ∧
      (keyCmp H t s a b).2 ≤ rankPrice L k H :=
  by
  intro n
  have x := packWJoint_spec s b; have y := packWJoint_spec s a
  have u := fetchWord_spec H t width (packWJoint s b).1
  have v := fetchWord_spec H t width (packWJoint s a).1
  have eq :=
    (leWire_spec (fetchWord H t (packWJoint s b).1).1 (fetchWord H t (packWJoint s a).1).1)
  constructor
  · unfold keyCmp; dsimp only; rw [eq.1, u.1, v.1, x.1, y.1]
  · have co := eq.2; rw [u.1, v.1, width, width, max_self] at co
    unfold keyCmp rankPrice; dsimp only; rw [u.1, v.1, co]
    have x' := x.2; have y' := y.2; have u' := u.2; have v' := v.2; omega

/-- Equal residue words are tested using two inclusive comparators and an AND;
constant gate/time cannot hide an arbitrarily wide equality check. -/
def eqWire {L : ℕ} (x y : G L) : Bool × ℕ :=
  let u := leWire (inWord x) (inWord y);
  let v := leWire (inWord y) (inWord x)
  (u.1 && v.1, u.2 + v.2 + 1)

theorem eqWire_spec {L : ℕ} (x y : G L) :
    (eqWire x y).1 = decide (x = y) ∧ (eqWire x y).2 ≤ 12 * L + 1 :=
  by
  have u := leWire_spec (inWord x) (inWord y); have v := leWire_spec (inWord y) (inWord x)
  have nx : value (inWord x) = x.val := (word_spec L _ x.val_lt).1
  have ny : value (inWord y) = y.val := (word_spec L _ y.val_lt).1
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [eqWire, u.1, nx, ny, v.1, Bool.and_eq_true, decide_eq_true_eq, ← le_antisymm_iff]
    exact ⟨fun h => by simpa using congrArg (fun a : ℕ => (a : G L)) h, congrArg ZMod.val⟩
  · simp only [eqWire, u.2, v.2, (inWord_spec _).2, max_self]; omega

/-- One native kept/not-kept bit using the original merge-sort plus its
actual comparison count; each executed comparison is charged the uniform
proven Boolean price, and the membership scan is individually metered. -/
def rankQuery {L k : ℕ} (H cap : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool)
    (v : Bundle L k) : Bool × ℕ :=
  let side := sideW v
  let cmp := fun a b => (keyCmp H t side.1 a b).1
  let rank := sortMeter cmp (residues L)
  let hit := anyWire (fun z => eqWire z (v 0)) (rank.1.take cap)
  (hit.1, side.2 + rank.2 * (rankPrice L k H + 2 * L + 2) + hit.2)

/-- One explicit strong bound, including failed and tied comparisons. -/
theorem rankQuery_spec {L k : ℕ} (H cap : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool)
    (width : ∀ i, (t i).length = H) (v : Bundle L k) :
    let n := fun u => value (t ((nativeAlphabet L k).index u))
    (rankQuery H cap t v).1 = (membershipMeter n cap (differences v) (v 0)).1 ∧
      (rankQuery H cap t v).2 ≤
        k * (9 * L + 1) + (2 ^ L) ^ 2 * (rankPrice L k H + 2 * L + 2) +
          (2 ^ L) * (12 * L + 2) :=
  by
  intro n
  let cmp := fun (a b : G L) =>
    decide (n (packReports (differences v) b) ≤ n (packReports (differences v) a))
  have eq : (fun a b => (keyCmp H t (sideW v).1 a b).1) = cmp := by
    funext a b
    rw [(sideW_spec v).1]; exact (keyCmp_spec H t width _ _ _).1
  have s := sortMeter_spec cmp (residues L)
  let ordered := (sortMeter cmp (residues L)).1
  have c :=
    anyWire_spec (fun x => eqWire x (v 0)) (fun x => decide (x = v 0)) (12 * L + 1)
      (fun x => eqWire_spec x _) (ordered.take cap)
  have sc : (sortMeter cmp (residues L)).2 ≤ (2 ^ L) ^ 2 := by simpa [residues] using s.2
  have ln : ordered.length = 2 ^ L := by simp [ordered, s.1, residues]
  have hc :
    (anyWire (fun x => eqWire x (v 0)) (ordered.take cap)).2 ≤ (2 ^ L) * (12 * L + 2) :=
    c.2.trans (Nat.mul_le_mul_right _ (by simp [ln]))
  constructor
  · simpa [rankQuery, eq, membershipMeter, ordered, cmp] using c.1
  · simp only [rankQuery, eq]
    exact Nat.add_le_add (Nat.add_le_add (sideW_spec v).2 (Nat.mul_le_mul_right _ sc)) hc

end C200.Coding.InnerBits
