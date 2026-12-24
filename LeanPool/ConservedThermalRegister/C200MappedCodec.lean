/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200KeptIO

/-! # Original full physical writer/receiver using only verified finite-symbol lookup
The underlying outer arithmetic and native inverse-charge/hard-window implementations
are unchanged; all accesses to retained sets and code centers are now charged. -/

@[expose] public section

namespace C200.Coding.InnerBits.Maps
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.Resource C200.Coding.Resource.Binary
  Finset
/-- Full physical writing circuit: finite evaluation nodes, native Horner, retained bitmap,
real center ROM, and original inverse-address wires. -/
def mappedWrite {L k w n m b : ℕ} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (msg : Fin m → Word w) : (Fin (n * L + b) → Bool) × ℕ :=
  letI := wordField hw
  let nd := Vector.ofFn (nodeOut (n := n) w)
  let ev := Vector.ofFn fun i : Fin n => hornerMsg m msg nd[i].1
  let centers := Vector.ofFn fun i : Fin n => centerRead tab keep ev[i].1
  let out := placeW b (fun i : Fin n => centers[i].1)
  (out.1,
    out.2 + (∑ i : Fin n, ev[i].2) * fieldOpBudget w + (setupMeter w).2 +
      ∑ i : Fin n, (nd[i].2 + centers[i].2))
/-- Per-block gate prices beyond the original native writer's already-accounted operations. -/
def writerExtra (L w : ℕ) : ℕ :=
  (nodeFee w + w) + (writeFee w + L * (4 * 2 ^ (w + 1)) + L)
theorem mappedWrite_ok {L k w n m b : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w)
    (tab : Tables L k (2 ^ w)) (room : 2 ^ w ≤ tab.kept.card) (keep : Vector Bool (2 * 2 ^ w))
    (flags : ∀ i : Fin (2 * 2 ^ w), keep[i] = decide (i ∈ tab.kept)) (msg : Fin m → Word w) :
    (mappedWrite (n := n) (b := b) hw tab keep msg).1 =
        (wireWrite (b := b) hw space tab room msg).1 ∧
      (mappedWrite (n := n) (b := b) hw tab keep msg).2 ≤
        (wireWrite (b := b) hw space tab room msg).2 + n * writerExtra L w :=
  by
  let := wordField hw
  have nd (i : Fin n) : (nodeOut w i).1 = nodes space i := (nodeOut_spec space i).1
  have ce (a : Word w) : (centerRead tab keep a).1 = tab.centers[keptMap tab.kept room a] :=
    (centerRead_ok tab room keep flags a).1
  have bound :=
    sum_le_sum (s := univ) fun (i : Fin n) _ =>
      Nat.add_le_add (nodeOut_spec space i).2
        ((centerRead_ok tab room keep flags (hornerMsg m msg (nodes space i)).1).2)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at bound
  simp only [mappedWrite, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, nd, ce, wireWrite,
    add_le_add_iff_left, true_and, ge_iff_le]
  exact bound
/--
Erasure emits the zero field word; a retained candidate reads the bounded bit-level inverse.
-/
def hardSymbol {w : ℕ} (hw : 0 < w) (keep : Vector Bool (2 * 2 ^ w)) :
    Option (Fin (2 * 2 ^ w)) → Word w × ℕ
  | none =>
    let := wordField hw;
    (0, w)
  | some i => decOut keep i
private theorem hardSymbol_ok {w : ℕ} (hw : 0 < w) (S : Finset (Fin (2 * 2 ^ w)))
    (keep : Vector Bool (2 * 2 ^ w)) (flags : ∀ i : Fin (2 * 2 ^ w), keep[i] = decide (i ∈ S))
    (a : Option (Fin (2 * 2 ^ w))) :
    let := wordField hw;
    (hardSymbol hw keep a).1 = (a.map (backMap S)).getD 0 ∧
      (hardSymbol hw keep a).2 ≤ readFee w + w :=
  by
  cases a with
  | none => exact ⟨rfl, Nat.le_add_left ..⟩
  | some i => exact decOut_ok S keep flags i
/-- Full physical receiver: decode from raw observation and finite retained flags, including
failed local classification and hard errors. Each RS evaluation node is actually generated. -/
def mappedRead {L k w n m b : ℕ} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (z : ℕ) (rawY : Fin (k + 1) → List Bool) :
    Vector (Word w) m × ℕ :=
  letI := wordField hw
  let nd := Vector.ofFn (nodeOut (n := n) w);
  let ys := openW (n * L + b) rawY
  let block := fun i : Fin n => localW ys.1 (L * i.val) L (block_fits L b i)
  let hit := fun i : Fin n => hardWire tab (block i).1
  let symbols := Vector.ofFn fun i : Fin n => hardSymbol hw keep (hit i).1
  let out := binaryDecode hw m z (fun i : Fin n => nd[i].1) (fun i => symbols[i].1)
  (out.1,
    ys.2 + (∑ i : Fin n, ((block i).2 + (hit i).2)) + out.2 +
      ∑ i : Fin n, (nd[i].2 + symbols[i].2))
/-- Actual inverse and RS-node overhead on each physical message block. -/
def readerExtra (w : ℕ) : ℕ :=
  (nodeFee w + w) + (readFee w + w)
theorem mappedRead_ok {L k w n m b : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w)
    (tab : Tables L k (2 ^ w)) (keep : Vector Bool (2 * 2 ^ w))
    (flags : ∀ i : Fin (2 * 2 ^ w), keep[i] = decide (i ∈ tab.kept)) (z : ℕ)
    (rawY : Fin (k + 1) → List Bool) :
    (mappedRead (n := n) (m := m) (b := b) hw tab keep z rawY).1 =
        (wireReadMsg (m := m) (b := b) hw space tab z rawY).1 ∧
      (mappedRead (n := n) (m := m) (b := b) hw tab keep z rawY).2 ≤
        (wireReadMsg (m := m) (b := b) hw space tab z rawY).2 + n * readerExtra w :=
  by
  let := wordField hw
  let block := fun i : Fin n =>
    localW (openW (n * L + b) rawY).1 (L * i.val) L (block_fits L b i)
  have nd (i : Fin n) : (nodeOut w i).1 = nodes space i := (nodeOut_spec space i).1
  have hs (a) : (hardSymbol hw keep a).1 = (a.map (backMap tab.kept)).getD 0 :=
    (hardSymbol_ok hw _ keep flags a).1
  have bound :=
    sum_le_sum (s := univ) fun (i : Fin n) _ =>
      Nat.add_le_add (nodeOut_spec space i).2
        ((hardSymbol_ok hw _ keep flags (hardWire tab (block i).1).1).2)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at bound
  simp only [mappedRead, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, nd, hs, wireReadMsg,
    add_le_add_iff_left, true_and, ge_iff_le]
  exact bound
end C200.Coding.InnerBits.Maps
