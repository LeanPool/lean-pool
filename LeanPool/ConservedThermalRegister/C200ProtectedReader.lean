/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireTransport
public import LeanPool.ConservedThermalRegister.C200MappedCodec

/-! # Original reader/writer with protected wire arithmetic substituted exactly -/

@[expose] public section

namespace C200.Protected.Gates
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits
open C200.Coding.Resource C200.Coding.Resource.Binary Finset

/-- Original physical writer address map with independently evaluated signed
    rolling/peeling wires. All copied remainder bits stay charged. -/
def placeExports (b : Nat) {n L : Nat} (g : Fin n → G L) : (Fin (n * L + b) → Bool) × Nat :=
  let blocks := Vector.ofFn fun i : Fin n => invert L (word L (g i).val)
  (Fin.append ((C200.Entropy.Pulse.blockEquiv Bool n L).symm (fun i j => blocks[i].1[j]))
      (fun _ => false),
    (∑ i : Fin n, blocks[i].2) + n * (2 * L + 1) + b)

theorem placeExports_exact (b : Nat) {n L : Nat} (g : Fin n → G L) :
    placeExports b g = placeW b g := by simp only [placeExports, placeW, invert_exact]

/-- Decode precisely the original incoming report words using the protected
    inversion and window circuits. Keep the native hard classification,
    actual finite symbol maps and complete outer decoding sequence. -/
def paidMappedReader {L k w n m b : Nat} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (z : Nat) (rawY : Fin (k + 1) → List Bool) :
    Vector (Word w) m × Nat :=
  letI := wordField hw
  let nd := Vector.ofFn (Maps.nodeOut (n := n) w)
  let ys := openExports (n * L + b) rawY
  let block := fun i : Fin n => pickWindow ys.1 (L * i.val) L (block_fits L b i)
  let hit := fun i : Fin n => hardWire tab (block i).1
  let symbols := Vector.ofFn fun i : Fin n => Maps.hardSymbol hw keep (hit i).1
  let out := binaryDecode hw m z (fun i : Fin n => nd[i].1) (fun i => symbols[i].1)
  (out.1,
    ys.2 + (∑ i : Fin n, ((block i).2 + (hit i).2)) + out.2 +
      ∑ i : Fin n, (nd[i].2 + symbols[i].2))

/-- The whole native receiver is unchanged for *all* raw observations. The
    exact scoped native meter is also unchanged; this does not add an
    unproved fully materialized Reed–Solomon memory-access meter. -/
theorem paidMappedReader_exact {L k w n m b : Nat} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (z : Nat) (rawY : Fin (k + 1) → List Bool) :
    paidMappedReader (n := n) (m := m) (b := b) hw tab keep z rawY =
      Maps.mappedRead (n := n) (m := m) (b := b) hw tab keep z rawY :=
  by simp only [paidMappedReader, Maps.mappedRead, openExports_exact, pickWindow_exact]

/-- Use the protected physical placement wires in the exact finite-field and
    retained-center writer, with the original complete meter unchanged. -/
def paidMappedWriter {L k w n m b : Nat} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (msg : Fin m → Word w) :
    (Fin (n * L + b) → Bool) × Nat :=
  letI := wordField hw
  let nd := Vector.ofFn (Maps.nodeOut (n := n) w)
  let ev := Vector.ofFn fun i : Fin n => hornerMsg m msg nd[i].1
  let centers := Vector.ofFn fun i : Fin n => Maps.centerRead tab keep ev[i].1
  let out := placeExports b (fun i : Fin n => centers[i].1)
  (out.1,
    out.2 + (∑ i : Fin n, ev[i].2) * fieldOpBudget w + (setupMeter w).2 +
      ∑ i : Fin n, (nd[i].2 + centers[i].2))

theorem paidMappedWriter_exact {L k w n m b : Nat} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (msg : Fin m → Word w) :
    paidMappedWriter (n := n) (b := b) hw tab keep msg =
      Maps.mappedWrite (n := n) (b := b) hw tab keep msg :=
  by simp only [paidMappedWriter, Maps.mappedWrite, placeExports_exact]

end C200.Protected.Gates
