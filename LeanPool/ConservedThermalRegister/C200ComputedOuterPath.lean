/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CompactOuterNative
public import LeanPool.ConservedThermalRegister.C200ProtectedWiredJoin

/-! # Narrow replacement at the actual C200 v33 raw-report receiver
This adapter shares the same original held state, source payload, weighted
non-resetting counter, read windows, finite nodes, and hard symbols. Only
the old native outer run is replaced, with bit/tape setup and memory charged.
Compile against the full compatible C200/v33 and pinned Mathlib closure. -/

@[expose] public section

namespace C200.Protected.Gates

open U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits
open C200.Coding.Resource C200.Coding.Resource.Binary Finset
open C200.Protected.ArrayCore

/-- The actual mutated call path, still starting only from the raw observed
words of the signed counter. There is no extra decoder call for a fee. -/
def computedMappedReader {L k w n m b : Nat} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (z : Nat) (rawY : Fin (k + 1) → List Bool) :
    Vector (Word w) m × Nat :=
  letI := wordField hw
  let nd := Vector.ofFn (Maps.nodeOut (n := n) w)
  let ys := openExports (n * L + b) rawY
  let block := fun i : Fin n => pickWindow ys.1 (L * i.val) L (block_fits L b i)
  let hit := fun i : Fin n => hardWire tab (block i).1
  let symbols := Vector.ofFn fun i : Fin n => Maps.hardSymbol hw keep (hit i).1
  let out := binaryWithMemory hw m z (fun i : Fin n => nd[i].1) (fun i => symbols[i].1)
  (out.1,
    ys.2 + (∑ i : Fin n, ((block i).2 + (hit i).2)) + out.2 +
      ∑ i : Fin n, (nd[i].2 + symbols[i].2))

/-- Coefficient/vector equality holds on every raw-report word, including
the rare error tail, and hence every original downstream decision agrees. -/
theorem computedMappedReader_data {L k w n m b : Nat} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (z : Nat) (rawY : Fin (k + 1) → List Bool) :
    (computedMappedReader (n := n) (m := m) (b := b) hw tab keep z rawY).1 =
      (paidMappedReader (n := n) (m := m) (b := b) hw tab keep z rawY).1 :=
  by simp only [computedMappedReader, paidMappedReader, (binaryWithMemory_exact ..).1]

/-- All old paid phases keep their old upper bounds. The extra actual work
is dominated by exactly the checked original-depth outer polynomial.
A sharper equality to old fee plus measured array work follows from
binaryWithMemory_exact, and this inequality is enough to reuse the
old same-code resource theorem without a changed risk assumption. -/
theorem computedMappedReader_depth {L k w n m b M D : Nat} (hw : 0 < w)
    (tab : Tables L k (2 ^ w)) (keep : Vector Bool (2 * 2 ^ w)) (z : Nat)
    (rawY : Fin (k + 1) → List Bool) (geom : w ≤ publicBlockWidth M D) (hn : n ≤ D)
    (hm : m ≤ n) (hz : z ≤ n) :
    (computedMappedReader (n := n) (m := m) (b := b) hw tab keep z rawY).2 ≤
      (paidMappedReader (n := n) (m := m) (b := b) hw tab keep z rawY).2 +
        originalDepthOuterCap M D :=
  by
  let := wordField hw
  let nd := Vector.ofFn (Maps.nodeOut (n := n) w)
  let ys := openExports (n * L + b) rawY
  let block := fun i : Fin n => pickWindow ys.1 (L * i.val) L (block_fits L b i)
  let hit := fun i : Fin n => hardWire tab (block i).1
  let symbols := Vector.ofFn fun i : Fin n => Maps.hardSymbol hw keep (hit i).1
  let a := fun i : Fin n => nd[i].1
  let r := fun i : Fin n => symbols[i].1
  have localCost := binaryWithMemory_depth hw m z a r geom hn hm hz
  change
    ys.2 + (∑ i : Fin n, ((block i).2 + (hit i).2)) + (binaryWithMemory hw m z a r).2 +
        (∑ i : Fin n, (nd[i].2 + symbols[i].2)) ≤
      ys.2 + (∑ i : Fin n, ((block i).2 + (hit i).2)) + (binaryDecode hw m z a r).2 +
          (∑ i : Fin n, (nd[i].2 + symbols[i].2)) +
        originalDepthOuterCap M D
  omega

end C200.Protected.Gates
