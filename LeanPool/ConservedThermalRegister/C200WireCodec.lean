/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireHard
public import LeanPool.ConservedThermalRegister.C200OuterOriginalCost

/-! # Same binary coefficient code with the wire-level native encoder/observer joined -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 InnerScan C200.Coding Resource Resource.Binary Finset

/-- Encode the raw binary coefficient message by cached Horner evaluations,
a concrete kept-symbol embedding, and actual native inverse-charge bit wires.
Meter includes real field-op upper charges and all native inverse/copy gates;
materializing the injection itself is separate preprocessing. -/
def wireWrite {L k w n m b : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w) (tab : Tables L k (2 ^ w))
    (room : 2 ^ w ≤ tab.kept.card) (msg : Fin m → Word w) : (Fin (n * L + b) → Bool) × ℕ :=
  letI := wordField hw
  let vals := Vector.ofFn fun i : Fin n => hornerMsg m msg (nodes space i)
  let run := placeW b (fun i : Fin n => tab.centers[keptMap tab.kept room vals[i].1])
  (run.1, run.2 + (∑ i : Fin n, vals[i].2) * fieldOpBudget w + (setupMeter w).2)

/-- Pointwise original stored command and fixed bit/gate budget for the
encoding path. Independent of the message and any stationarity/typicality event. -/
theorem wireWrite_spec {L k w n m b : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w)
    (tab : Tables L k (2 ^ w)) (room : 2 ^ w ≤ tab.kept.card) (msg : Fin m → Word w) :
    (wireWrite (b := b) hw space tab room msg).1 = encodeMsg hw space tab room msg ∧
      (wireWrite (b := b) hw space tab room msg).2 ≤
        n * (40 * (L + 1) ^ 3) + n * (2 * L + 1) + b + n * (2 * m) * fieldOpBudget w +
          2 ^ w * (checkBudget w + 1) :=
  by
  let := wordField hw
  let g := fun i : Fin n =>
    tab.centers[keptMap tab.kept room (hornerMsg m msg (nodes space i)).1]
  have pl := placeW_spec b g
  have sh : ∀ i : Fin n, (hornerMsg m msg (nodes space i)).2 = 2 * m := fun i =>
    congrArg Prod.snd (hornerMsg_spec m msg _)
  have setup := (setupMeter_spec w).2
  constructor
  · simpa [wireWrite, encodeMsg, g] using pl.1
  · apply
      LE.le.trans _
        (Nat.add_le_add_right (Nat.add_le_add_right pl.2 _) _ |>.trans
          (Nat.add_le_add_left setup _))
    simp [wireWrite, g, sh]

/-- Gate-cost envelope for the exact native block decision, including the
local charge window, all candidates and the worst-case non-unit-cost ROM reads. -/
def blockCost (L k m W : ℕ) : ℕ :=
  (k + 1) * (2 * L + 1 + L * ((L + 1) * (11 * L + 5) + 14 * L + 7)) +
    (2 * m) * (W * (4 * (nativeAlphabet L k).size + (k + 1) * (23 * L + 3) + 1) + 1)

/-- Open the global registers once, test every true local packet with a
wire-level hard decision, and actually invoke the binary outer solver once.
No label, latent noise, decoded word, or guessed message is input. -/
def wireReadMsg {L k w n m b : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w) (tab : Tables L k (2 ^ w))
    (z : ℕ) (rawY : Fin (k + 1) → List Bool) : Vector (Word w) m × ℕ :=
  letI := wordField hw
  let ys := openW (n * L + b) rawY
  let evals :=
    Vector.ofFn fun i : Fin n =>
      let loc := localW ys.1 (L * i.val) L (block_fits L b i)
      let hit := hardWire tab loc.1
      let symbol : Word w := (hit.1.map (backMap tab.kept)).getD 0
      (symbol, loc.2 + hit.2)
  let out := binaryDecode hw m z (nodes space) (fun i => evals[i].1)
  (out.1, ys.2 + (∑ i : Fin n, evals[i].2) + out.2)

/-- End-to-end raw binary decoding: same original degree-m message vector
for all observed packets, including impossible/incorrect/out-of-radius ones.
The upper bound distinguishes global inversion, the actual local hard circuits
and finite-field construction/solve. The symbol-map preparation/reads remain
separate and are never identified with thermal elapsed time. -/
theorem wireReadMsg_spec {L k w n m b : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w)
    (tab : Tables L k (2 ^ w)) (z : ℕ) (rawY : Fin (k + 1) → List Bool) :
    (∀ j : Fin m,
        (wireReadMsg (b := b) (m := m) hw space tab z rawY).1[j] =
          decodeMsg hw space tab z (fun i => residue (n * L + b) (rawY i)) j) ∧
      (wireReadMsg (b := b) (m := m) hw space tab z rawY).2 ≤
        (k + 1) * (40 * (n * L + b + 1) ^ 3) + n * blockCost L k (2 ^ w) tab.carry.length +
          (2 ^ w * (checkBudget w + 1) +
            (n * (m + 4 * z + 1) + 2 * (n + 1) * (m + z + z) * (m + z + z + 1) + 2 * m * z) *
              fieldOpBudget w) :=
  by
  let := wordField hw
  let d := n * L + b
  let Y := fun j => residue d (rawY j)
  let ys := openW d rawY
  have op := openW_spec d rawY
  let loc := fun i : Fin n => localW ys.1 (L * i.val) L (block_fits L b i)
  let test := fun i : Fin n => hardWire tab (loc i).1
  let sym := fun i : Fin n => ((test i).1.map (backMap tab.kept)).getD (0 : Word w)
  have eq (i : Fin n) :
    sym i = observedSymbol (b := b) tab (backMap tab.kept) (observedBuf Y).1 i :=
    by
    have leq := (localW_spec ys.1 (L * i.val) L (block_fits L b i)).1
    have teq := (hardWire_spec tab (loc i).1).1
    unfold sym; change ((hardWire tab (loc i).1).1.map _).getD 0 = _
    rw [teq]; unfold observedSymbol; rw [← op.1]; dsimp only [ys, loc] at leq ⊢; rw [leq]
  have bound (i : Fin n) : (loc i).2 + (test i).2 ≤ blockCost L k (2 ^ w) tab.carry.length :=
    Nat.add_le_add (localW_spec ys.1 (L * i.val) L (block_fits L b i)).2
      (hardWire_spec tab (loc i).1).2
  have sum := sum_le_sum (s := univ) (fun i _ => bound i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have outer := (binaryDecode_spec hw m z (nodes space) sym).2
  constructor
  · intro j
    have se :
      sym = fun i => observedSymbol (b := b) tab (backMap tab.kept) (observedBuf Y).1 i :=
      funext eq
    have go :=
      congrArg (fun f : Fin n → Word w => (binaryDecode hw m z (nodes space) f).1[j]) se
    simpa [wireReadMsg, decodeMsg, sym, test, loc, ys, d, Y] using go
  · have go := Nat.add_le_add (Nat.add_le_add op.2 sum) outer
    simpa [wireReadMsg, sym, test, loc, ys, d] using go

end C200.Coding.InnerBits
