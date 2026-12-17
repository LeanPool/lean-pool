/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WirePeel

/-! # Charge-native input/output interface of the same actual code, with Boolean gate budgets -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Entropy.Pulse Finset U3 Resource Resource.Binary InnerScan C200.Coding

/-- Store one binary field-selected native address in each of the n blocks.
Every address inversion runs on its L-bit wire encoding. -/
def placeW (b : ℕ) {n L : ℕ} (g : Fin n → G L) : (Fin (n * L + b) → Bool) × ℕ :=
  let blocks := Vector.ofFn fun i : Fin n => inverseWires L (word L (g i).val)
  (Fin.append ((blockEquiv Bool n L).symm (fun i j => blocks[i].1[j])) (fun _ => false),
    (∑ i : Fin n, blocks[i].2) + n * (2 * L + 1) + b)

/-- The immutable binary command is exactly the original placed code; the
counter includes all inversions and a linear serialization/copy allowance. -/
theorem placeW_spec (b : ℕ) {n L : ℕ} (g : Fin n → G L) :
    (placeW b g).1 = placeBuf b g ∧
      (placeW b g).2 ≤ n * (40 * (L + 1) ^ 3) + n * (2 * L + 1) + b :=
  by
  have rel (i : Fin n) : residue L (word L (g i).val) = ((g i).val : ℤ) := by
    simp [residue, (word_spec _ _ (g i).val_lt).1]
  have spec (i : Fin n) := inverseWires_spec L (word L (g i).val) (g i).val (rel i)
  constructor
  · unfold placeW placeBuf; dsimp only
    congr 2; funext i j; simpa using ((spec i).1 j).trans ((unpackBuf_spec ..).1 j).symm
  · have c := sum_le_sum (s := univ) (fun (i : Fin n) _ => (spec i).2)
    simpa [placeW] using c

/-- Decode the original observed K charges to stored d-bit strings just once.
Accepts the raw binary registers, with no thermal state or hidden error as input. -/
def openW (d : ℕ) {k : ℕ} (rawY : Fin (k + 1) → List Bool) :
    Vector (Vector Bool d) (k + 1) × ℕ :=
  let rs := Vector.ofFn fun j : Fin (k + 1) => inverseWires d (rawY j)
  (rs.map Prod.fst, ∑ j : Fin (k + 1), rs[j].2)

/-- Raw interface agrees on *arbitrary* noisy registers, not just on correct
codewords. All K original charge inversions cost O(K d^3) gates. -/
theorem openW_spec (d : ℕ) {k : ℕ} (rawY : Fin (k + 1) → List Bool) :
    (openW d rawY).1 = (observedBuf (fun i => residue d (rawY i))).1 ∧
      (openW d rawY).2 ≤ (k + 1) * (40 * (d + 1) ^ 3) :=
  by
  let g := fun i => residue d (rawY i)
  have spec (i : Fin (k + 1)) :=
    inverseWires_spec d (rawY i) ((g i).val : ℤ) (by change g i = _; simp)
  constructor
  · apply Vector.ext; intro i hi
    apply Vector.ext; intro j hj
    simpa [openW, observedBuf, g] using
      ((spec ⟨i, hi⟩).1 ⟨j, hj⟩).trans ((unpackBuf_spec ..).1 _).symm
  · have c := sum_le_sum (s := univ) (fun (i : Fin (k + 1)) _ => (spec i).2)
    simpa [openW] using c

/-- Repack a true contiguous block via the stated wire-level recurrence.
Its semantic group value is only the interface to the already verified inner test. -/
def localW {d k : ℕ} (ys : Vector (Vector Bool d) (k + 1)) (a L : ℕ) (fit : a + L ≤ d) :
    Bundle L k × ℕ :=
  let rs :=
    Vector.ofFn fun j : Fin (k + 1) => packWires L L (fun i => ys[j][segment d a L fit i])
  (fun j => residue L rs[j].1, ∑ j : Fin (k + 1), rs[j].2)

/-- Exact native local observation and total counted bit cost on all K coordinates. -/
theorem localW_spec {d k : ℕ} (ys : Vector (Vector Bool d) (k + 1)) (a L : ℕ)
    (fit : a + L ≤ d) :
    (localW ys a L fit).1 = localPacket ys a L fit ∧
      (localW ys a L fit).2 ≤
        (k + 1) * (2 * L + 1 + L * ((L + 1) * (11 * L + 5) + 14 * L + 7)) :=
  by
  let bits := fun (j : Fin (k + 1)) i => ys[j][segment d a L fit i]
  have spec (j : Fin (k + 1)) := packWires_spec L L (bits j)
  constructor
  · funext j
    simpa [localW, localPacket, bits, (packBuf_spec ..).1] using (spec j).1
  · have c := sum_le_sum (s := univ) (fun (j : Fin (k + 1)) _ => (spec j).2.2)
    simpa [localW, bits] using c

end C200.Coding.InnerBits
