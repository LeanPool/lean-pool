/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200AddressCost

/-! # Computational native charge interfaces used by the public observable decoder -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding
variable {d L k : ℕ}

/-- Forward packing of a bit block with counted, rolling signed weights.
No repeated recursive expansions of the manuscript's recurrence. -/
def packBuf : (d : ℕ) → (Fin d → Bool) → ℤ × ℕ
  | 0, _ => (0, 0)
  | n + 1, b =>
    let w := getWeight n
    let pre := packBuf n (fun i => b i.castSucc)
    (2 * pre.1 + w.1.2 * bit (b (Fin.last n)), pre.2 + w.2 + 1)

/-- Exact unreduced original address and at most d² elementary signed updates. -/
theorem packBuf_spec (d : ℕ) (b : Fin d → Bool) :
    (packBuf d b).1 = raw d (fun i => bit (b i)) ∧ (packBuf d b).2 ≤ d ^ 2 := by
  induction d with
  | zero => simp [packBuf, raw]
  | succ n ih =>
    have h := ih (fun i => b i.castSucc)
    simp [packBuf, raw, getWeight_spec, adjacent_eq, h.1]
    nlinarith only [h.2]

/-- Unreduced signed forward block accumulators also use only linearly many
bits. For the restricted Boolean command, no Gaussian amplitude enters. -/
theorem pack_magnitude (d : ℕ) (b : Fin d → Bool) : |(packBuf d b).1| ≤ (7 : ℤ) ^ d := by
  induction d with
  | zero => simp [packBuf]
  | succ n ih =>
    let x := (packBuf n (fun i => b i.castSucc)).1
    let f := (adjacent n).2
    have bx : |x| ≤ (7 : ℤ) ^ n := ih _
    have bf : |f| ≤ (7 : ℤ) ^ n :=
      (adjacent_bound n).2.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
    have xx := abs_le.mp bx
    have ff := abs_le.mp bf
    simp only [packBuf, getWeight_spec, pow_succ]
    change |2 * x + f * bit (b (Fin.last n))| ≤ _
    cases hb : b (Fin.last n) <;>
      simp only [bit, Bool.false_eq_true, ite_false, ite_true, mul_zero, mul_one, add_zero]
    all_goals apply abs_le.mpr; constructor <;> linarith [show (0 : ℤ) ≤ 7 ^ n by positivity]

/-- Store one inverse charge per original global export so multiple blocks
do not redo the inverse or depend on a hidden raw thermal sample. -/
def observedBuf (y : Fin (k + 1) → G d) : Vector (Vector Bool d) (k + 1) × ℕ :=
  let tab := Vector.ofFn fun j : Fin (k + 1) => unpackBuf d ((y j).val : ℤ)
  (tab.map Prod.fst, ∑ j : Fin (k + 1), tab[j].2)

/-- On arbitrary input each buffer is the actual representative used by the
manuscript, and all K global inverses together cost at most K d² updates. -/
theorem observedBuf_spec (y : Fin (k + 1) → G d) :
    (∀ j : Fin (k + 1),
        ∀ i : Fin d,
          (observedBuf y).1[j][i] = (C200.Entropy.Pulse.addressEquiv d).symm (y j) i) ∧
      (observedBuf y).2 ≤ (k + 1) * d ^ 2 :=
  by
  constructor
  · intro j i
    simpa [observedBuf, ← unpack_eq] using (unpackBuf_spec d ((y j).val : ℤ)).1 i
  · unfold observedBuf; dsimp
    calc
      _ ≤ ∑ _ : Fin (k + 1), d ^ 2 := by
        apply Finset.sum_le_sum; intro j _
        simpa using (unpackBuf_spec d ((y j).val : ℤ)).2
      _ = _ := by simp

/-- Compute a block window using only stored global exports and explicit
forward packing. Addresses are reduced in exactly the native group G L. -/
def localPacket (tab : Vector (Vector Bool d) (k + 1)) (a L : ℕ) (fit : a + L ≤ d) :
    Bundle L k := fun j => ((packBuf L (fun i => tab[j][segment d a L fit i])).1 : G L)

/-- Efficiently computed local packet equals the previous abstract-inverse
exportWindow for every packet, including impossible and noisy exports. -/
theorem localPacket_eq (y : Fin (k + 1) → G d) (a L : ℕ) (fit : a + L ≤ d) :
    localPacket (observedBuf y).1 a L fit = exportWindow a L fit y :=
  by
  funext j
  simp only [localPacket, (packBuf_spec ..).1, (observedBuf_spec y).1, exportWindow, addr, Q]

end C200.Coding.InnerBits
