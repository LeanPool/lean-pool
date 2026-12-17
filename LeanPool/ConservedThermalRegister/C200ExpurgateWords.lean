/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GreedyBookGates

/-! # Bit-level numerator preparation for the exact native expurgation test -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- Scan a known center index against the full finite list. Each row omits
its known diagonal by static wire selection, never an observed-data test. -/
def ownRiskWord {L j : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool) (c : Fin j → G L)
    (i : Fin j) :=
  let v := Vector.ofFn fun z : Fin j => riskW H t (c z) (c i)
  sumIfW W j (fun z => v[z].1) (fun z => (decide (i ≠ z), v[z].2))

theorem ownRiskWord_spec {L j : ℕ} (H W : ℕ) (pos : 0 < W) (hw : H ≤ W)
    (t : Fin (2 ^ L) → List Bool) (width : ∀ i, (t i).length = H) (c : Fin j → G L)
    (i : Fin j) (fit : wordNum (riskNum t) c i < 2 ^ W) :
    value (ownRiskWord H W t c i).1 = wordNum (riskNum t) c i ∧
      (ownRiskWord H W t c i).1.length = W ∧
        (ownRiskWord H W t c i).2 ≤
          j * (macPrice W + 9 * L + 1 + H * (4 * 2 ^ L)) + 2 * W + 1 :=
  by
  let a := fun z : Fin j => (riskW H t (c z) (c i)).1
  let g := fun z : Fin j => (decide (i ≠ z), (riskW H t (c z) (c i)).2)
  have w (z : Fin j) : (a z).length ≤ W := by
    simpa [a, (riskW_spec H t width ..).1, width] using hw
  have e : (∑ z, if (g z).1 then value (a z) else 0) = wordNum (riskNum t) c i := by
    unfold wordNum; apply sum_congr rfl; intro z _;
    by_cases iz : i = z <;> simp [a, g, iz, (riskW_spec H t width ..).1, riskNum]
  have s :=
    sumIfW_spec W j pos a g w _ (fun z => (riskW_spec H t width (c z) (c i)).2)
      (e.trans_lt fit)
  rw [e] at s
  simpa [ownRiskWord, a, g, Nat.add_assoc] using s

/-- Gather the global displacement numerator once, before checking each
individual word. Fixed row addresses are just the order of the stored array. -/
def alphabetTotal {L : ℕ} (W : ℕ) (t : Fin (2 ^ L) → List Bool) :=
  totalW W (2 ^ L) (fun i => (t i, (t i).length))

theorem arrayTotal_eq {L : ℕ} (t : Fin (2 ^ L) → List Bool) :
    (∑ i, value (t i)) = ∑ x : G L, riskNum t x :=
  by
  let e : Fin (2 ^ L) ≃ G L :=
    { toFun := fun i => (i.val : G L)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  have h (i : Fin (2 ^ L)) : riskNum t (e i) = value (t i) := by
    unfold riskNum; congr 2
    exact e.left_inv i
  simpa only [h] using e.sum_comp (riskNum t)

theorem alphabetTotal_spec {L : ℕ} (H W : ℕ) (pos : 0 < W) (hw : H ≤ W)
    (t : Fin (2 ^ L) → List Bool) (width : ∀ i, (t i).length = H)
    (fit : (∑ x : G L, riskNum t x) < 2 ^ W) :
    value (alphabetTotal W t).1 = (∑ x : G L, riskNum t x) ∧
      (alphabetTotal W t).1.length = W ∧
        (alphabetTotal W t).2 ≤ 2 ^ L * (macPrice W + H) + 2 * W + 1 :=
  by
  have s :=
    totalW_spec W (2 ^ L) pos (fun i => (t i, (t i).length)) (fun i => (width i).le.trans hw)
      H (fun i => (width i).le) ((arrayTotal_eq t).trans_lt fit)
  simpa [alphabetTotal, arrayTotal_eq] using s
end C200.Coding.InnerBits
