/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GreedyMinGates

/-! # Actual word-level construction of the manuscript's pre-expurgation codebook -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- Cost of one center-score query over an upper bound on the number of prior
centers. -/
def bumpPrice (L H W J : ℕ) :=
  J * (macPrice W + (2 * (9 * L + 1 + H * (4 * 2 ^ L)) + 10 * W + 1)) + 2 * W + 1

/-- Materialize all old centers once. The wide register W stores whole
unsigned comparisons, while L native wires address the current challenger. -/
def bookGate {L : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool) : (j : ℕ) → Vector (G L) j × ℕ
  | 0 => (Vector.ofFn Fin.elim0, 0)
  | j + 1 =>
    let old := bookGate H W t j
    let f := bumpWire H W t (fun i : Fin j => old.1[i])
    let first := f 0
    let best := minW (W + L) f 0 first.1 (residues L)
    (old.1.push best.1, old.2 + first.2 + best.2 + L * (j + 1) + 1)

/-- The compiler-checked stable greedy book uses the same signed risk
lookups, cached incumbent, original enumeration and all original ties. -/
theorem bookGate_spec {L : ℕ} (H W J : ℕ) (pos : 0 < W) (hw : H ≤ W)
    (t : Fin (2 ^ L) → List Bool) (width : ∀ i, (t i).length = H)
    (D : ℕ) (bd : ∀ x, riskNum t x ≤ D) (fit : 2 * J * D < 2 ^ W)
    (j : ℕ) (hj : j ≤ J) : (bookGate H W t j).1 = intBook L (riskNum t) j ∧
    (bookGate H W t j).2 ≤ j * ((2 ^ L + 1) * (bumpPrice L H W J + 6 * W + (W + L) + 1) +
      L * J + 1) := by
  induction j with
  | zero => simp [bookGate, intBook]
  | succ j ih =>
    have hj' : j ≤ J := by omega
    have prev := ih hj'
    let c := fun i : Fin j => (bookGate H W t j).1[i]
    let f := bumpWire H W t c
    have fs (x : G L) : value (f x).1 = bumpNum (riskNum t) c x ∧
        (f x).1.length = W ∧ (f x).2 ≤ bumpPrice L H W J := by
      have small : 2 * j * D ≤ 2 * J * D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj')
      have s := bumpWire_spec H W pos hw t width c x
        ((bump_width (riskNum t) D bd c x).trans_lt (small.trans_lt fit))
      refine ⟨s.1, s.2.1, s.2.2.trans ?_⟩
      unfold bumpPrice
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj') _) _
    have b := minW_spec (W + L) W (bumpPrice L H W J) f
      (bumpNum (riskNum t) c) fs 0 (f 0).1 (fs 0).2.1 (residues L)
    constructor
    · change (bookGate H W t j).1.push (minW (W + L) f 0 (f 0).1 (residues L)).1 = _
      rw [b.1, (fs 0).1]
      simp [c, prev.1, intBook]
    · have cost := b.2
      have fc := (fs 0).2.2
      rw [show (residues L).length = 2 ^ L by simp [residues]] at cost
      let A := bumpPrice L H W J + 6 * W + (W + L) + 1
      have first : (f 0).2 ≤ A := fc.trans (by dsimp [A]; omega)
      have top : L * (j + 1) ≤ L * J := Nat.mul_le_mul_left _ hj
      have z := prev.2
      change (bookGate H W t j).2 + (f 0).2 +
          (minW (W + L) f 0 (f 0).1 (residues L)).2 + L * (j + 1) + 1 ≤
        (j + 1) * ((2 ^ L + 1) * A + L * J + 1)
      let T := (2 ^ L + 1) * A + L * J + 1
      have one : (f 0).2 + (minW (W + L) f 0 (f 0).1 (residues L)).2 + L * (j + 1) + 1 ≤ T := by
        have cb : (minW (W + L) f 0 (f 0).1 (residues L)).2 ≤ 2 ^ L * A := cost
        dsimp only [T]
        rw [Nat.add_mul, one_mul]
        omega
      calc
        _ = (bookGate H W t j).2 +
            ((f 0).2 + (minW (W + L) f 0 (f 0).1 (residues L)).2 + L * (j + 1) + 1) := by omega
        _ ≤ j * T + T := Nat.add_le_add z one
        _ = (j + 1) * T := by ring
end C200.Coding.InnerBits
