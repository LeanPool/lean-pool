/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PostExact

/-! # The entire metered postprocessor accepts the very same physical DP -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Resource Finset

/-- Actual code-constructor after full bit convolution. The two meters can
be composed, while the raw kept bitmap stays visible to the field interfaces. -/
def nativePost {R k : ℕ} (L b w : ℕ) (name : Fin R → ℕ → Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den d : ℕ) (g h : G L) :=
  postWire w (jointWidth b L R) num den d (nativeBitDP L b name blank read).1 g h

/-- The native Gaussian DP supplies exactly the normalization, original
integer masses and word-width conditions rather than assuming either. -/
theorem nativePost_exact {R k : ℕ} (L b w : ℕ) (name : Fin R → ℕ → Box) (u T : Fin R → ℝ)
    (valid : ∀ j, (name j b).Valid (u j) (T j) ((1 / 2 : ℚ) ^ b))
    (lo : ∀ j, 0 < (name j b).cold) (hi : ∀ j, 0 < (name j b).hot) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den d : ℕ) (g h : G L) :
    let o := nativePost L b w name blank read num den d g h
    let tab := (bitInner L b (2 ^ w) name blank read num den d g h).1
    let H := jointWidth b L R
    o.table = tab ∧
      (∀ i : Fin (2 * 2 ^ w), o.flags[i] = decide (i ∈ tab.kept)) ∧
        o.cost ≤
          postFee L k H (greedyWidth L w H) num den (d ^ 2) (nativeAlphabet L k).size (2 ^ L)
            (2 * 2 ^ w) :=
  by
  intro o tab H
  have a := native_bitDP_exact L b name u T valid lo hi blank read
  have norm := memo_mass name u T b valid lo hi
  have mass :=
    (nativeNumerators_spec (L := L) (memoTicks name b) (fun _ => b) norm site blank read).2
  let arr := (nativeBitDP L b name blank read).1
  have vals (v : Bundle L k) :
    value arr[(nativeAlphabet L k).index v] =
      nativeNumerators (L := L) (memoTicks name b) site blank read v :=
    by
    simpa [arr, nativeNumerators, counted_dp_eq] using (a.1 ((nativeAlphabet L k).index v)).1
  have sm :
    (∑ v : Bundle L k, value arr[(nativeAlphabet L k).index v]) =
      InnerScan.commonDen L (fun _ : Fin R => b) :=
    by simpa only [vals] using mass
  have bnd : InnerScan.commonDen L (fun _ : Fin R => b) < 2 ^ H :=
    by
    unfold InnerScan.commonDen; apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    simp [H, jointWidth]
  exact
    postWire_exact w H num den d arr g h (fun i => (a.1 i).2) _ sm bnd
      (by unfold H jointWidth; omega)
end C200.Coding.InnerBits
