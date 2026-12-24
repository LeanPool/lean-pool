/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.BlppBurke
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.LppTerminalLevel
public import Mathlib.Data.Fin.Rev
public import Mathlib.Probability.Independence.Basic

/-! Rate-one projections of stationary Brownian last passage, from
`thm:BDPBurke`, `eq:BDPstatdecomp`, and `eq:BDPstatcoupling`.
The sealed KH inputs are `cor:BLPP-Burke` and `eq:BLPP-value`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- The rate-one boundary increment in forward row order
(`eq:BDPstatdecomp`); KH levels run in the reverse order. -/
noncomputable def boundaryIncrement {n : ℕ+} (i : Fin n.val)
    (M : StationaryOCY.LastPassageModel n.val) : ℝ :=
  -StationaryOCY.lppVertical M 0 i.rev

/-- The rate-one boundary increments are independent exponentials of mean one
(`thm:BDPBurke`, via KH `cor:BLPP-Burke` at the zero cut). -/
theorem boundaryIncrement_independent_hasLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    iIndepFun (boundaryIncrement (n := n)) P ∧
      ∀ i, HasLaw (boundaryIncrement i) (expMeasure 1) P := by
  let x : StationaryOCY.DownRightPath n := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hburke := StationaryOCY.blpp_burke n P hB hind x
  -- Select vertical outputs in forward row order, then negate each coordinate.
  have hinj : Function.Injective
      (fun i : Fin n.val => (Sum.inr i.rev : Fin (n.val + 1) ⊕ Fin n.val)) := by
    intro i j hij
    exact Fin.rev_injective (Sum.inr_injective hij)
  have hvertical : iIndepFun
      (fun i : Fin n.val => fun M : StationaryOCY.LastPassageModel n.val =>
        StationaryOCY.lppVertical M 0 i.rev) P :=
    hburke.1.precomp hinj
  constructor
  · exact hvertical.comp (fun _ => fun z : ℝ => -z) (fun _ => measurable_neg)
  · intro i
    exact hburke.2.2.1 i.rev

/-- The complete rate-one boundary vector has the exponential product law
(`thm:BDPBurke`, in the row order of `eq:BDPstatcoupling`). -/
theorem boundaryIncrement_map_eq_pi (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    P.map (fun M i => boundaryIncrement i M) =
      Measure.pi (fun _ : Fin n.val => expMeasure 1) := by
  obtain ⟨h_indep, h_law⟩ := boundaryIncrement_independent_hasLaw n P hB hind
  -- Burke's coordinate laws supply both measurability and each product factor.
  rw [iIndepFun.map_fun_eq_pi_map (fun i => (h_law i).aemeasurable) h_indep]
  simp only [(h_law _).map_eq]

private theorem sum_reverse_differences {n : ℕ} (f : Fin (n + 1) → ℝ)
    (r : ℕ) (hr : r ≤ n) :
    (∑ i : Fin r, (f ⟨n - (i.val + 1), by omega⟩ - f ⟨n - i.val, by omega⟩)) =
      f ⟨n - r, by omega⟩ - f (Fin.last n) := by
  induction r with
  | zero => simp only [Fin.sum_univ_zero, Nat.sub_zero, Fin.last, sub_self]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    ring

/-- The boundary value at any zero-time KH level is the sum of the first
`n-q` forward increments (`eq:BDPstatdecomp`, with KH `eq:BLPP-value`).
This is a pointwise identity, including the empty sum on the terminal row. -/
theorem boundaryIncrement_sum (n : ℕ+) (M : StationaryOCY.LastPassageModel n.val)
    (q : Fin (n.val + 1)) :
    StationaryOCY.L M 0 q - M.val (Fin.last n.val) 0 =
      ∑ i : Fin (n.val - q.val), boundaryIncrement ⟨i.val, by omega⟩ M := by
  -- Expand each negative vertical increment into adjacent reversed levels.
  have hterm (i : Fin (n.val - q.val)) :
      boundaryIncrement (n := n) ⟨i.val, by omega⟩ M =
        StationaryOCY.L M 0 ⟨n.val - (i.val + 1), by omega⟩ -
          StationaryOCY.L M 0 ⟨n.val - i.val, by omega⟩ := by
    have hcast : (⟨i.val, by omega⟩ : Fin n.val).rev.castSucc =
        (⟨n.val - (i.val + 1), by omega⟩ : Fin (n.val + 1)) := by
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.val_rev]
    have hsucc : (⟨i.val, by omega⟩ : Fin n.val).rev.succ =
        (⟨n.val - i.val, by omega⟩ : Fin (n.val + 1)) := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_rev]
      omega
    simp only [boundaryIncrement, StationaryOCY.lppVertical, hcast, hsucc, neg_sub]
  simp_rw [hterm]
  -- Telescope the adjacent levels and identify the original terminal input.
  rw [sum_reverse_differences (fun k => StationaryOCY.L M 0 k) _ (by omega)]
  have hq : (⟨n.val - (n.val - q.val), by omega⟩ : Fin (n.val + 1)) = q :=
    Fin.ext (by dsimp; omega)
  rw [hq, StationaryOCY.lpp_terminal_level]

/-- At every original cut the duration minus the level-zero horizontal
increment has mean `T` and variance `T` (`eq:BDPstatcoupling`, via KH
`cor:BLPP-Burke`). The law also includes duration zero. -/
theorem stationary_horizontal_const_sub_hasLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (a : ℝ) (T : ℝ≥0) :
    HasLaw (fun M => (T : ℝ) + StationaryOCY.L M a 0 -
      StationaryOCY.L M (a + T) 0) (gaussianReal (T : ℝ) T) P := by
  let x : StationaryOCY.DownRightPath n := ⟨fun _ => a, fun _ _ _ => le_rfl⟩
  have hburke := StationaryOCY.blpp_burke n P hB hind x
  -- At KH level zero the horizontal interval contains every nonnegative time.
  have hT : T ∈ StationaryOCY.horizontalInterval x 0 := by
    norm_num [StationaryOCY.horizontalInterval]
  have hincrement : HasLaw
      (fun M => StationaryOCY.L M (a + T) 0 - StationaryOCY.L M a 0)
      (gaussianReal 0 T) P := by
    have h := (hburke.2.1 0).2.1 ⟨T, hT⟩
    convert h using 1
    funext M
    change (StationaryOCY.L M (a + T) 0 - StationaryOCY.L M a 0) =
      (StationaryOCY.L M (a + T) 0 - StationaryOCY.L M a 0)
    rfl
  -- Subtract that centered Gaussian increment from the duration.
  have h := gaussianReal_const_sub hincrement (T : ℝ)
  simp only [sub_zero] at h
  convert h using 1
  funext M
  ring

end PathLaws.DL

end
