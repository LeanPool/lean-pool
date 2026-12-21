/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHalfFamilies
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleBurkeProjections
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleForwardReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleVerticalCut

/-! # Brownian rectangle input law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The drift-free Brownian inputs in forward row order, with the horizontal
boundary sign on row zero (`eq:BDPstatcoupling`, Brownian tail route, Step 1). -/
noncomputable def rectangleBrownianInput {n : ℕ+}
    (M : StationaryOCY.LastPassageModel n.val) (i : Fin (n.val + 1)) : C(ℝ≥0, ℝ) :=
  if i = 0 then -reversedIncrementHalfPath 0 (M.val i.rev)
  else reversedIncrementHalfPath 0 (M.val i.rev)

/-- The full horizontal rectangle profiles are the Brownian inputs with unit
drift on row zero (`eq:BDPstatcoupling`). -/
theorem horizontalProfiles_eq_rectangleBrownianInput {n : ℕ+}
    (M : StationaryOCY.LastPassageModel n.val) (i : Fin (n.val + 1)) (t : ℝ≥0) :
    horizontalProfiles M.val (0 : Fin (n.val + 1)) i t =
      rectangleBrownianInput M i t + (if i = 0 then (t : ℝ) else 0) := by
  -- Reversing row zero selects the terminal KH input and reverses its sign.
  by_cases hi : i = 0
  · subst i
    simp only [horizontalProfiles, Fin.val_zero, ite_true, ContinuousMap.coe_mk,
      rectangleBrownianInput, Fin.rev_zero, ContinuousMap.neg_apply,
      reversedIncrementHalfPath_apply, zero_sub]
    ring
  · -- Positive forward rows have literal KH index n-i.
    have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hrow : (⟨n.val - i.val, by omega⟩ : Fin (n.val + 1)) = i.rev := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    simp only [horizontalProfiles, hval, ite_false, ContinuousMap.coe_mk,
      rectangleBrownianInput, hi, reversedIncrementHalfPath_apply, zero_sub, add_zero,
      hrow]

/-- Every row in a full-rectangle vertical branch reads the same positive-row
Brownian input at offset `n-q` (`eq:BDPstatcoupling`). -/
theorem verticalProfiles_eq_rectangleBrownianInput {n : ℕ+}
    (M : StationaryOCY.LastPassageModel n.val) (q : Fin (n.val + 1))
    (hqn : q < Fin.last n.val) (i : Fin (q.val + 1)) (t : ℝ≥0) :
    verticalProfiles M.val (0 : Fin (n.val + 1)) q (Fin.zero_le q) i t =
      rectangleBrownianInput M ⟨n.val - q.val + i.val, by omega⟩ t := by
  have hrow : (⟨n.val - q.val + i.val, by omega⟩ : Fin (n.val + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    have hq : q.val < n.val := hqn
    simp only [Fin.val_zero] at hv
    omega
  change horizontalProfiles M.val (0 : Fin (n.val + 1))
    (⟨n.val - q.val + i.val, by omega⟩ : Fin (n.val + 1)) t = _
  rw [horizontalProfiles_eq_rectangleBrownianInput]
  simp only [hrow, ite_false, add_zero]

/-- The rate-one stationary rectangle has independent exponential vertical
inputs and independent standard Brownian path inputs on its original model
space (`thm:BDPBurke`, `eq:BDPstatdecomp`, `eq:BDPstatcoupling`; Brownian tail
route, Step 1). -/
theorem rectangle_input_law (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    IndepFun (fun M i => boundaryIncrement i M) (fun M i => rectangleBrownianInput M i) P ∧
      iIndepFun (fun i M => rectangleBrownianInput M i) P ∧
      (∀ i, IsBrownianReal (fun t M => rectangleBrownianInput M i t) P) ∧
      P.map (fun M => (fun i => boundaryIncrement i M, fun i => rectangleBrownianInput M i)) =
        (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
          (Measure.pi (fun i : Fin (n.val + 1) =>
            P.map (fun M => rectangleBrownianInput M i))) := by
  classical
  -- Each vertical coordinate is the difference of two forward-half readouts.
  have hread (i : Fin n.val) :
      ∃ d : (Fin (n.val + 1) → C(ℝ≥0, ℝ)) → ℝ, Measurable d ∧
        ∀ M : StationaryOCY.LastPassageModel n.val,
          d (fun j => forwardIncrementHalfPath 0 (M.val j)) = boundaryIncrement i M := by
    obtain ⟨gk, gl, _, _, hd, he⟩ :=
      exists_measurable_forwardRectangleDifference i.rev.castSucc i.rev.succ
    refine ⟨fun f => gk f - gl f, hd, ?_⟩
    intro M
    dsimp only
    rw [he M]
    simp only [boundaryIncrement, StationaryOCY.lppVertical, neg_sub]
  choose d hd hde using hread
  let D : (Fin (n.val + 1) → C(ℝ≥0, ℝ)) → (Fin n.val → ℝ) := fun f i => d i f
  have hD : Measurable D := measurable_pi_iff.mpr hd
  -- Row reversal and the row-zero sign are deterministic Borel operations.
  let sign : Fin (n.val + 1) → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) :=
    fun i w => if i = 0 then -w else w
  have hsign (i : Fin (n.val + 1)) : Measurable (sign i) := by
    by_cases hi : i = 0
    · simpa only [sign, hi, ite_true] using
        (measurable_neg : Measurable (fun w : C(ℝ≥0, ℝ) => -w))
    · simp only [sign, hi, ite_false]
      exact measurable_id
  let S : (Fin (n.val + 1) → C(ℝ≥0, ℝ)) → (Fin (n.val + 1) → C(ℝ≥0, ℝ)) :=
    fun f i => sign i (f i.rev)
  have hS : Measurable S := measurable_pi_iff.mpr fun i =>
    (hsign i).comp (measurable_pi_apply i.rev)
  have hE : (fun M : StationaryOCY.LastPassageModel n.val =>
      D (fun j => forwardIncrementHalfPath 0 (M.val j))) =
      (fun M i => boundaryIncrement i M) := by
    funext M i
    exact hde i M
  have hG : (fun M : StationaryOCY.LastPassageModel n.val =>
      S (fun j => reversedIncrementHalfPath 0 (M.val j))) =
      (fun M i => rectangleBrownianInput M i) := rfl
  -- The two complete half-families are independent on the original measure.
  have hblocks := (independent_increment_half_families hB hind 0).comp hD hS
  change IndepFun
    (fun M => D (fun j => forwardIncrementHalfPath 0 (M.val j)))
    (fun M => S (fun j => reversedIncrementHalfPath 0 (M.val j))) P at hblocks
  rw [hE, hG] at hblocks
  -- Reverse the independent coordinates, then apply their coordinate sign maps.
  have hrev := (iIndepFun_reversedIncrementHalfPath hind 0).precomp
    (Fin.rev_injective (n := n.val + 1))
  have hinputs : iIndepFun (fun i M => rectangleBrownianInput M i) P :=
    hrev.comp sign hsign
  have hBrownian (i : Fin (n.val + 1)) :
      IsBrownianReal (fun t M => rectangleBrownianInput M i t) P := by
    have hi := (isBrownianReal_increment_half_families hB 0).2 i.rev
    by_cases hz : i = 0
    · convert hi.neg using 1
      funext t M
      simp only [rectangleBrownianInput, hz, ite_true, ContinuousMap.neg_apply,
        Pi.neg_apply]
    · simpa only [rectangleBrownianInput, hz, ite_false] using hi
  -- Path-valued measurability follows from the actual two-sided path laws.
  have hGm (i : Fin (n.val + 1)) :
      AEMeasurable (fun M => rectangleBrownianInput M i) P :=
    (hsign i).comp_aemeasurable
      ((continuous_reversedIncrementHalfPath 0).measurable.comp_aemeasurable
        (hB i.rev).aemeasurable_and_zero_provider.1)
  have hEm : AEMeasurable (fun M i => boundaryIncrement i M) P :=
    AEMeasurable.of_eval fun i =>
      ((boundaryIncrement_independent_hasLaw n P hB hind).2 i).aemeasurable
  refine ⟨hblocks, hinputs, hBrownian, ?_⟩
  -- Factor the joint law, then insert the exponential and Brownian product laws.
  rw [hblocks.map_prod_eq_prod_map_map hEm (AEMeasurable.of_eval hGm),
    boundaryIncrement_map_eq_pi n P hB hind, hinputs.map_fun_eq_pi_map hGm]

end PathLaws.DL

end
