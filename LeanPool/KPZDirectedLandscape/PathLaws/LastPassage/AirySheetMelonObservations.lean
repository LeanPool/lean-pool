/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetJointWeakLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCoupledIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryClosePathMeetingIndicator
public import Mathlib.Tactic

/-! # Finite melon observations for the Airy-sheet coupling -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal

namespace PathLaws.DL

/-- The bottom-to-top profiles evaluated in the nonnegative physical melon window. -/
noncomputable def sheetMelonRows {n : ℕ} (w : Fin (n + 1) → NonnegativePath) : RowProfiles n :=
  fun i => (w i.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩

/-- Taking the finite melon profiles is continuous, by `ContinuousMap.continuous_precomp`. -/
theorem continuous_sheetMelonRows (n : ℕ) :
    Continuous (sheetMelonRows (n := n)) := by
  -- Evaluate each reversed row after continuous precomposition.
  apply continuous_pi
  intro i
  exact (ContinuousMap.continuous_precomp
    (⟨Real.toNNReal, continuous_real_toNNReal⟩ : C(ℝ, ℝ≥0))).comp (continuous_apply i.rev)

/-- The full row slice in the coupled optimizer is the physical melon profile. -/
theorem sheetMelonRows_fullSlice {n : ℕ} (w : Fin (n + 1) → NonnegativePath) :
    rowSlice (sheetMelonRows w) 0 (Fin.last n) (by simp) = sheetMelonRows w := by
  funext i
  unfold rowSlice
  congr 1
  apply Fin.ext
  simp

/-- The ranked jump at the literal physical source window of DOV E:pi-tt,
read through the inverse affine clock. -/
noncomputable def sheetMelonJumpAt {n : ℕ} (w : Fin (n + 1) → NonnegativePath)
    (a : TimeInterval) (_ha : 0 ≤ a.val.1) (j : Fin n) : ℝ :=
  airySheetClockInverse ⟨n + 1, Nat.succ_pos n⟩ ((greatestOptimizer (sheetMelonRows w) a).val j.rev)

/-- DOV E:pi-tt: on the coupled physical window the inverse-clock readout
uses the same greatest-optimizer jump tuple as the increment proof. -/
theorem sheetMelonJumpAt_eq_coupledJumps
    (n : ℕ → ℕ) (w : ∀ m, Fin (n m + 1) → NonnegativePath)
    (x : Fin 3 → ℝ) (y z : ℝ)
    (hwindow : ∀ i m, airySheetPhysicalStart (coupledSize n m) (x i) ≤
      rescaledMelonTime (coupledSize n m) (airySheetSourceEnd y z i))
    (i : Fin 3) (m : ℕ) (j : Fin (n m))
    (ha : 0 ≤ (coupledWindow n x y z hwindow i m).val.1) :
    sheetMelonJumpAt (w m) (coupledWindow n x y z hwindow i m) ha j =
      airySheetClockInverse (coupledSize n m) ((coupledJumps n w x y z hwindow i m).val j.rev) := by
  unfold sheetMelonJumpAt coupledJumps
  change _ = airySheetClockInverse _
    ((greatestOptimizer (rowSlice (sheetMelonRows (w m)) 0 (Fin.last (n m)) (by simp))
      (coupledWindow n x y z hwindow i m)).val j.rev)
  rw [sheetMelonRows_fullSlice]
  rfl

/-- Evaluation of the greatest jump tuple and the inverse clock are measurable, by
`measurable_greatestOptimizer`. -/
theorem measurable_sheetMelonJumpAt {n : ℕ} (a : TimeInterval) (ha : 0 ≤ a.val.1)
    (j : Fin n) : Measurable (fun w => sheetMelonJumpAt w a ha j) := by
  -- Evaluate the measurable optimizer and apply the affine inverse clock.
  have hv : Measurable (fun w : Fin (n + 1) → NonnegativePath =>
      (greatestOptimizer (sheetMelonRows w) a).val j.rev) :=
    (measurable_pi_apply j.rev).comp (measurable_subtypeVal.comp
      ((measurable_greatestOptimizer a).comp (continuous_sheetMelonRows n).measurable))
  exact (hv.sub_const 1).div_const _

/-- The completed-graph meeting event for the two literal physical windows,
DOV L:sheet-lem, property 4. -/
noncomputable def sheetMelonMeetingAt {n : ℕ} (a b : TimeInterval) (_ha : 0 ≤ a.val.1)
    (_hb : 0 ≤ b.val.1) : Set (Fin (n + 1) → NonnegativePath) :=
  sheetMelonRows ⁻¹' greatestOptimizerMeeting 0 (Fin.last n) (by simp) a b

/-- The finite melon meeting event is measurable, by `measurableSet_greatestOptimizerMeeting`. -/
theorem measurableSet_sheetMelonMeetingAt {n : ℕ} (a b : TimeInterval)
    (ha : 0 ≤ a.val.1) (hb : 0 ≤ b.val.1) :
    MeasurableSet (sheetMelonMeetingAt (n := n) a b ha hb) :=
  (measurableSet_greatestOptimizerMeeting 0 (Fin.last n) (by simp) a b).preimage
    (continuous_sheetMelonRows n).measurable

/-- The sequence of physical ranked jump readouts, with zero when the
requested rank is absent or the physical window is unordered. DOV E:pi-tt and L:sheet-lem. -/
noncomputable def sheetMelonJumpReadout (n : ℕ) (w : Fin (n + 1) → NonnegativePath)
    (a : SheetJumpIndex) : ℝ := by
  let j := a.1
  let x : ℝ := a.2.1.val
  let y : ℝ := a.2.2
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hx : 0 < x := by dsimp [x]; exact_mod_cast a.2.1.property
  exact if hj : j < n then
    if hg : airySheetPhysicalStart N x ≤ rescaledMelonTime N y then
      sheetMelonJumpAt w ⟨(airySheetPhysicalStart N x,
        rescaledMelonTime N y), hg⟩ (by unfold airySheetPhysicalStart; positivity)
        ⟨j, hj⟩
    else 0
  else 0

/-- The sequence of literal two-window meeting indicators, with false when
either physical window is unordered. DOV L:sheet-lem. -/
noncomputable def sheetMelonMeetingReadout (n : ℕ)
    (w : Fin (n + 1) → NonnegativePath) (a : SheetMeetingIndex) : Bool := by
  classical
  let x : ℝ := (a.val.1 : ℚ)
  let y : ℝ := (a.val.2.1 : ℚ)
  let z : ℝ := (a.val.2.2.1 : ℚ)
  let m : ℕ := a.val.2.2.2
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hx : 0 < x := by dsimp [x]; exact_mod_cast a.property.1
  have hmx : (m : ℝ)⁻¹ < x := by
    have h : (((a.val.2.2.2 : ℚ)⁻¹ : ℚ) : ℝ) < (a.val.1 : ℝ) := by
      exact_mod_cast a.property.2.2.2
    simpa [m, x] using h
  have hl : 0 < x - (m : ℝ)⁻¹ := sub_pos.mpr hmx
  have hr : 0 < x + (m : ℝ)⁻¹ := add_pos_of_pos_of_nonneg hx (by positivity)
  let left : ℝ := x - (m : ℝ)⁻¹
  let right : ℝ := x + (m : ℝ)⁻¹
  exact if hg₁ : airySheetPhysicalStart N left ≤ rescaledMelonTime N y then
    if hg₂ : airySheetPhysicalStart N right ≤ rescaledMelonTime N z then
      if w ∈ sheetMelonMeetingAt (n := n)
        ⟨(airySheetPhysicalStart N left, rescaledMelonTime N y), hg₁⟩
        ⟨(airySheetPhysicalStart N right, rescaledMelonTime N z), hg₂⟩
        (by unfold airySheetPhysicalStart; exact mul_nonneg (mul_nonneg (by norm_num) hl.le) (by
          positivity))
        (by unfold airySheetPhysicalStart; exact mul_nonneg (mul_nonneg (by norm_num) hr.le) (by
          positivity)) then true else false
    else false
  else false

/-- Each jump coordinate of the sequence readout is measurable, by `measurable_sheetMelonJumpAt`. -/
theorem measurable_sheetMelonJumpReadout (n : ℕ) (a : SheetJumpIndex) :
    Measurable (fun w : Fin (n + 1) → NonnegativePath => sheetMelonJumpReadout n w a) := by
  classical
  -- The two guards depend only on the label and row count.
  dsimp [sheetMelonJumpReadout]
  split_ifs with hj hg
  · exact measurable_sheetMelonJumpAt _ _ _
  · exact measurable_const
  · exact measurable_const

/-- Each meeting coordinate of the sequence readout is measurable, by
`measurableSet_greatestOptimizerMeeting`. -/
theorem measurable_sheetMelonMeetingReadout (n : ℕ) (a : SheetMeetingIndex) :
    Measurable (fun w : Fin (n + 1) → NonnegativePath => sheetMelonMeetingReadout n w a) := by
  classical
  -- Separate the fixed window guards from the measurable membership test.
  dsimp [sheetMelonMeetingReadout]
  by_cases hg₁ : airySheetPhysicalStart ⟨n + 1,
      Nat.succ_pos n⟩ ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹)
    ≤ rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.1 : ℝ)
  · by_cases hg₂ : airySheetPhysicalStart ⟨n + 1,
        Nat.succ_pos n⟩ ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹)
    ≤ rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.2.1 : ℝ)
    · simp only [hg₁, hg₂]
      have hx : (0 : ℝ) < (a.val.1 : ℝ) := by exact_mod_cast a.property.1
      have hmQ : (((a.val.2.2.2 : ℚ)⁻¹ : ℚ) : ℝ) < (a.val.1 : ℝ) := by
        exact_mod_cast a.property.2.2.2
      have hm : (a.val.2.2.2 : ℝ)⁻¹ < (a.val.1 : ℝ) := by simpa using hmQ
      have hleft : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
          ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹) := by
        unfold airySheetPhysicalStart
        exact mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hm).le) (by positivity)
      have hright : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
          ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹) := by
        unfold airySheetPhysicalStart
        positivity
      exact Measurable.ite (measurableSet_sheetMelonMeetingAt _ _ hleft hright)
        measurable_const measurable_const
    · simp [hg₁, hg₂]
  · simp [hg₁]

/-- The finite melon readout is jointly measurable in all coordinates, DOV L:sheet-lem. -/
theorem measurable_sheetMelonReadouts (n : ℕ) :
    Measurable (fun w : Fin (n + 1) → NonnegativePath =>
      ((fun a => sheetMelonJumpReadout n w a),
        (fun a => sheetMelonMeetingReadout n w a))) := by
  -- Assemble the measurable scalar and Bool coordinates.
  exact (Measurable.of_eval (measurable_sheetMelonJumpReadout n)).prodMk
    (Measurable.of_eval (measurable_sheetMelonMeetingReadout n))

/-- The physical source window is eventually ordered, DOV E:pi-tt. -/
theorem eventually_sheetMelonWindow (x y : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y := by
  -- The shifted clock is the difference of the physical endpoints.
  filter_upwards [rescaledMelonTime_guard_on_window |y - x|] with n hn
  have h := hn (y - x) le_rfl
  unfold airySheetPhysicalStart rescaledMelonTime at *
  linarith

/-- Eventually each jump readout is the literal inverse-clock greatest jump,
DOV E:pi-tt. -/
theorem eventually_sheetMelonJumpReadout (a : SheetJumpIndex) :
    ∀ᶠ n : ℕ in atTop, ∃ (hj : a.1 < n)
      (hg : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ (a.2.1.val : ℝ) ≤
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.2.2 : ℝ)),
      ∀ w : Fin (n + 1) → NonnegativePath,
        sheetMelonJumpReadout n w a =
          airySheetClockInverse ⟨n + 1, Nat.succ_pos n⟩
            ((greatestOptimizer (sheetMelonRows w)
              ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ (a.2.1.val : ℝ),
                rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.2.2 : ℝ)), hg⟩).val
                  (⟨a.1, hj⟩ : Fin n).rev) := by
  -- Rank availability and window ordering hold eventually.
  filter_upwards [eventually_gt_atTop a.1,
    eventually_sheetMelonWindow (a.2.1.val : ℝ) (a.2.2 : ℝ)] with n hj hg
  refine ⟨hj, hg, ?_⟩
  intro w
  simp [sheetMelonJumpReadout, sheetMelonJumpAt, hj, hg]

/-- Eventually the meeting readout is the literal completed-graph membership,
DOV L:sheet-lem, property 4. -/
theorem eventually_sheetMelonMeetingReadout (a : SheetMeetingIndex) :
    ∀ᶠ n : ℕ in atTop, ∃
      (hg₁ : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
        ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹) ≤
          rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.1 : ℝ))
      (hg₂ : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
        ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹) ≤
          rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.2.1 : ℝ))
      (ha : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
        ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹))
      (hb : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
        ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹)),
      ∀ w : Fin (n + 1) → NonnegativePath,
        sheetMelonMeetingReadout n w a = true ↔
          w ∈ sheetMelonMeetingAt
            ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
              ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹),
              rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.1 : ℝ)), hg₁⟩
            ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
              ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹),
              rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.2.1 : ℝ)), hg₂⟩ ha hb := by
  -- Both windows are eventually ordered.
  filter_upwards [eventually_sheetMelonWindow
    ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹) (a.val.2.1 : ℝ),
    eventually_sheetMelonWindow ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹)
      (a.val.2.2.1 : ℝ)] with n hg₁ hg₂
  have hx : (0 : ℝ) < (a.val.1 : ℝ) := by exact_mod_cast a.property.1
  have hm : (((a.val.2.2.2 : ℚ)⁻¹ : ℚ) : ℝ) < (a.val.1 : ℝ) := by
    exact_mod_cast a.property.2.2.2
  have hm' : (a.val.2.2.2 : ℝ)⁻¹ < (a.val.1 : ℝ) := by simpa using hm
  have ha : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
      ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹) := by
    unfold airySheetPhysicalStart
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hm').le) (by positivity)
  have hb : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
      ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹) := by
    unfold airySheetPhysicalStart
    exact mul_nonneg (mul_nonneg (by norm_num)
      (add_pos_of_pos_of_nonneg hx (by positivity)).le) (by positivity)
  refine ⟨hg₁, hg₂, ha, hb, ?_⟩
  intro w
  classical
  simp [sheetMelonMeetingReadout, hg₁, hg₂]

/-- DOV E:pi-tt: a guarded sequence coordinate agrees with the coupled jump
when its physical window is the coupled window. -/
theorem sheetMelonJumpReadout_eq_coupledJumps
    (n : ℕ → ℕ) (w : ∀ m, Fin (n m + 1) → NonnegativePath)
    (x : Fin 3 → ℝ) (y z : ℝ)
    (hwindow : ∀ i m, airySheetPhysicalStart (coupledSize n m) (x i) ≤
      rescaledMelonTime (coupledSize n m) (airySheetSourceEnd y z i))
    (i : Fin 3) (m : ℕ) (a : SheetJumpIndex) (hj : a.1 < n m)
    (hg : airySheetPhysicalStart (coupledSize n m) (a.2.1.val : ℝ) ≤
      rescaledMelonTime (coupledSize n m) (a.2.2 : ℝ))
    (heq : (⟨(airySheetPhysicalStart (coupledSize n m) (a.2.1.val : ℝ),
      rescaledMelonTime (coupledSize n m) (a.2.2 : ℝ)), hg⟩ : TimeInterval) =
        coupledWindow n x y z hwindow i m)
    (ha : 0 ≤ (coupledWindow n x y z hwindow i m).val.1) :
    sheetMelonJumpReadout (n m) (w m) a =
      airySheetClockInverse (coupledSize n m)
        ((coupledJumps n w x y z hwindow i m).val (⟨a.1, hj⟩ : Fin (n m)).rev) := by
  -- Select the guarded coordinate and identify its physical window.
  have hread : sheetMelonJumpReadout (n m) (w m) a =
      sheetMelonJumpAt (w m) (coupledWindow n x y z hwindow i m) ha ⟨a.1, hj⟩ := by
    have hg' : airySheetPhysicalStart ⟨n m + 1, Nat.succ_pos (n m)⟩ (a.2.1.val : ℝ) ≤
        rescaledMelonTime ⟨n m + 1, Nat.succ_pos (n m)⟩ (a.2.2 : ℝ) := hg
    simp only [sheetMelonJumpReadout, dite_eq_left hj, dite_eq_left hg']
    exact congrArg (fun t : TimeInterval => airySheetClockInverse (coupledSize n m)
      ((greatestOptimizer (sheetMelonRows (w m)) t).val (⟨a.1, hj⟩ : Fin (n m)).rev)) heq
  -- Apply the checked single-window optimizer agreement.
  exact hread.trans (sheetMelonJumpAt_eq_coupledJumps n w x y z hwindow i m _ ha)

/-- DOV L:sheet-lem, property 4: matching outer windows give the same shared
completed-graph meeting time and row for the two coupled optimizer tuples. -/
theorem sheetMelonMeetingAt_iff_coupledJumps
    (n : ℕ → ℕ) (w : ∀ m, Fin (n m + 1) → NonnegativePath)
    (x : Fin 3 → ℝ) (y z : ℝ)
    (hwindow : ∀ i m, airySheetPhysicalStart (coupledSize n m) (x i) ≤
      rescaledMelonTime (coupledSize n m) (airySheetSourceEnd y z i))
    (m : ℕ) (a b : TimeInterval) (ha : 0 ≤ a.val.1) (hb : 0 ≤ b.val.1)
    (hea : a = coupledWindow n x y z hwindow 0 m)
    (heb : b = coupledWindow n x y z hwindow 2 m) :
    w m ∈ sheetMelonMeetingAt a b ha hb ↔
      ∃ (R : ℝ) (row : Fin (n m + 1)),
        pathOccupies 0 (Fin.last (n m)) (coupledWindow n x y z hwindow 0 m)
          (coupledJumps n w x y z hwindow 0 m) R row ∧
        pathOccupies 0 (Fin.last (n m)) (coupledWindow n x y z hwindow 2 m)
          (coupledJumps n w x y z hwindow 2 m) R row := by
  -- Substitute the matching windows; the event already uses the full row slice.
  subst a
  subst b
  rfl

/-- DOV L:sheet-lem, property 4: for a fixed meeting label the true finite
readout on the coupled sequence eventually yields the common point of the
two outer greatest paths used in E:SS. -/
theorem eventually_coupledJumps_meet_of_sheetMelonMeetingReadout
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (w : ∀ m, Fin (n m + 1) → NonnegativePath)
    (x : Fin 3 → ℝ) (y z : ℝ)
    (hwindow : ∀ i m, airySheetPhysicalStart (coupledSize n m) (x i) ≤
      rescaledMelonTime (coupledSize n m) (airySheetSourceEnd y z i))
    (a : SheetMeetingIndex)
    (hx₀ : x 0 = (a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹)
    (hx₂ : x 2 = (a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹)
    (hy : y = (a.val.2.1 : ℝ)) (hz : z = (a.val.2.2.1 : ℝ)) :
    ∀ᶠ m in atTop, sheetMelonMeetingReadout (n m) (w m) a = true →
      ∃ (R : ℝ) (row : Fin (n m + 1)),
        pathOccupies 0 (Fin.last (n m)) (coupledWindow n x y z hwindow 0 m)
          (coupledJumps n w x y z hwindow 0 m) R row ∧
        pathOccupies 0 (Fin.last (n m)) (coupledWindow n x y z hwindow 2 m)
          (coupledJumps n w x y z hwindow 2 m) R row := by
  -- Pull the eventual literal readout back along the coupled sizes.
  filter_upwards [hn.eventually (eventually_sheetMelonMeetingReadout a)] with m hm hread
  obtain ⟨hg₁, hg₂, ha, hb, hmem⟩ := hm
  have hleft : (⟨(airySheetPhysicalStart (coupledSize n m)
      ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹),
      rescaledMelonTime (coupledSize n m) (a.val.2.1 : ℝ)), hg₁⟩ : TimeInterval) =
      coupledWindow n x y z hwindow 0 m :=
    Subtype.ext (by simp [coupledWindow, airySheetSourceEnd, hx₀, hy])
  have hright : (⟨(airySheetPhysicalStart (coupledSize n m)
      ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹),
      rescaledMelonTime (coupledSize n m) (a.val.2.2.1 : ℝ)), hg₂⟩ : TimeInterval) =
      coupledWindow n x y z hwindow 2 m :=
    Subtype.ext (by simp [coupledWindow, airySheetSourceEnd, hx₂, hz])
  -- The membership test gives a point shared by these exact two optimizers.
  exact (sheetMelonMeetingAt_iff_coupledJumps n w x y z hwindow m _ _ ha hb
    hleft hright).mp ((hmem (w m)).mp hread)

end PathLaws.DL
