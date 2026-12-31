/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitExchange
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing
import Mathlib.Tactic

/-! Finite increment comparison on one Brownian rectangle input, Brownian tail
route Step 5, from DOV §2 completed paths and `P:mono-inc`, and
`eq:BDPstatcoupling`. All increments take the later value minus the earlier. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

private theorem endpoint_bounds {k : ℕ} {xy : TimeInterval}
    (γ : jumpSimplex k xy) (i : Fin (k + 2)) :
    xy.val.1 ≤ Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ∧
      Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ≤ xy.val.2 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨le_rfl, xy.property⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
        Fin.snoc_last] using And.intro xy.property (le_refl xy.val.2)
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
        And.intro (γ.property.1.1 j) (γ.property.1.2 j)

private theorem occupies_start {N : ℕ} (l r : Fin (N + 1))
    (xy : TimeInterval) (γ : jumpSimplex (r.val - l.val) xy) :
    pathOccupies l r xy γ xy.val.1 l := by
  refine ⟨0, Nat.add_zero _, ?_, (endpoint_bounds γ _).1⟩
  simp only [Fin.castSucc_zero, Simplex.withEndpoints, Fin.cons_zero]
  exact le_rfl

private theorem occupies_end {N : ℕ} (l r : Fin (N + 1)) (hlr : l ≤ r)
    (xy : TimeInterval) (γ : jumpSimplex (r.val - l.val) xy) :
    pathOccupies l r xy γ xy.val.2 r := by
  refine ⟨Fin.last _, ?_, (endpoint_bounds γ _).2, ?_⟩
  · change l.val + (r.val - l.val) = r.val
    omega
  · simp only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last, Fin.snoc_last]
    exact le_rfl

/-- Removing absolute row zero leaves exactly the actual bulk profiles,
including their row indices: both drift corrections vanish on positive rows
(`eq:BDPstatcoupling`, Brownian tail route Step 5). -/
theorem rowSlice_horizontal_eq_shortExitBulkProfiles (n : ℕ+) (c : ℝ)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    rowSlice (rateOneHorizontalProfiles n (rectangleDriftInputs n c g))
      ⟨1, by have := n.pos; omega⟩ (Fin.last n.val) (Fin.le_last _) =
      shortExitBulkProfiles n g := by
  funext i
  have hn := n.pos
  have hil : i.val < n.val - 1 + 1 := i.isLt
  have hi : (⟨1 + i.val, by omega⟩ : Fin (n.val + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero] at this
    omega
  have he : (⟨1 + i.val, by omega⟩ : Fin (n.val + 1)) =
      ⟨n.val - (n.val - 1) + i.val, by omega⟩ := by
    apply Fin.ext
    dsimp
    omega
  simp only [rowSlice, rateOneHorizontalProfiles, rectangleDriftInputs, hi,
    ite_false, add_zero, shortExitBulkProfiles, rateOneVerticalProfiles]
  rw [he]

/-- The earlier full horizontal path and later bulk path exchange at a
completed-graph intersection, with no winner condition (DOV `P:mono-inc`,
`eq:BDPstatcoupling`, Brownian tail route Step 5). -/
theorem rectangleHorizontalValue_add_bulk_le (n : ℕ+) (c : ℝ) (s T : ℝ≥0)
    (hs : s ≤ T) (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    rectangleHorizontalValue n c s g + shortExitBulkValue n 0 T zero_le g ≤
      rectangleHorizontalValue n c T g + shortExitBulkValue n 0 s zero_le g := by
  let f := rateOneHorizontalProfiles n (rectangleDriftInputs n c g)
  let l : Fin (n.val + 1) := ⟨1, by have := n.pos; omega⟩
  let full := rowSlice f 0 (Fin.last n.val) (Fin.zero_le _)
  let bulk := rowSlice f l (Fin.last n.val) (Fin.le_last _)
  have hfull : full = f := by
    funext i
    apply congrArg f
    exact Fin.ext (Nat.zero_add _)
  have hbulk : bulk = shortExitBulkProfiles n g :=
    rowSlice_horizontal_eq_shortExitBulkProfiles n c g
  -- Compactness attains the earlier horizontal and later bulk maxima.
  obtain ⟨A, hA, _⟩ := lastPassage_attained_ordinary full (horizontalInterval s s.val_nonneg)
  obtain ⟨B, hB, _⟩ := lastPassage_attained_ordinary bulk (horizontalInterval T T.val_nonneg)
  obtain ⟨j, hj⟩ := pathOccupies_nonempty (Fin.le_last l) B
    (show (s : ℝ) ∈ Set.Icc 0 (T : ℝ) from ⟨s.val_nonneg, hs⟩)
  -- At zero the starting rows satisfy 0 ≤ 1; at s the first path is on row n.
  obtain ⟨v, _, q, hOA, hOB⟩ := finite_paths_cross (Fin.zero_le (Fin.last n.val))
    (Fin.le_last l) (horizontalInterval s s.val_nonneg) (horizontalInterval T T.val_nonneg) A B
    s.val_nonneg (fun _ h => h) (fun _ h => ⟨h.1, h.2.trans hs⟩)
    (occupies_start 0 (Fin.last n.val) _ A) (occupies_start l (Fin.last n.val) _ B)
    (Fin.zero_le l) (occupies_end 0 (Fin.last n.val) (Fin.zero_le _) _ A) hj
    (Fin.le_last j)
  -- Exchange both tuples in this one ambient profile, including endpoint jumps.
  obtain ⟨_, _, _, _, A', B', _, _, _, _, hex⟩ :=
    finite_paths_exchange f (Fin.zero_le (Fin.last n.val)) (Fin.le_last l)
      (horizontalInterval s s.val_nonneg) (horizontalInterval T T.val_nonneg) A B hOA hOB
  have hA' : pathLength full (horizontalInterval T T.val_nonneg) A' ≤
      lastPassage full (horizontalInterval T T.val_nonneg) :=
    le_csSup (pathLength_range_compact_bounded_ordinary full
      (horizontalInterval T T.val_nonneg)).2.2.1 (Set.mem_range_self A')
  have hB' : pathLength bulk (horizontalInterval s s.val_nonneg) B' ≤
      lastPassage bulk (horizontalInterval s s.val_nonneg) :=
    le_csSup (pathLength_range_compact_bounded_ordinary bulk
      (horizontalInterval s s.val_nonneg)).2.2.1 (Set.mem_range_self B')
  have hsum : lastPassage full (horizontalInterval s s.val_nonneg) +
      lastPassage bulk (horizontalInterval T T.val_nonneg) ≤
      lastPassage full (horizontalInterval T T.val_nonneg) +
      lastPassage bulk (horizontalInterval s s.val_nonneg) := by
    rw [← hA, ← hB, ← hex]
    exact add_le_add hA' hB'
  rw [hfull, hbulk] at hsum
  exact hsum

/-- A horizontal winner at the earlier endpoint bounds every later bulk
increment by the rectangle increment, allowing ties (DOV `P:mono-inc`,
`eq:BDPstatcoupling`, Brownian tail route Step 5). -/
theorem bulk_increment_le_coupledRectangleValue_of_horizontal_winner
    (n : ℕ+) (c b : ℝ) (hb : 0 < b) (s : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)))
    (hwin : rectangleVerticalValue n b hb s eg ≤ rectangleHorizontalValue n c s eg.2) :
    ∀ T : ℝ≥0, s ≤ T →
      shortExitBulkValue n 0 T zero_le eg.2 - shortExitBulkValue n 0 s zero_le eg.2 ≤
        coupledRectangleValue n c b hb T eg - coupledRectangleValue n c b hb s eg := by
  intro T hs
  have hex := rectangleHorizontalValue_add_bulk_le n c s T hs eg.2
  -- The winner identifies the earlier maximum; the later maximum bounds H(T).
  rw [coupledRectangleValue_eq_max, coupledRectangleValue_eq_max, max_eq_left hwin]
  have hterminal := le_max_left (rectangleHorizontalValue n c T eg.2)
    (rectangleVerticalValue n b hb T eg)
  linarith only [hex, hterminal]

/-- On one common exponential and Brownian input, failure of either finite
increment comparison costs the sum of the two cubic wrong-exit bounds
(`eq:BDPstatcoupling`, DOV `P:mono-inc`, Brownian tail route Step 5). -/
theorem brownian_concrete_increment_comparison_probability (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (s T : ℝ≥0) (hs : 0 < s) (hsT : s ≤ T)
    (δ : ℝ) (hδ : 0 < δ)
    (hδs : δ ≤ Real.sqrt ((n.val : ℝ) / (s : ℝ)) / 2)
    (hδT : δ ≤ Real.sqrt ((n.val : ℝ) / (T : ℝ)) / 2) :
    let αs := Real.sqrt ((n.val : ℝ) / (s : ℝ))
    let αT := Real.sqrt ((n.val : ℝ) / (T : ℝ))
    let rPlus := αs + δ
    let rMinus := αT - δ
    let hrPlus : 0 < rPlus := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hδ
    let hrMinus : 0 < rMinus := by
      change 0 < Real.sqrt ((n.val : ℝ) / (T : ℝ)) - δ
      linarith only [hδ, hδT]
    let ΔL := fun eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)) =>
      shortExitBulkValue n 0 T zero_le eg.2 - shortExitBulkValue n 0 s zero_le eg.2
    let ΔF := fun (r : ℝ) (hr : 0 < r)
      (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) =>
      coupledRectangleValue n r r hr T eg - coupledRectangleValue n r r hr s eg
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
      (rectangleBrownianInputLaw n P)
    μ₁.real {eg | ΔF rPlus hrPlus eg < ΔL eg ∨ ΔL eg < ΔF rMinus hrMinus eg} ≤
      Real.exp (-(s : ℝ) * δ ^ 3 / (128 * αs)) +
        Real.exp (-(T : ℝ) * δ ^ 3 / (128 * αT)) := by
  dsimp only
  let rPlus := Real.sqrt ((n.val : ℝ) / (s : ℝ)) + δ
  let rMinus := Real.sqrt ((n.val : ℝ) / (T : ℝ)) - δ
  have hrPlus : 0 < rPlus := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hδ
  have hrMinus : 0 < rMinus := by dsimp only [rMinus]; linarith only [hδ, hδT]
  have hT : 0 < T := hs.trans_le hsT
  let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
    (rectangleBrownianInputLaw n P)
  let : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  let := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  -- Keep both weak bad-exit events, including every tie, on the same input.
  let EPlus := {eg | rectangleHorizontalValue n rPlus s eg.2 ≤ rectangleVerticalValue n rPlus hrPlus
    s eg}
  let EMinus := {eg | rectangleVerticalValue n rMinus hrMinus T eg ≤ rectangleHorizontalValue n
    rMinus T eg.2}
  have hsub : {eg | coupledRectangleValue n rPlus rPlus hrPlus T eg -
        coupledRectangleValue n rPlus rPlus hrPlus s eg <
          shortExitBulkValue n 0 T zero_le eg.2 - shortExitBulkValue n 0 s zero_le eg.2 ∨
      shortExitBulkValue n 0 T zero_le eg.2 - shortExitBulkValue n 0 s zero_le eg.2 <
        coupledRectangleValue n rMinus rMinus hrMinus T eg - coupledRectangleValue n rMinus rMinus
          hrMinus s eg} ⊆
      EPlus ∪ EMinus := by
    intro eg hfail
    rcases hfail with hu | hl
    · left
      by_contra hbad
      change ¬ rectangleHorizontalValue n rPlus s eg.2 ≤
        rectangleVerticalValue n rPlus hrPlus s eg at hbad
      have hwin := (lt_of_not_ge hbad).le
      exact (not_lt_of_ge (bulk_increment_le_coupledRectangleValue_of_horizontal_winner
        n rPlus rPlus hrPlus s eg hwin T hsT)) hu
    · right
      by_contra hbad
      change ¬ rectangleVerticalValue n rMinus hrMinus T eg ≤
        rectangleHorizontalValue n rMinus T eg.2 at hbad
      have hwin := (lt_of_not_ge hbad).le
      exact (not_lt_of_ge (coupledRectangleValue_increment_le_bulk_of_vertical_winner
        n rMinus rMinus hrMinus T eg hwin s hsT)) hl
  -- The accepted concrete estimates apply separately at s and T.
  have habove := brownian_concrete_wrong_exit_probability_above n s hs P hB hind δ hδ hδs
  have hbelow := brownian_concrete_wrong_exit_probability_below n T hT P hB hind δ hδ hδT
  calc
    _ ≤ μ₁.real (EPlus ∪ EMinus) := measureReal_mono hsub
    _ ≤ μ₁.real EPlus + μ₁.real EMinus := measureReal_union_le EPlus EMinus
    _ ≤ _ := add_le_add habove hbelow

end PathLaws.DL

end
