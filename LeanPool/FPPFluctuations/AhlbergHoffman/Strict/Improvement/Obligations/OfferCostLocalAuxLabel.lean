/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links

/-!
# Helpers for `offerCost_local`: quantities of a copy read only the inputs of its own label

Source: Part V, Section 9.3. The walk, the cuts, the marked gauges, the interpolated gauge and the
corrected cost of a
prepared copy `c` in a world `w` read only the physical weights `w.1` and the inputs `w.2 c.label`
of the label of the
copy. The signed link `X_{j,k}` reads only the physical weights and the inputs of the labels `(true,
j)` and
`(true, j + 1)` of the two walls. Two worlds that agree on these inputs give the same quantities,
whatever they do on the
other labels.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.OfferCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

section Copy

variable (π : RoadPair P g n) (c : RoadCopy Λ) {w w' : World π.U Λ}
  (h1 : w'.1 = w.1) (h2 : w'.2 c.label = w.2 c.label)

include h1 h2

theorem copyWalk_eq_of_label : copyWalk π c w' = copyWalk π c w := by
  simp only [copyWalk, h1, h2]

theorem copyCut_eq_of_label (t : ℝ) : copyCut π c w' t = copyCut π c w t := by
  unfold copyCut
  rw [copyWalk_eq_of_label π c h1 h2]

theorem copyForward_eq_of_label (i : ℤ) (j : ℕ) : copyForward π c w' i j = copyForward π c w i j :=
  by
  unfold copyForward
  rw [h1, copyWalk_eq_of_label π c h1 h2, copyCut_eq_of_label π c h1 h2, copyCut_eq_of_label π c h1
    h2]

theorem markedGauge_eq_of_label (i : ℤ) : markedGauge π c w' i = markedGauge π c w i := by
  have hF : ∀ y : World π.U Λ, copyForward π c (mergeWorld (gaugeWindow g n c i) w' y) i 100 =
      copyForward π c (mergeWorld (gaugeWindow g n c i) w y) i 100 := fun y =>
    copyForward_eq_of_label π c (w := mergeWorld (gaugeWindow g n c i) w y)
      (w' := mergeWorld (gaugeWindow g n c i) w' y)
      (by funext e; simp [mergeWorld, h1]) (by simp [mergeWorld, h2]) i 100
  unfold markedGauge centeredCond condMean
  simp only [hF]

theorem gaugeAt_eq_of_label (u : ℝ) : gaugeAt π c w' u = gaugeAt π c w u := by
  unfold gaugeAt periodSlope
  simp only [copyWalk_eq_of_label π c h1 h2, copyCut_eq_of_label π c h1 h2, copyForward_eq_of_label
    π c h1 h2,
    markedGauge_eq_of_label π c h1 h2, h1]

theorem correctedCost_eq_of_label (u u' : ℝ) :
    correctedCost π c w' u u' = correctedCost π c w u u' := by
  unfold correctedCost
  simp only [copyWalk_eq_of_label π c h1 h2, gaugeAt_eq_of_label π c h1 h2, h1]

end Copy

section Link

/-- Copying a walk along equal endpoints does not change its excess. -/
theorem walkExcess_copy' (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {a b a' b' : ℤ × ℤ} (γ :
  grid.Walk a b)
    (ha : a = a') (hb : b = b') : walkExcess h n ω (γ.copy ha hb) = walkExcess h n ω γ := by
  subst ha hb
  rfl

/-- Copying a walk along equal endpoints keeps admissibility as a crossing. -/
theorem isAdmissibleCrossing_copy' (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j k : ℤ) {a b a' b' : ℤ ×
  ℤ}
    (γ : grid.Walk a b) (ha : a = a') (hb : b = b') :
    IsAdmissibleCrossing g n φ j k (γ.copy ha hb) ↔ IsAdmissibleCrossing g n φ j k γ := by
  subst ha hb
  exact Iff.rfl

variable (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) {w w' : World π.U (Bool × ℤ)}

theorem wallCenter_eq_of_label (h1 : w'.1 = w.1) (h2 : w'.2 (true, j) = w.2 (true, j)) :
    wallCenter π φ j k w' = wallCenter π φ j k w := by
  unfold wallCenter
  exact copyCut_eq_of_label π _ h1 (by simpa [gridRoad] using h2) _

/-- The link of a world reads only the physical weights and the inputs of its two walls (one half).
-/
theorem link_le_of_label (h1 : w'.1 = w.1) (h2 : w'.2 (true, j) = w.2 (true, j))
    (h3 : w'.2 (true, j + 1) = w.2 (true, j + 1)) : link π φ j k w' ≤ link π φ j k w := by
  have hc0 : (gridRoad g n φ (true, j)).label = (true, j) := by simp [gridRoad]
  have hc1 : (gridRoad g n φ (true, j + 1)).label = (true, j + 1) := by simp [gridRoad]
  have e0 := copyWalk_eq_of_label π (gridRoad g n φ (true, j)) h1 (by rw [hc0]; exact h2)
  have e1 := copyWalk_eq_of_label π (gridRoad g n φ (true, j + 1)) h1 (by rw [hc1]; exact h3)
  refine le_iInf fun a => le_iInf fun a' => le_iInf fun γ => le_iInf fun hγ => ?_
  have ha : (copyWalk π (gridRoad g n φ (true, j)) w).val.1 a =
      (copyWalk π (gridRoad g n φ (true, j)) w').val.1 a := by rw [e0]
  have ha' : (copyWalk π (gridRoad g n φ (true, j + 1)) w).val.1 a' =
      (copyWalk π (gridRoad g n φ (true, j + 1)) w').val.1 a' := by rw [e1]
  have hγ' : IsAdmissibleCrossing g n φ j k (γ.copy ha ha') :=
    (isAdmissibleCrossing_copy' g n φ j k γ ha ha').2 hγ
  refine (link_le_linkCost π φ j k w' a a' _ hγ').trans (le_of_eq (congrArg (fun r : ℝ =>
    (r : EReal)) ?_))
  have hl0 : w'.2 (gridRoad g n φ (true, j)).label = w.2 (gridRoad g n φ (true, j)).label := by
    rw [hc0]; exact h2
  have hl1 : w'.2 (gridRoad g n φ (true, j + 1)).label = w.2 (gridRoad g n φ (true, j + 1)).label
    := by
    rw [hc1]; exact h3
  unfold linkCost
  rw [correctedCost_eq_of_label π (gridRoad g n φ (true, j)) h1 hl0,
    correctedCost_eq_of_label π (gridRoad g n φ (true, j + 1)) h1 hl1,
    gaugeAt_eq_of_label π (gridRoad g n φ (true, j)) h1 hl0,
    gaugeAt_eq_of_label π (gridRoad g n φ (true, j + 1)) h1 hl1,
    wallCenter_eq_of_label π φ j k h1 h2, wallCenter_eq_of_label π φ (j + 1) k h1 h3, h1,
    walkExcess_copy']

/-- The link of a world reads only the physical weights and the inputs of its two walls. -/
theorem link_eq_of_label (h1 : w'.1 = w.1) (h2 : w'.2 (true, j) = w.2 (true, j))
    (h3 : w'.2 (true, j + 1) = w.2 (true, j + 1)) : link π φ j k w' = link π φ j k w :=
  le_antisymm (link_le_of_label π φ j k h1 h2 h3) (link_le_of_label π φ j k h1.symm h2.symm h3.symm)

end Link

end AhlbergHoffman.Strict.Improvement.OfferCostLocalAux
