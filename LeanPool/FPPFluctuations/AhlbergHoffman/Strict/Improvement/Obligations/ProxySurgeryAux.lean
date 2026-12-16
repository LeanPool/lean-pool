/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedSuffixStep
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SurgeryStepLight
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SurgeryStepDetour
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SurgeryStepFar

/-!
# Helpers for `proxy_surgery`

The charge `bondCharge` of a bond `(u, o)` (the summand of `B`), the choice of a base and
orientation for each dart of a
walk (`exists_bondChoice`), one step of the surgery combining the three step lemmas
(`surgery_step`), and the induction
along the capped minimizer producing a walk from `0` to `z` paid at raw weights
(`exists_converted_walk`).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.ProxySurgeryAux

open AhlbergHoffman

/-- The summand of `B` for the bond with base `u` and orientation `o` (`false`: horizontal, `true`:
vertical).
-/
noncomputable def bondCharge (ω : Config) (M : ℝ≥0) (z : ℤ × ℤ) (x : (ℤ × ℤ) × Bool) : ℝ≥0 :=
  if M < ω (cond x.2 (vEdge x.1) (hEdge x.1)) then
    (if (|x.1.1| ≤ 65 ∧ |x.1.2| ≤ 65) ∨ (|x.1.1 - z.1| ≤ 65 ∧ |x.1.2 - z.2| ≤ 65) then
      detourCost ω x.1 x.2 - M
    else minPerimeterCost ω x.1 - M)
  else 0

/-- Every dart of a walk joins a base `β i` and `β i + e_o` for an orientation `o`, in either order.
-/
theorem exists_bondChoice {x y : ℤ × ℤ} (γ : grid.Walk x y) :
    ∃ β : ℕ → (ℤ × ℤ) × Bool, ∀ i : ℕ, i < γ.length →
      (γ.getVert i = (β i).1 ∧
          γ.getVert (i + 1) = (β i).1 + (cond (β i).2 (0, 1) (1, 0) : ℤ × ℤ)) ∨
        (γ.getVert i = (β i).1 + (cond (β i).2 (0, 1) (1, 0) : ℤ × ℤ) ∧
          γ.getVert (i + 1) = (β i).1) := by
  have h : ∀ i : ℕ, ∃ p : (ℤ × ℤ) × Bool, i < γ.length →
      (γ.getVert i = p.1 ∧ γ.getVert (i + 1) = p.1 + (cond p.2 (0, 1) (1, 0) : ℤ × ℤ)) ∨
        (γ.getVert i = p.1 + (cond p.2 (0, 1) (1, 0) : ℤ × ℤ) ∧ γ.getVert (i + 1) = p.1) := by
    intro i
    by_cases hi : i < γ.length
    · rcases gridAdj_iff.1 (γ.adj_getVert_succ hi) with h | h | h | h
      · exact ⟨(γ.getVert i, false), fun _ => Or.inl ⟨rfl, h⟩⟩
      · exact ⟨(γ.getVert i, true), fun _ => Or.inl ⟨rfl, h⟩⟩
      · exact ⟨(γ.getVert (i + 1), false), fun _ => Or.inr ⟨h, rfl⟩⟩
      · exact ⟨(γ.getVert (i + 1), true), fun _ => Or.inr ⟨h, rfl⟩⟩
    · exact ⟨((0, 0), false), fun h => absurd h hi⟩
  choose β hβ using h
  exact ⟨β, hβ⟩

/-- One step of the surgery: whatever the bond at index `j` is, there is a later index and a longer
converted prefix
whose recorded price rises by at most the charge of the bond. -/
theorem surgery_step (ω : Config) (M : ℝ≥0) (z : ℤ × ℤ) (γ : grid.Walk 0 z) (j : ℕ)
    (hj : j < γ.length) (W₁ : grid.Walk 0 (γ.getVert j)) (u : ℤ × ℤ) (o : Bool)
    (hbond : (γ.getVert j = u ∧ γ.getVert (j + 1) = u + (cond o (0, 1) (1, 0) : ℤ × ℤ)) ∨
      (γ.getVert j = u + (cond o (0, 1) (1, 0) : ℤ × ℤ) ∧ γ.getVert (j + 1) = u)) :
    ∃ j' : ℕ, j < j' ∧ j' ≤ γ.length ∧ ∃ W₁' : grid.Walk 0 (γ.getVert j'),
      ((walkCost ω W₁' : ℝ≥0) : ℝ≥0∞) +
          ((walkCost (fun e => min (ω e) M) (γ.drop j') : ℝ≥0) : ℝ≥0∞) ≤
        ((walkCost ω W₁ : ℝ≥0) : ℝ≥0∞) +
          ((walkCost (fun e => min (ω e) M) (γ.drop j) : ℝ≥0) : ℝ≥0∞) +
          ((bondCharge ω M z (u, o) : ℝ≥0) : ℝ≥0∞) ∧
      W₁'.length ≤ W₁.length + (j' - j) + 520 := by
  by_cases hlight : M < ω (cond o (vEdge u) (hEdge u))
  · by_cases hnear : (|u.1| ≤ 65 ∧ |u.2| ≤ 65) ∨ (|u.1 - z.1| ≤ 65 ∧ |u.2 - z.2| ≤ 65)
    · obtain ⟨j', hj1, hj2, W₁', h1, h2⟩ := surgery_step_detour ω M z γ j hj W₁ u o hbond hlight
      refine ⟨j', hj1, hj2, W₁', ?_, h2⟩
      simpa only [bondCharge, hlight, hnear, ↓reduceIte] using h1
    · obtain ⟨j', hj1, hj2, W₁', h1, h2⟩ :=
        surgery_step_far ω M z γ j hj W₁ u o hbond hlight hnear
      refine ⟨j', hj1, hj2, W₁', ?_, h2⟩
      simpa only [bondCharge, hlight, hnear, ↓reduceIte] using h1
  · obtain ⟨j', hj1, hj2, W₁', h1, h2⟩ := surgery_step_light ω M z γ j hj W₁ u o hbond hlight
    refine ⟨j', hj1, hj2, W₁', ?_, h2⟩
    simpa only [bondCharge, hlight, ↓reduceIte, ENNReal.coe_zero, add_zero] using h1

/-- The cost of the suffix `γ.drop 0` is the cost of `γ`. -/
theorem walkCost_drop_zero (ω : Config) {x y : ℤ × ℤ} (γ : grid.Walk x y) :
    walkCost ω (γ.drop 0) = walkCost ω γ := by
  rw [walkCost_drop_eq_sum, List.drop_zero]
  rfl

/-- Converting the walk along `γ`: there is a walk from `0` to `z` of at most `521 len γ` steps
whose raw cost is at most the
capped cost of `γ` plus the charges of its bonds. -/
theorem exists_converted_walk (ω : Config) (M : ℝ≥0) (z : ℤ × ℤ) (γ : grid.Walk 0 z)
    (β : ℕ → (ℤ × ℤ) × Bool)
    (hβ : ∀ i : ℕ, i < γ.length →
      (γ.getVert i = (β i).1 ∧
          γ.getVert (i + 1) = (β i).1 + (cond (β i).2 (0, 1) (1, 0) : ℤ × ℤ)) ∨
        (γ.getVert i = (β i).1 + (cond (β i).2 (0, 1) (1, 0) : ℤ × ℤ) ∧
          γ.getVert (i + 1) = (β i).1)) :
    ∃ W : grid.Walk 0 z, W.length ≤ 521 * γ.length ∧
      ((walkCost ω W : ℝ≥0) : ℝ≥0∞) ≤
        ((walkCost (fun e => min (ω e) M) γ : ℝ≥0) : ℝ≥0∞) +
          ((∑ i ∈ Finset.range γ.length, bondCharge ω M z (β i) : ℝ≥0) : ℝ≥0∞) := by
  let P : ℕ → Prop := fun j => ∃ W : grid.Walk 0 (γ.getVert j),
    ((walkCost ω W : ℝ≥0) : ℝ≥0∞) +
        ((walkCost (fun e => min (ω e) M) (γ.drop j) : ℝ≥0) : ℝ≥0∞) ≤
      ((walkCost (fun e => min (ω e) M) γ : ℝ≥0) : ℝ≥0∞) +
        ((∑ i ∈ Finset.range j, bondCharge ω M z (β i) : ℝ≥0) : ℝ≥0∞) ∧
      W.length ≤ 521 * j
  have h0 : P 0 := by
    refine ⟨(SimpleGraph.Walk.nil : grid.Walk 0 0).copy rfl γ.getVert_zero.symm, ?_, ?_⟩
    · rw [walkCost_drop_zero]
      simp [walkCost]
    · simp
  have hstep : ∀ j, j < γ.length → P j → ∃ j', j < j' ∧ j' ≤ γ.length ∧ P j' := by
    intro j hj ⟨W, hW, hlen⟩
    obtain ⟨j', hj1, hj2, W', h1, h2⟩ := surgery_step ω M z γ j hj W (β j).1 (β j).2 (hβ j hj)
    refine ⟨j', hj1, hj2, W', ?_, by omega⟩
    have hsum : (∑ i ∈ Finset.range j, bondCharge ω M z (β i)) + bondCharge ω M z (β j) ≤
        ∑ i ∈ Finset.range j', bondCharge ω M z (β i) := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hj1)
    calc _ ≤ _ := h1
      _ ≤ ((walkCost (fun e => min (ω e) M) γ : ℝ≥0) : ℝ≥0∞) +
            ((∑ i ∈ Finset.range j, bondCharge ω M z (β i) : ℝ≥0) : ℝ≥0∞) +
            ((bondCharge ω M z (β j) : ℝ≥0) : ℝ≥0∞) := by gcongr
      _ = ((walkCost (fun e => min (ω e) M) γ : ℝ≥0) : ℝ≥0∞) +
            (((∑ i ∈ Finset.range j, bondCharge ω M z (β i)) + bondCharge ω M z (β j) : ℝ≥0) :
              ℝ≥0∞) := by rw [ENNReal.coe_add, add_assoc]
      _ ≤ _ := by gcongr
  have key : ∀ m j, γ.length - j ≤ m → j ≤ γ.length → P j → P γ.length := by
    intro m
    induction m with
    | zero =>
      intro j hm hj hP
      obtain rfl : j = γ.length := by omega
      exact hP
    | succ m ih =>
      intro j hm hj hP
      rcases hj.eq_or_lt with rfl | hlt
      · exact hP
      · obtain ⟨j', hj1, hj2, hP'⟩ := hstep j hlt hP
        exact ih j' (by omega) hj2 hP'
  obtain ⟨W, hW, hlen⟩ := key γ.length 0 (Nat.sub_le _ _) (Nat.zero_le _) h0
  refine ⟨W.copy rfl γ.getVert_length, by simpa using hlen, ?_⟩
  have hcopy : walkCost ω (W.copy rfl γ.getVert_length) = walkCost ω W := by simp [walkCost]
  rw [hcopy]
  exact le_trans le_self_add hW

end AhlbergHoffman.Strict.Improvement.ProxySurgeryAux
