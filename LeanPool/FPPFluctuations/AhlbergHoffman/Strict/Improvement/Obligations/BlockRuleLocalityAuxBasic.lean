/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleRecordEqAuxBasic

/-!
# Local agreement of parametrized walks with a monotone clock

Source: Part V, Section 9.5. Two parametrized walks `p`, `q` whose vertices and nominal clocks agree
after the
integer shift `s` of the occurrence coordinate on an integer window `[A, B]`, where the clock of `q`
is below `a` at `A`
and above `b` at `B`, have the same record on the nominal window `[a, b]`. The clock is only
monotone (not strictly), so
the first hit of `a` and the end of the sublevel set of `b` are located by continuity and
monotonicity.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.BlockRuleLocalityAux

open AhlbergHoffman.Strict

/-- The first hit of a level `a` lies in `[A, B)` and is carried by the shift `s`. -/
theorem cutParameter_eq_of_agree (p q : ParametrizedWalk) (a : ℝ) (s A B : ℤ)
    (hA : q.val.2 A < a) (hB : a < q.val.2 B)
    (hc : ∀ u : ℝ, (A : ℝ) ≤ u → u ≤ B → p.val.2 (u + s) = q.val.2 u) :
    cutParameter p a = cutParameter q a + s ∧ (A : ℝ) ≤ cutParameter q a ∧ cutParameter q a < B :=
      by
  have hqm : Monotone q.val.2 := q.property.2.1
  have hpm : Monotone p.val.2 := p.property.2.1
  have hAB : (A : ℝ) ≤ B := by
    by_contra h
    push Not at h
    have := hqm h.le
    linarith
  have hSclosed : IsClosed {u : ℝ | a ≤ q.val.2 u} :=
      isClosed_le continuous_const q.val.2.continuous
  have hBS : (B : ℝ) ∈ {u : ℝ | a ≤ q.val.2 u} := hB.le
  have hSbdd : BddBelow {u : ℝ | a ≤ q.val.2 u} := by
    refine ⟨A, fun u hu => ?_⟩
    by_contra h
    push Not at h
    have := hqm h.le
    have hu' : a ≤ q.val.2 u := hu
    linarith
  have hl_mem : cutParameter q a ∈ {u : ℝ | a ≤ q.val.2 u} := hSclosed.csInf_mem ⟨B, hBS⟩ hSbdd
  have hl_le : cutParameter q a ≤ B := csInf_le hSbdd hBS
  have hl_ge : (A : ℝ) ≤ cutParameter q a := le_csInf ⟨B, hBS⟩ (fun u hu => by
    by_contra h
    push Not at h
    have := hqm h.le
    have hu' : a ≤ q.val.2 u := hu
    linarith)
  have hl_lt : cutParameter q a < B := by
    have hopen : IsOpen {u : ℝ | a < q.val.2 u} := isOpen_lt continuous_const q.val.2.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen B hB
    have hmem : (B : ℝ) - ε / 2 ∈ Metric.ball (B : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [abs_lt]
      constructor <;> linarith
    have h1 : a < q.val.2 ((B : ℝ) - ε / 2) := hball hmem
    have h2 : cutParameter q a ≤ (B : ℝ) - ε / 2 := csInf_le hSbdd (le_of_lt h1)
    linarith
  refine ⟨?_, hl_ge, hl_lt⟩
  have hP : IsLeast {u : ℝ | a ≤ p.val.2 u} (cutParameter q a + s) := by
    constructor
    · change a ≤ p.val.2 (cutParameter q a + s)
      rw [hc _ hl_ge hl_le]
      exact hl_mem
    · intro u hu
      have hu' : a ≤ p.val.2 u := hu
      by_contra hlt
      push Not at hlt
      by_cases hu1 : u - s < A
      · have h1 : p.val.2 u ≤ p.val.2 ((A : ℝ) + s) := hpm (by linarith)
        have h2 := hc A le_rfl hAB
        linarith
      · push Not at hu1
        have hu2 : u - s ≤ B := by linarith
        have h3 := hc (u - s) hu1 hu2
        rw [sub_add_cancel] at h3
        have h4 : a ≤ q.val.2 (u - s) := by rw [← h3]; exact hu'
        have h5 : cutParameter q a ≤ u - s := csInf_le hSbdd h4
        linarith
  exact hP.csInf_eq

/-- The end of the sublevel set of `b` lies in `[A, B)` and is carried by the shift `s`. -/
theorem sSup_eq_of_agree (p q : ParametrizedWalk) (b : ℝ) (s A B : ℤ)
    (hA : q.val.2 A ≤ b) (hB : b < q.val.2 B)
    (hc : ∀ u : ℝ, (A : ℝ) ≤ u → u ≤ B → p.val.2 (u + s) = q.val.2 u) :
    sSup {u : ℝ | p.val.2 u ≤ b} = sSup {u : ℝ | q.val.2 u ≤ b} + s ∧
      (A : ℝ) ≤ sSup {u : ℝ | q.val.2 u ≤ b} ∧ sSup {u : ℝ | q.val.2 u ≤ b} < B := by
  have hqm : Monotone q.val.2 := q.property.2.1
  have hpm : Monotone p.val.2 := p.property.2.1
  have hAB : (A : ℝ) ≤ B := by
    by_contra h
    push Not at h
    have := hqm h.le
    linarith
  have hTclosed : IsClosed {u : ℝ | q.val.2 u ≤ b} :=
      isClosed_le q.val.2.continuous continuous_const
  have hAT : (A : ℝ) ∈ {u : ℝ | q.val.2 u ≤ b} := hA
  have hTbdd : BddAbove {u : ℝ | q.val.2 u ≤ b} := by
    refine ⟨B, fun u hu => ?_⟩
    by_contra h
    push Not at h
    have := hqm h.le
    have hu' : q.val.2 u ≤ b := hu
    linarith
  have hr_mem : sSup {u : ℝ | q.val.2 u ≤ b} ∈ {u : ℝ | q.val.2 u ≤ b} :=
    hTclosed.csSup_mem ⟨A, hAT⟩ hTbdd
  have hr_ge : (A : ℝ) ≤ sSup {u : ℝ | q.val.2 u ≤ b} := le_csSup hTbdd hAT
  have hr_le : sSup {u : ℝ | q.val.2 u ≤ b} ≤ B := csSup_le ⟨A, hAT⟩ (fun u hu => by
    by_contra h
    push Not at h
    have := hqm h.le
    have hu' : q.val.2 u ≤ b := hu
    linarith)
  have hr_lt : sSup {u : ℝ | q.val.2 u ≤ b} < B := by
    refine lt_of_le_of_ne hr_le (fun h => ?_)
    have h1 : q.val.2 (sSup {u : ℝ | q.val.2 u ≤ b}) ≤ b := hr_mem
    rw [h] at h1
    linarith
  refine ⟨?_, hr_ge, hr_lt⟩
  have hP : IsGreatest {u : ℝ | p.val.2 u ≤ b} (sSup {u : ℝ | q.val.2 u ≤ b} + s) := by
    constructor
    · change p.val.2 (sSup {u : ℝ | q.val.2 u ≤ b} + s) ≤ b
      rw [hc _ hr_ge hr_lt.le]
      exact hr_mem
    · intro u hu
      have hu' : p.val.2 u ≤ b := hu
      by_contra hlt
      push Not at hlt
      by_cases hu1 : u - s ≤ B
      · have hu2 : (A : ℝ) ≤ u - s := by linarith
        have h3 := hc (u - s) hu2 hu1
        rw [sub_add_cancel] at h3
        have h4 : q.val.2 (u - s) ≤ b := by rw [← h3]; exact hu'
        have h5 : u - s ≤ sSup {u : ℝ | q.val.2 u ≤ b} := le_csSup hTbdd h4
        linarith
      · push Not at hu1
        have h1 : p.val.2 ((B : ℝ) + s) ≤ p.val.2 u := hpm (by linarith)
        have h2 := hc B hAB le_rfl
        linarith
  exact hP.csSup_eq

/-- The record of a window is unchanged by an integer relabeling of the occurrence indices that
matches the vertices
and the clock on an integer window `[A, B]` on which the clock of `q` passes from below `a` to
  above `b`. -/
theorem roadRecord_eq_of_agree (p q : ParametrizedWalk) (a b : ℝ) (hab : a ≤ b) (s A B : ℤ)
    (hA : q.val.2 A < a) (hB : b < q.val.2 B)
    (hv : ∀ i : ℤ, A ≤ i → i ≤ B → p.val.1 (i + s) = q.val.1 i)
    (hc : ∀ u : ℝ, (A : ℝ) ≤ u → u ≤ B → p.val.2 (u + s) = q.val.2 u) :
    roadRecord p a b hab = roadRecord q a b hab := by
  obtain ⟨hl, hlA, hlB⟩ := cutParameter_eq_of_agree p q a s A B hA (hab.trans_lt hB) hc
  obtain ⟨hr, hrA, hrB⟩ := sSup_eq_of_agree p q b s A B (hA.le.trans hab) hB hc
  refine ConcatRuleRecordEqAux.roadRecord_eq_of_shift p q a b hab s (A + s) (B + s) hl hr ?_ ?_ ?_
    ?_ ?_ ?_
  · rw [hl]; push_cast; linarith
  · rw [hl]; push_cast; linarith
  · rw [hr]; push_cast; linarith
  · rw [hr]; push_cast; linarith
  · intro i hi1 hi2
    have := hv (i - s) (by omega) (by omega)
    simpa using this
  · intro w hw1 hw2
    have := hc (w - s) (by push_cast at hw1; linarith) (by push_cast at hw2; linarith)
    simpa using this

end AhlbergHoffman.Strict.Improvement.BlockRuleLocalityAux
