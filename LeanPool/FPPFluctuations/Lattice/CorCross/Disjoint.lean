/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
import LeanPool.FPPFluctuations.Lattice.BK

/-! A union bound over the four endpoints of two disjoint crossings. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private def corCross_pairEvent (x y : Fin 2 → Vertex 1) (t : Fin 2 → ℝ) :
    Set (Config 1) :=
  {ω | ∃ p : ∀ i, (latticeGraph 1).Walk (x i) (y i),
    Pairwise (fun i j => List.Disjoint (p i).edges (p j).edges) ∧
    ∀ i, (walkCost ω (p i) : ℝ) < t i}

private theorem corCross_pairEvent_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (x y : Fin 2 → Vertex 1)
    (t : Fin 2 → ℝ) {p : ℝ≥0∞} (hp : ∀ i, P (corFreeEvent (x i) (y i) (t i)) ≤ p) :
    P (corCross_pairEvent x y t) ≤ p ^ 2 := by
  refine (measure_exists_disjoint_walks_lt_le hP x y t).trans ?_
  rw [Fin.prod_univ_two, sq]
  have hweak (i : Fin 2) :
      {ω | (passageTime ω (x i) (y i) : ℝ) < t i} ⊆ corFreeEvent (x i) (y i) (t i) :=
    fun ω h => by
      change (passageTime ω (x i) (y i) : ℝ) ≤ t i
      exact le_of_lt (show (passageTime ω (x i) (y i) : ℝ) < t i from h)
  exact mul_le_mul' ((measure_mono (hweak 0)).trans (hp 0))
    ((measure_mono (hweak 1)).trans (hp 1))

theorem corCross_measure_pair_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    {B : Set (Vertex 1)} (hB : B.Finite) (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ≥0∞}
    (hp : ∀ u v : B, P (corFreeEvent u.val v.val (μ.val (point (v.val - u.val)) - s + ε)) ≤ p) :
    P (corCheapPair μ univ B s) ≤ ((B.ncard : ℕ) : ℝ≥0∞) ^ 4 * p ^ 2 := by
  classical
  let : Fintype B := hB.fintype
  let J := B × B × B × B
  let x (j : J) : Fin 2 → Vertex 1 := ![j.1.val, j.2.2.1.val]
  let y (j : J) : Fin 2 → Vertex 1 := ![j.2.1.val, j.2.2.2.val]
  let t (j : J) (i : Fin 2) := μ.val (point (y j i - x j i)) - s + ε
  let A (j : J) := corCross_pairEvent (x j) (y j) (t j)
  have hsub : corCheapPair μ univ B s ⊆ ⋃ j, A j := by
    rintro ω ⟨u, v, u', v', γ, γ', _, _, _, _, hd, hc, hc'⟩
    let j : J := (u, v, u', v')
    let w : ∀ i : Fin 2, (latticeGraph 1).Walk (x j i) (y j i) :=
      Fin.cases γ (fun i => Fin.cases γ' (fun j => j.elim0) i)
    refine mem_iUnion.mpr ⟨j, w, ?_, ?_⟩
    · intro i l hil
      fin_cases i <;> fin_cases l
      · exact (hil rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hil rfl).elim
    · intro i
      fin_cases i
      · exact hc.trans_lt (lt_add_of_pos_right _ hε)
      · exact hc'.trans_lt (lt_add_of_pos_right _ hε)
  have hu (j : J) : P (A j) ≤ p ^ 2 := by
    apply corCross_pairEvent_le hP
    intro i
    fin_cases i
    · exact hp j.1 j.2.1
    · exact hp j.2.2.1 j.2.2.2
  calc
    _ ≤ P (⋃ j, A j) := measure_mono hsub
    _ ≤ ∑ j, P (A j) := measure_iUnion_fintype_le P A
    _ ≤ ∑ _j : J, p ^ 2 := Finset.sum_le_sum fun j _ => hu j
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp only [J, Fintype.card_prod, Nat.cast_mul, Set.ncard_eq_toFinset_card', toFinset_card,
        pow_succ, pow_zero, one_mul, mul_assoc]

end FPPLattice
