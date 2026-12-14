/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
Fixed-pair costs of limiting epigraphs. Compact level intervals give measurable
tests even when the fiber is empty or unbounded below.
-/

public section

open Set TopologicalSpace

namespace FPPLattice

private theorem int_nearDiag_isClosed_fiberHit {S : Set ℝ} (hS : IsCompact S) (x y : ℝ) :
    IsClosed {E : intEpiSpace | ∃ z ∈ S, intEpiReach E x y z} := by
  let f : ℝ → OnePoint (ℝ × ℝ × ℝ) := fun z => ↑((x, y, z) : ℝ × ℝ × ℝ)
  have hf : Continuous f := OnePoint.continuous_coe.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have heq : {E : intEpiSpace | ∃ z ∈ S, intEpiReach E x y z} =
      {E : intEpiSpace | ((E : Set _) ∩ f '' S).Nonempty} := by
    ext E
    constructor
    · rintro ⟨z, hz, hreach⟩
      exact ⟨f z, hreach, z, hz, rfl⟩
    · rintro ⟨_, hreach, z, hz, rfl⟩
      exact ⟨z, hz, hreach⟩
  rw [heq]
  exact NonemptyCompacts.isClosed_inter_nonempty_of_isClosed (hS.image hf).isClosed

private theorem int_nearDiag_epiCost_lt_iff (E : intEpiSpace) (x y : ℝ) (a : EReal) :
    intEpiCost E x y < a ↔ ∃ z : ℝ, intEpiReach E x y z ∧ (z : EReal) < a := by
  constructor
  · intro h
    by_contra! hnone
    exact h.not_ge (le_sInf (by rintro _ ⟨z, hz, rfl⟩; exact hnone z hz))
  · rintro ⟨z, hz, hza⟩
    have hle : intEpiCost E x y ≤ (z : EReal) := sInf_le ⟨z, hz, rfl⟩
    exact hle.trans_lt hza

/-- The extended-real fixed-pair cost is Borel measurable on the epigraph space. -/
theorem int_measurable_epiCost (x y : ℝ) : Measurable (fun E : intEpiSpace => intEpiCost E x y) :=
  by
  apply measurable_of_Iio
  intro a
  let hit : ℚ × ℚ → Set intEpiSpace := fun q =>
    if ((q.2 : ℝ) : EReal) < a then
      {E | ∃ z ∈ Icc (q.1 : ℝ) (q.2 : ℝ), intEpiReach E x y z}
    else ∅
  have heq : (fun E : intEpiSpace => intEpiCost E x y) ⁻¹' Iio a = ⋃ q, hit q := by
    ext E
    change intEpiCost E x y < a ↔ E ∈ ⋃ q, hit q
    rw [int_nearDiag_epiCost_lt_iff, mem_iUnion]
    constructor
    · rintro ⟨z, hz, hza⟩
      obtain ⟨q, hzq, hqa⟩ := EReal.exists_rat_btwn_of_lt hza
      obtain ⟨p, hp⟩ := exists_rat_lt z
      refine ⟨(p, q), ?_⟩
      dsimp only [hit]
      rw [ite_eq_left hqa]
      exact ⟨z, ⟨hp.le, (EReal.coe_lt_coe_iff.mp hzq).le⟩, hz⟩
    · rintro ⟨q, hq⟩
      dsimp only [hit] at hq
      by_cases hqa : ((q.2 : ℝ) : EReal) < a
      · rw [ite_eq_left hqa] at hq
        obtain ⟨z, hz, hreach⟩ := hq
        exact ⟨z, hreach, (EReal.coe_le_coe_iff.mpr hz.2).trans_lt hqa⟩
      · rw [ite_eq_right hqa] at hq
        exact hq.elim
  rw [heq]
  apply MeasurableSet.iUnion
  intro q
  dsimp only [hit]
  by_cases hqa : ((q.2 : ℝ) : EReal) < a
  · rw [ite_eq_left hqa]
    exact (int_nearDiag_isClosed_fiberHit isCompact_Icc x y).measurableSet
  · rw [ite_eq_right hqa]
    exact MeasurableSet.empty

/-- A nonempty fiber bounded below attains its extended-real infimum. -/
theorem int_epiCost_attained {E : intEpiSpace} {x y : ℝ}
    (hB : BddBelow {z | intEpiReach E x y z}) (hN : ∃ z, intEpiReach E x y z) :
    intEpiReach E x y (intEpiCost E x y).toReal ∧
      intEpiCost E x y = ((intEpiCost E x y).toReal : EReal) := by
  let S : Set ℝ := {z | intEpiReach E x y z}
  have hm : sInf S ∈ S := (int_isClosed_epiFiber E x y).csInf_mem hN hB
  have heq : intEpiCost E x y = ((sInf S : ℝ) : EReal) := by
    have hle : intEpiCost E x y ≤ ((sInf S : ℝ) : EReal) := sInf_le ⟨sInf S, hm, rfl⟩
    refine le_antisymm hle ?_
    apply le_sInf
    rintro _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hB hz)
  rw [heq, EReal.toReal_coe]
  exact ⟨hm, rfl⟩

/-- Translating the epigraph and both endpoints leaves the fixed-pair cost unchanged. -/
theorem int_epiCost_translate (E : intEpiSpace) (d x y : ℝ) :
    intEpiCost (intTranslateEpi d E) (x + d) (y + d) = intEpiCost E x y := by
  have hreach (z : ℝ) :
      intEpiReach (intTranslateEpi d E) (x + d) (y + d) z ↔ intEpiReach E x y z := by
    rw [intEpiReach, int_translateEpi_carrier]
    constructor
    · rintro ⟨p, hp, heq⟩
      induction p using OnePoint.rec with
      | infty => simp at heq
      | coe p =>
        rcases p with ⟨u, w, a⟩
        have hcoords : (u + d, w + d, a) = (x + d, y + d, z) :=
          OnePoint.coe_injective heq
        have huv : u = x := add_right_cancel (congrArg Prod.fst hcoords)
        have hwv : w = y := add_right_cancel (congrArg (fun p => p.2.1) hcoords)
        have haz : a = z := congrArg (fun p => p.2.2) hcoords
        simpa only [huv, hwv, haz] using (show intEpiReach E u w a from hp)
    · intro hz
      exact ⟨↑((x, y, z) : ℝ × ℝ × ℝ), hz, rfl⟩
  unfold intEpiCost
  congr 2
  exact Set.ext hreach

end FPPLattice
