/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurable minimization over terminal heights

The ordering is a fixed enumeration of relative heights. The initial height is
used on the measurable event that there is no least-cost terminal height.
-/

public section

open MeasureTheory CurvatureVariance Set

namespace FPPLattice

/-- The fixed natural-number code for height relative to the starting height. -/
def regHeightCode (x : ℤ) : ℤ ≃ ℕ :=
  (Equiv.subRight x).trans Equiv.intEquivNat

private def regHeightMinimizes {Ω : Type*} (f : ℤ → Ω → EReal) (ω : Ω) (y : ℤ) : Prop :=
  f y ω = ⨅ z : ℤ, f z ω

private theorem regHeightMinimizes_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {f : ℤ → Ω → EReal} (hf : ∀ y, Measurable (f y)) (y : ℤ) :
    MeasurableSet {ω | regHeightMinimizes f ω y} :=
  measurableSet_eq_fun (hf y) (Measurable.iInf hf)

private noncomputable def regHeightFirstIndex {Ω : Type*} (f : ℤ → Ω → EReal)
    (x : ℤ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ n, regHeightMinimizes f ω ((regHeightCode x).symm n) then
    Nat.find h else regHeightCode x x

private theorem regHeightFirstIndex_measurable {Ω : Type*} [MeasurableSpace Ω]
    {f : ℤ → Ω → EReal} (hf : ∀ y, Measurable (f y)) (x : ℤ) :
    Measurable (regHeightFirstIndex f x) := by
  classical
  let A (n : ℕ) := {ω | regHeightMinimizes f ω ((regHeightCode x).symm n)}
  have hm (n : ℕ) : MeasurableSet (A n) := regHeightMinimizes_measurableSet hf _
  refine measurable_to_countable' fun n => ?_
  change MeasurableSet {ω | regHeightFirstIndex f x ω = n}
  have hset : {ω | regHeightFirstIndex f x ω = n} =
      (A n ∩ ⋂ m : Fin n, (A m).compl) ∪
        {ω | regHeightCode x x = n} ∩ (⋃ m, A m)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_iUnion]
    by_cases h : ∃ m, ω ∈ A m
    · have h' : ∃ m, regHeightMinimizes f ω ((regHeightCode x).symm m) := h
      rw [regHeightFirstIndex, dite_eq_left h']
      simp only [h, not_true_eq_false, and_false, or_false]
      constructor
      · intro hn
        refine ⟨hn ▸ Nat.find_spec h', fun m => Nat.find_min h' ?_⟩
        simpa only [hn] using m.isLt
      · rintro ⟨hn, hmin⟩
        refine le_antisymm (Nat.find_min' h' hn) (le_of_not_gt fun hlt => ?_)
        exact hmin ⟨Nat.find h', hlt⟩ (Nat.find_spec h')
    · have hn : ω ∉ A n := fun H => h ⟨n, H⟩
      have h' : ¬∃ m, regHeightMinimizes f ω ((regHeightCode x).symm m) := h
      rw [regHeightFirstIndex, dite_eq_right h']
      simp only [h, hn, false_and, not_false_eq_true, and_true, false_or]
  rw [hset]
  have hc : MeasurableSet {ω : Ω | regHeightCode x x = n} := by
    by_cases h : regHeightCode x x = n <;> simp [h]
  exact ((hm n).inter (MeasurableSet.iInter fun m : Fin n => (hm m).compl)).union
    (hc.inter (MeasurableSet.iUnion hm).compl)

/-- The first minimizing terminal height in a fixed enumeration about the starting height. -/
noncomputable def regHeightSelector {Ω : Type*} (f : ℤ → Ω → EReal) (x : ℤ) (ω : Ω) : ℤ :=
  (regHeightCode x).symm (regHeightFirstIndex f x ω)

theorem regHeightSelector_measurable {Ω : Type*} [MeasurableSpace Ω]
    {f : ℤ → Ω → EReal} (hf : ∀ y, Measurable (f y)) (x : ℤ) :
    Measurable (regHeightSelector f x) :=
  (measurable_of_countable (regHeightCode x).symm).comp (regHeightFirstIndex_measurable hf x)

theorem regHeightSelector_spec {Ω : Type*} (f : ℤ → Ω → EReal) (x : ℤ) (ω : Ω)
    (h : ∃ y : ℤ, f y ω = ⨅ z : ℤ, f z ω) :
    f (regHeightSelector f x ω) ω = (⨅ z : ℤ, f z ω) ∧
      ∀ z : ℤ, f z ω = (⨅ w : ℤ, f w ω) →
        regHeightCode x (regHeightSelector f x ω) ≤ regHeightCode x z := by
  classical
  have he : ∃ n, regHeightMinimizes f ω ((regHeightCode x).symm n) := by
    obtain ⟨y, hy⟩ := h
    exact ⟨regHeightCode x y, by simpa only [Equiv.symm_apply_apply, regHeightMinimizes] using hy⟩
  unfold regHeightSelector regHeightFirstIndex
  rw [dite_eq_left he, Equiv.apply_symm_apply]
  refine ⟨Nat.find_spec he, fun z hz => Nat.find_min' he ?_⟩
  simpa only [Equiv.symm_apply_apply, regHeightMinimizes] using hz

theorem regHeightSelector_existsUnique {Ω : Type*} (f : ℤ → Ω → EReal) (x : ℤ) (ω : Ω)
    (h : ∃ y : ℤ, f y ω = ⨅ z : ℤ, f z ω) :
    ∃! y, f y ω = (⨅ z : ℤ, f z ω) ∧
      ∀ z : ℤ, f z ω = (⨅ w : ℤ, f w ω) → regHeightCode x y ≤ regHeightCode x z := by
  obtain ⟨hs, hm⟩ := regHeightSelector_spec f x ω h
  exact ⟨regHeightSelector f x ω, ⟨hs, hm⟩, fun z hz =>
    (regHeightCode x).injective (le_antisymm (hz.2 _ hs) (hm z hz.1))⟩

theorem regHeightSelector_eq_start {Ω : Type*} (f : ℤ → Ω → EReal) (x : ℤ) (ω : Ω)
    (h : ¬∃ y : ℤ, f y ω = ⨅ z : ℤ, f z ω) :
    regHeightSelector f x ω = x := by
  classical
  have hn : ¬∃ n, regHeightMinimizes f ω ((regHeightCode x).symm n) :=
    fun ⟨n, hn⟩ => h ⟨_, hn⟩
  rw [regHeightSelector, regHeightFirstIndex, dite_eq_right hn, Equiv.symm_apply_apply]

end FPPLattice
