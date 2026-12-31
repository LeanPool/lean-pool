/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BoundedInfOrZero
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BoundedSupOrZero
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Measurability of countable envelopes

A countable infimum or supremum restricted by a measurable random threshold is measurable. The
definitions use zero when the selected set is empty or lacks the required bound. This supports
the forward corrections in Lemma 7.2 of *Geodesics with a common direction in the planar corner
growth model*.

These envelopes occur in `eq:Dpm`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology Pointwise

namespace LPP.NoThreeGeodesics

/-- The restricted countable infimum in `eq:Dpm` is measurable, including its zero default when
the selected values are empty or unbounded below. The threshold may be any measurable random
real variable. -/
theorem measurable_boundedInfOrZero_on_countable_set
    {Ω ι : Type*} [MeasurableSpace Ω] {J : Set ι} (hJ : J.Countable)
    (cutoff : ι → ℝ) (threshold : Ω → ℝ) (value : ι → Ω → ℝ)
    (hthreshold : Measurable threshold)
    (hvalue : ∀ i ∈ J, Measurable (value i)) :
    Measurable (fun ω => boundedInfOrZero
      {r | ∃ i ∈ J, threshold ω < cutoff i ∧ r = value i ω}) := by
  classical
  let S : Ω → Set ℝ := fun ω =>
    {r | ∃ i ∈ J, threshold ω < cutoff i ∧ r = value i ω}
  change Measurable (fun ω => boundedInfOrZero (S ω))
  -- The threshold cut and each value in the countable family are measurable.
  have hcut (i : ι) : MeasurableSet {ω | threshold ω < cutoff i} :=
    measurableSet_lt hthreshold measurable_const
  have hval (i : ι) (hi : i ∈ J) : Measurable (value i) := hvalue i hi
  have hnonempty : MeasurableSet {ω | (S ω).Nonempty} := by
    -- Nonemptiness is the countable union of the individual threshold cuts.
    have heq : {ω | (S ω).Nonempty} = ⋃ i ∈ J, {ω | threshold ω < cutoff i} := by
      ext ω
      constructor
      · rintro ⟨r, hr⟩
        rcases hr with ⟨i, hiJ, hcut, rfl⟩
        exact Set.mem_iUnion₂.mpr ⟨i, hiJ, hcut⟩
      · intro hω
        rcases Set.mem_iUnion₂.mp hω with ⟨i, hiJ, hcut⟩
        change threshold ω < cutoff i at hcut
        exact ⟨value i ω, ⟨i, hiJ, hcut, rfl⟩⟩
    rw [heq]
    exact MeasurableSet.biUnion hJ fun i _ => hcut i
  -- Replace inactive indices by zero to use the countable bounded-range lemma.
  have hbounded : MeasurableSet {ω | BddBelow (S ω)} := by
    let envelope : J → Ω → ℝ := fun i ω =>
      if threshold ω < cutoff i.val then value i.val ω else 0
    have hEnvelope (i : J) : Measurable (envelope i) := by
      dsimp [envelope]
      exact Measurable.ite (hcut i.val) (hval i.val i.property) measurable_const
    have hrange : MeasurableSet {ω | BddBelow (range (fun i : J => envelope i ω))} :=
      @measurableSet_bddBelow_range ℝ Ω inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance J (hJ.to_subtype)
        (fun i ω => envelope i ω) hEnvelope
    have hselected_subset (ω : Ω) : S ω ⊆ range (fun i : J => envelope i ω) := by
      rintro r ⟨i, hiJ, hcutω, rfl⟩
      exact ⟨⟨i, hiJ⟩, by simp [envelope, hcutω]⟩
    have hrange_subset (ω : Ω) :
        range (fun i : J => envelope i ω) ⊆ S ω ∪ {0} := by
      rintro r ⟨i, rfl⟩
      by_cases hcutω : threshold ω < cutoff i.val
      · simpa only [Set.mem_union, envelope, hcutω, ite_true] using
          (Or.inl (show value i.val ω ∈ S ω from ⟨i.val, i.property, hcutω, rfl⟩) :
            value i.val ω ∈ S ω ∪ {0})
      · simpa only [Set.mem_union, envelope, hcutω, ite_false] using
          (Or.inr (show 0 ∈ ({0} : Set ℝ) from rfl) : 0 ∈ S ω ∪ {0})
    have hbounded_iff (ω : Ω) :
        BddBelow (S ω) ↔ BddBelow (range (fun i : J => envelope i ω)) := by
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨min b 0, ?_⟩
        intro r hr
        rcases hrange_subset ω hr with hselected | hzero
        · exact (min_le_left b 0).trans (hb hselected)
        · rw [Set.mem_singleton_iff.mp hzero]
          exact min_le_right b 0
      · rintro ⟨b, hb⟩
        refine ⟨b, ?_⟩
        intro r hr
        exact hb (hselected_subset ω hr)
    have heq : {ω | BddBelow (S ω)} =
        {ω | BddBelow (range (fun i : J => envelope i ω))} := by
      ext ω
      exact hbounded_iff ω
    rw [heq]
    exact hrange
  have hgood : MeasurableSet {ω | (S ω).Nonempty ∧ BddBelow (S ω)} :=
    hnonempty.inter hbounded
  have hexists_lt (a : ℝ) :
      MeasurableSet {ω | ∃ i ∈ J, threshold ω < cutoff i ∧ value i ω < a} := by
    have heq : {ω | ∃ i ∈ J, threshold ω < cutoff i ∧ value i ω < a} =
        ⋃ i ∈ J, {ω | threshold ω < cutoff i ∧ value i ω < a} := by
      ext ω
      constructor
      · rintro ⟨i, hiJ, hcut, hval⟩
        exact Set.mem_iUnion₂.mpr ⟨i, hiJ, ⟨hcut, hval⟩⟩
      · intro hω
        rcases Set.mem_iUnion₂.mp hω with ⟨i, hiJ, hmem⟩
        change threshold ω < cutoff i ∧ value i ω < a at hmem
        exact ⟨i, hiJ, hmem.1, hmem.2⟩
    rw [heq]
    exact MeasurableSet.biUnion hJ fun i hiJ =>
      (hcut i).inter (measurableSet_lt (hval i hiJ) measurable_const)
  -- The infimum has measurable sublevel sets both where it exists and where zero is used.
  have hpoint (a : ℝ) (ω : Ω) :
      boundedInfOrZero (S ω) < a ↔
        (¬((S ω).Nonempty ∧ BddBelow (S ω)) ∧ (0 : ℝ) < a) ∨
          (((S ω).Nonempty ∧ BddBelow (S ω)) ∧
            ∃ i ∈ J, threshold ω < cutoff i ∧ value i ω < a) := by
    by_cases hg : (S ω).Nonempty ∧ BddBelow (S ω)
    · have hInf : boundedInfOrZero (S ω) = sInf (S ω) := by
        simp [boundedInfOrZero, hg]
      rw [hInf]
      rw [csInf_lt_iff hg.2 hg.1]
      constructor
      · rintro ⟨r, ⟨i, hiJ, hcut, rfl⟩, hr⟩
        exact Or.inr ⟨hg, ⟨i, hiJ, hcut, hr⟩⟩
      · rintro (⟨hbad, _⟩ | ⟨_, ⟨i, hiJ, hcut, hr⟩⟩)
        · exact (hbad hg).elim
        · exact ⟨value i ω, ⟨i, hiJ, hcut, rfl⟩, hr⟩
    · have hzero : boundedInfOrZero (S ω) = 0 := by
        simp [boundedInfOrZero, hg]
      rw [hzero]
      constructor
      · intro ha
        exact Or.inl ⟨hg, ha⟩
      · rintro (⟨_, ha⟩ | ⟨hg', _⟩)
        · exact ha
        · exact (hg hg').elim
  have hpreimage (a : ℝ) :
      (fun ω => boundedInfOrZero (S ω)) ⁻¹' Iio a =
        ({ω | ¬((S ω).Nonempty ∧ BddBelow (S ω))} ∩ {ω | (0 : ℝ) < a}) ∪
          ({ω | (S ω).Nonempty ∧ BddBelow (S ω)} ∩ {ω |
            ∃ i ∈ J, threshold ω < cutoff i ∧ value i ω < a}) := by
    ext ω
    simpa only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_inter_iff] using hpoint a ω
  have hnotgood : MeasurableSet {ω | ¬((S ω).Nonempty ∧ BddBelow (S ω))} := by
    have heq : {ω | ¬((S ω).Nonempty ∧ BddBelow (S ω))} =
        {ω | (S ω).Nonempty ∧ BddBelow (S ω)}ᶜ := by
      ext ω
      simp
    rw [heq]
    exact hgood.compl
  apply measurable_of_Iio
  intro a
  have hzero : MeasurableSet {ω : Ω | (0 : ℝ) < a} := by
    exact measurableSet_lt (measurable_const : Measurable fun _ : Ω => (0 : ℝ))
      (measurable_const : Measurable fun _ : Ω => a)
  rw [hpreimage a]
  exact (hnotgood.inter hzero).union
    (hgood.inter (hexists_lt a))

/-- Negating a set converts its zero-default supremum to the negative zero-default infimum,
including empty and unbounded sets (`eq:Dpm`). -/
theorem boundedSupOrZero_eq_neg_boundedInfOrZero_neg (S : Set ℝ) :
    boundedSupOrZero S = -boundedInfOrZero (-S) := by
  classical
  by_cases h : S.Nonempty ∧ BddAbove S
  · have hNegNonempty : (-S).Nonempty := Set.nonempty_neg.mpr h.1
    have hNegBounded : BddBelow (-S) := by
      rcases h.2 with ⟨b, hb⟩
      refine ⟨-b, ?_⟩
      intro r hr
      rw [Set.mem_neg] at hr
      calc
        -b ≤ -(-r) := neg_le_neg (hb hr)
        _ = r := by ring
    have hSup : sSup S = -sInf (-S) := by
      simpa only [neg_neg] using Real.sSup_neg (-S)
    rw [boundedSupOrZero, ite_eq_left h, boundedInfOrZero,
      ite_eq_left ⟨hNegNonempty, hNegBounded⟩, hSup]
  · have hNeg : ¬ ((-S).Nonempty ∧ BddBelow (-S)) := by
      intro hNeg
      apply h
      refine ⟨Set.nonempty_neg.mp hNeg.1, ?_⟩
      rcases hNeg.2 with ⟨b, hb⟩
      refine ⟨-b, ?_⟩
      intro r hr
      have hNegR : -r ∈ -S := by
        rw [Set.mem_neg]
        simpa using hr
      have hLower := hb hNegR
      linarith
    rw [boundedSupOrZero, ite_eq_right h, boundedInfOrZero, ite_eq_right hNeg]
    simp

/-- The restricted countable supremum in `eq:Dpm` is measurable, including its zero default when
the selected values are empty or unbounded above. The threshold may be any measurable random
real variable. -/
theorem measurable_boundedSupOrZero_on_countable_set
    {Ω ι : Type*} [MeasurableSpace Ω] {J : Set ι} (hJ : J.Countable)
    (cutoff : ι → ℝ) (threshold : Ω → ℝ) (value : ι → Ω → ℝ)
    (hthreshold : Measurable threshold)
    (hvalue : ∀ i ∈ J, Measurable (value i)) :
    Measurable (fun ω => boundedSupOrZero
      {r | ∃ i ∈ J, cutoff i < threshold ω ∧ r = value i ω}) := by
  classical
  let S : Ω → Set ℝ := fun ω =>
    {r | ∃ i ∈ J, cutoff i < threshold ω ∧ r = value i ω}
  let T : Ω → Set ℝ := fun ω =>
    {r | ∃ i ∈ J, -threshold ω < -cutoff i ∧ r = -value i ω}
  have hThresholdNeg : Measurable (fun ω => -threshold ω) :=
    measurable_neg.comp hthreshold
  have hValueNeg (i : ι) (hi : i ∈ J) : Measurable (fun ω => -value i ω) :=
    (hvalue i hi).neg
  have hInf : Measurable (fun ω => boundedInfOrZero (T ω)) :=
    measurable_boundedInfOrZero_on_countable_set hJ
      (fun i => -cutoff i) (fun ω => -threshold ω)
      (fun i ω => -value i ω) hThresholdNeg hValueNeg
  have hNegSet (ω : Ω) : T ω = -S ω := by
    ext r
    rw [Set.mem_neg]
    simp only [S, T, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hcut, hvalue⟩
      refine ⟨i, hi, ?_, ?_⟩
      · exact (neg_lt_neg_iff.mp hcut)
      · linarith
    · rintro ⟨i, hi, hcut, hvalue⟩
      refine ⟨i, hi, neg_lt_neg hcut, ?_⟩
      linarith
  have hSupEq : (fun ω => boundedSupOrZero (S ω)) =
      fun ω => -boundedInfOrZero (T ω) := by
    funext ω
    rw [hNegSet ω]
    exact boundedSupOrZero_eq_neg_boundedInfOrZero_neg (S ω)
  rw [hSupEq]
  exact hInf.neg

end LPP.NoThreeGeodesics
