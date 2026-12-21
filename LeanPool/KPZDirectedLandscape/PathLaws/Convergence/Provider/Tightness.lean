/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.IntervalEquicontinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.IntervalCompactContainment
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Tightness of continuous interval laws

The compact containment proof of Billingsley, Theorem 7.3.
-/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

/-- `prop:polyexist / prop:conv:weak (Billingsley tightness)`. A family of continuous interval laws
is tight exactly when initial tails and short-increment tails vanish uniformly. -/
theorem isTightMeasureSet_continuousMap_Icc_iff_provider :
    ∀ (a b : ℝ) (hab : a ≤ b) (S : Set (ProbabilityMeasure C(Icc a b, ℝ))),
      IsTightMeasureSet ((fun P : ProbabilityMeasure C(Icc a b, ℝ) ↦
          (P : Measure C(Icc a b, ℝ))) '' S) ↔
        (∀ ρ : ℝ≥0∞, 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧ ∀ P ∈ S,
          (P : Measure C(Icc a b, ℝ)) {f | M < |f ⟨a, le_rfl, hab⟩|} ≤ ρ) ∧
        (∀ ε : ℝ, 0 < ε → ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ S,
          (P : Measure C(Icc a b, ℝ))
            {f | ∃ u v : Icc a b, dist u v ≤ δ ∧ ε < dist (f u) (f v)} ≤ ρ) := by
  classical
  intro a b hab S
  constructor
  · intro hS
    have hcompact := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS
    constructor
    · intro ρ hρ
      obtain ⟨K, hK, htail⟩ := hcompact ρ hρ
      -- Initial evaluation maps the compact family into a bounded real set.
      obtain ⟨M, hM, hbound⟩ :=
        (hK.image (continuous_eval_const (⟨a, le_rfl, hab⟩ : Icc a b))).isBounded.exists_pos_norm_le
      refine ⟨M, hM.le, fun P hP => ?_⟩
      apply le_trans (measure_mono ?_) (htail _ ⟨P, hP, rfl⟩)
      intro f hf hmem
      exact (not_lt_of_ge (hbound (f ⟨a, le_rfl, hab⟩) ⟨f, hmem, rfl⟩)) hf
    · intro ε hε ρ hρ
      obtain ⟨K, hK, htail⟩ := hcompact ρ hρ
      -- A compact family has a common modulus at every positive tolerance.
      obtain ⟨δ, hδ, hdisj⟩ := PathLaws.exists_uniform_modulus_of_isCompact a b K hK ε hε
      refine ⟨δ, hδ, fun P hP => ?_⟩
      apply le_trans (measure_mono ?_) (htail _ ⟨P, hP, rfl⟩)
      intro f hf hmem
      exact Set.disjoint_left.mp hdisj hmem hf
  · rintro ⟨hinitial, hmodulus⟩
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ρ hρ
    -- Allocate a summable budget, reserving its first term for the initial tail.
    obtain ⟨q, hq, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hρ.ne' ℕ
    obtain ⟨M, _, hM⟩ := hinitial (q 0) (hq 0)
    have hscale : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ S,
        (P : Measure C(Icc a b, ℝ))
          {f | ∃ u v : Icc a b, dist u v ≤ δ ∧
            (2⁻¹ : ℝ) ^ n < dist (f u) (f v)} ≤ q (n + 1) :=
      fun n => hmodulus _ (pow_pos (by norm_num) _) _ (hq (n + 1))
    choose δ hδ htail using hscale
    -- The common vanishing modulus and initial bound give a compact set.
    let K : Set C(Icc a b, ℝ) := {f | |f ⟨a, le_rfl, hab⟩| ≤ M ∧
      ∀ n, f ∉ {f | ∃ u v : Icc a b, dist u v ≤ δ n ∧
        (2⁻¹ : ℝ) ^ n < dist (f u) (f v)}}
    have hK : IsCompact K := PathLaws.isCompact_interval_modulus_set a b hab M δ _ hδ
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    refine ⟨K, hK, ?_⟩
    rintro μ ⟨P, hP, rfl⟩
    -- Outside the compact set, either the initial tail or one modulus test fails.
    have hcover : Kᶜ ⊆ {f | M < |f ⟨a, le_rfl, hab⟩|} ∪
        ⋃ n : ℕ, {f | ∃ u v : Icc a b, dist u v ≤ δ n ∧
          (2⁻¹ : ℝ) ^ n < dist (f u) (f v)} := by
      intro f hf
      simpa only [K, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le,
        not_forall, not_not, mem_union, mem_iUnion] using hf
    calc
      (P : Measure C(Icc a b, ℝ)) Kᶜ ≤ _ := measure_mono hcover
      _ ≤ _ := measure_union_le _ _
      _ ≤ q 0 + ∑' n : ℕ, q (n + 1) := add_le_add (hM P hP)
        ((measure_iUnion_le _).trans (tsum_le_tsum fun n => htail n P hP))
      _ = ∑' n : ℕ, q n :=
        (tsum_eq_zero_add' (CompleteLattice.summable (f := fun n => q (n + 1)))).symm
      _ ≤ ρ := hsum.le

end PathLaws
