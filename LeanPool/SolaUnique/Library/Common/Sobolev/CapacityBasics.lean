/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Capacity.Outer.Union
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Monotonicity and polar sets
-/

public section

namespace PLaplace

open Capacity

section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

/-- The whole-space capacity is monotone. -/
theorem capacity_mono {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {E F : Set (Fin n → ℝ)}
    (hEF : E ⊆ F) : capacity p E ≤ capacity p F := by
  refine le_iInf₂ fun w hw => ?_
  obtain ⟨G, hG, hFG, h⟩ := hw
  exact iInf₂_le w ⟨G, hG, hEF.trans hFG, h⟩

end

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Subsets of polar sets are polar. -/
theorem isPolar_mono {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {E F : Set (Fin n → ℝ)} (hEF : E ⊆ F)
    (hF : IsPolar p F) : IsPolar p E :=
  le_antisymm ((capacity_mono hEF).trans_eq hF) bot_le

/-- A subset of a polar set is polar. -/
theorem isPolar_of_subset {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {E F : Set (Fin n → ℝ)}
    (hF : IsPolar p F) (hEF : E ⊆ F) : IsPolar p E :=
  isPolar_mono hEF hF

end

section

open MeasureTheory Filter Topology

/-- A countable union of polar sets is polar. -/
theorem isPolar_iUnion {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {A : ℕ → Set (Fin n → ℝ)} (hA : ∀ j, IsPolar p (A j)) : IsPolar p (⋃ j, A j) := by
  change capacity p (⋃ j, A j) = 0
  refine le_antisymm ((Capacity.wholeCap_iUnion_le hp A).trans ?_) zero_le
  have h0 : ∀ j, capacity p (A j) = 0 := hA
  simp only [h0, tsum_zero, le_refl]

/-- The union of two polar sets is polar. -/
theorem isPolar_union {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {A B : Set (Fin n → ℝ)} (hA : IsPolar p A) (hB : IsPolar p B) : IsPolar p (A ∪ B) := by
  have hsub : A ∪ B ⊆ ⋃ j : ℕ, if j = 0 then A else B :=
    Set.union_subset (Set.subset_iUnion_of_subset 0 (by simp))
      (Set.subset_iUnion_of_subset 1 (by simp))
  exact isPolar_mono hsub (isPolar_iUnion hp fun j => by
    split_ifs
    exacts [hA, hB])

end

section

open MeasureTheory Filter Topology Set
variable {n : ℕ}

/-- The empty set has capacity zero. -/
theorem capacity_empty {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    capacity p (∅ : Set (Fin n → ℝ)) = 0 := by
  refine le_antisymm ((iInf₂_le (0 : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    ⟨∅, isOpen_empty, subset_rfl, by simp⟩).trans ?_) zero_le
  rw [norm_zero, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]

end

section

open MeasureTheory Filter Topology
open scoped ContDiff
variable {X : Type*} [MeasurableSpace X]

/-- The empty set is polar. -/
theorem isPolar_empty {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsPolar p (∅ : Set (Fin n → ℝ)) :=
  capacity_empty hp

end

section

open MeasureTheory Filter Topology Set
variable {n : ℕ}

/-- Finite subadditivity of the capacity for two sets. -/
theorem capacity_union_le {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (A B : Set (Fin n → ℝ)) :
    capacity p (A ∪ B) ≤ capacity p A + capacity p B := by
  let D : ℕ → Set (Fin n → ℝ) := fun j => if j = 0 then A else if j = 1 then B else ∅
  have hsub : A ∪ B ⊆ ⋃ j, D j := by
    rintro x (hx | hx)
    · exact mem_iUnion.2 ⟨0, by simpa [D] using hx⟩
    · exact mem_iUnion.2 ⟨1, by simpa [D] using hx⟩
  have hsum : ∑' j, capacity p (D j) = capacity p A + capacity p B := by
    rw [tsum_eq_sum (s := Finset.range 2) fun j hj => ?_]
    · simp [D, Finset.sum_range_succ]
    · have h0 : j ≠ 0 := by
        rintro rfl
        simp at hj
      have h1 : j ≠ 1 := by
        rintro rfl
        simp at hj
      simp [D, h0, h1, capacity_empty hp]
  calc capacity p (A ∪ B) ≤ capacity p (⋃ j, D j) := wholeCap_mono hp hsub
    _ ≤ ∑' j, capacity p (D j) := wholeCap_iUnion_le hp D
    _ = capacity p A + capacity p B := hsum

/-- Adding a polar set does not increase the capacity. -/
theorem capacity_union_polar_le {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (A : Set (Fin n → ℝ))
    {H : Set (Fin n → ℝ)} (hH : IsPolar p H) : capacity p (A ∪ H) ≤ capacity p A := by
  have h := capacity_union_le hp A H
  rwa [show capacity p H = 0 from hH, add_zero] at h

end

section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

/-- A continuous function is quasi continuous on every set. -/
theorem isQuasiContinuousOn_of_continuous {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (S : Set (Fin n → ℝ)) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    IsQuasiContinuousOn p S g := by
  intro ε hε
  refine ⟨∅, isOpen_empty, ?_, hg.continuousOn⟩
  rw [capacity_empty hp]
  exact ENNReal.ofReal_pos.2 hε

end

section

open MeasureTheory Filter Topology
open scoped ContDiff
open scoped NNReal

/-- A measure that vanishes on measurable polar sets gives full measure to any property with a
polar exceptional set. -/
theorem ae_of_isPolar_exception {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {S : Set (Fin n → ℝ)}
    {ρ : Measure S} (hρ : ∀ E : Set S, MeasurableSet E → IsPolar p (Subtype.val '' E) → ρ E = 0)
    {P₀ : S → Prop} (hq : IsPolar p (Subtype.val '' {x : S | ¬ P₀ x})) : ∀ᵐ x ∂ρ, P₀ x := by
  set F := Subtype.val '' {x : S | ¬ P₀ x} with hF
  have key : ∀ k : ℕ, ∃ O : Set (Fin n → ℝ), IsOpen O ∧ F ⊆ O ∧
      capacity p O < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hpos : capacity p F < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      have hq' : capacity p F = 0 := hq
      rw [hq']
      exact ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨w, hw⟩ := iInf_lt_iff.1 hpos
    obtain ⟨⟨G, hG, hFG, h⟩, hwlt⟩ := iInf_lt_iff.1 hw
    exact ⟨G, hG, hFG, lt_of_le_of_lt (iInf₂_le w ⟨G, hG, subset_rfl, h⟩) hwlt⟩
  choose O hO hFO hOc using key
  have hNm : MeasurableSet (⋂ k, O k) := MeasurableSet.iInter fun k => (hO k).measurableSet
  have hN : IsPolar p (⋂ k, O k) := by
    have hle : ∀ k : ℕ, capacity p (⋂ k, O k) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k =>
      ((capacity_mono (Set.iInter_subset _ k)).trans (hOc k).le)
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_antisymm (ge_of_tendsto' hlim hle) bot_le
  have hE : MeasurableSet (Subtype.val ⁻¹' (⋂ k, O k) : Set S) := measurable_subtype_coe hNm
  have hEp : IsPolar p (Subtype.val '' (Subtype.val ⁻¹' (⋂ k, O k) : Set S)) :=
    le_antisymm ((capacity_mono (Set.image_preimage_subset _ _)).trans hN.le) bot_le
  refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (hρ _ hE hEp))
  exact Set.mem_iInter.2 fun k => hFO k ⟨x, hx, rfl⟩

end

end PLaplace

end
