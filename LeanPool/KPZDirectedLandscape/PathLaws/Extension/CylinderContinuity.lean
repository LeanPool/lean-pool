/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import LeanPool.KPZDirectedLandscape.PathLaws.Extension.CompactCylinders
public import LeanPool.KPZDirectedLandscape.PathLaws.Extension.CylinderApproximation

/-!
# Continuity of projective content on decreasing cylinders

The compact-cylinder proof of Tao, Notes 2, Theorem 10, using the compact
approximation route of Section 2.4 of his measure theory text.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

universe u v

namespace PathLaws

/-- Tao Notes 2, Theorem 10: projective content is continuous at the empty set
on decreasing measurable cylinders. -/
theorem tendsto_projectiveFamilyContent_zero :
    ∀ {ι : Type u} {α : ι → Type v} [∀ i, MeasurableSpace (α i)]
      [∀ i, StandardBorelSpace (α i)]
      {P : ∀ F : Finset ι, Measure (∀ i : F, α i)} [∀ F, IsProbabilityMeasure (P F)]
      (hP : IsProjectiveMeasureFamily P) (E : ℕ → Set (∀ i, α i)),
      (∀ n, E n ∈ measurableCylinders α) → Antitone E → (⋂ n, E n) = ∅ →
        Tendsto (fun n => projectiveFamilyContent hP (E n)) atTop (𝓝 0) := by
  intro ι α _ _ P _ hP E hE h_anti h_empty
  classical
  -- Install compatible Polish topologies, keeping the given measurable spaces.
  let (i : ι) : TopologicalSpace (α i) :=
    (StandardBorelSpace.polish (α := α i)).choose
  let (i : ι) : BorelSpace (α i) :=
    (StandardBorelSpace.polish (α := α i)).choose_spec.1
  let (i : ι) : PolishSpace (α i) :=
    (StandardBorelSpace.polish (α := α i)).choose_spec.2
  have (i : ι) : Nonempty (α i) :=
    (nonempty_of_isProbabilityMeasure (P {i})).map
      (fun x => x ⟨i, Finset.mem_singleton_self i⟩)
  have h_content_anti : Antitone (fun n => projectiveFamilyContent hP (E n)) :=
    fun m n hmn => projectiveFamilyContent_mono hP (hE n) (hE m) (h_anti hmn)
  apply (ENNReal.tendsto_atTop_zero_iff_lt_of_antitone h_content_anti).2
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact ⟨0, (projectiveFamilyContent_ne_top hP).lt_top.trans_eq hε_top.symm⟩
  -- If every content is at least ε, approximate with a summable error budget.
  by_contra! h_lower
  have h_error_pos (n : ℕ) : 0 < ε / (2 : ℝ≥0∞) ^ (n + 2) :=
    ENNReal.div_pos_iff.mpr ⟨hε.ne', by finiteness⟩
  choose F K hK hKE h_error_cyl h_error using
    fun n => PathLaws.exists_compact_cylinder_content_approx hP (hE n)
      (ε / (2 : ℝ≥0∞) ^ (n + 2)) (h_error_pos n)
  have h_error_sum : (∑' n : ℕ, ε / (2 : ℝ≥0∞) ^ (n + 2)) = ε / 2 := by
    simp_rw [div_eq_mul_inv, ENNReal.inv_pow, pow_add, ← mul_assoc]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    rw [mul_assoc ε 2, pow_two, ← mul_assoc 2,
      ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
      one_mul]
  have h_half_lt : ε / 2 < ε := ENNReal.half_lt_self hε.ne' hε_top
  -- An empty finite compact intersection would cover E N by the small errors.
  have h_finite (N : ℕ) : (⋂ n ≤ N, cylinder (F n) (K n)).Nonempty := by
    by_contra hN
    have h_cover : E N ⊆ ⋃ n ≤ N, E n \ cylinder (F n) (K n) := by
      intro x hx
      have hx_missing : ∃ n, ∃ (_ : n ≤ N), x ∉ cylinder (F n) (K n) := by
        by_contra! hx_all
        exact hN ⟨x, mem_iInter.mpr fun n => mem_iInter.mpr (hx_all n)⟩
      obtain ⟨n, hn, hxn⟩ := hx_missing
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, h_anti hn hx, hxn⟩⟩
    have h_union_cyl : (⋃ n ≤ N, E n \ cylinder (F n) (K n)) ∈
        measurableCylinders α :=
      isSetRing_measurableCylinders.iUnion_le_mem h_error_cyl N
    have h_small : projectiveFamilyContent hP (E N) < ε := calc
      _ ≤ projectiveFamilyContent hP (⋃ n ≤ N, E n \ cylinder (F n) (K n)) :=
        projectiveFamilyContent_mono hP (hE N) h_union_cyl h_cover
      _ ≤ ∑ n ∈ Finset.range (N + 1),
          projectiveFamilyContent hP (E n \ cylinder (F n) (K n)) :=
        projectiveFamilyContent_iUnion_le hP h_error_cyl N
      _ ≤ ∑ n ∈ Finset.range (N + 1), ε / (2 : ℝ≥0∞) ^ (n + 2) :=
        Finset.sum_le_sum fun n _ => (h_error n).le
      _ ≤ ∑' n : ℕ, ε / (2 : ℝ≥0∞) ^ (n + 2) := sum_le_tsum _
      _ = ε / 2 := h_error_sum
      _ < ε := h_half_lt
    exact (h_lower N).not_gt h_small
  -- Compact-cylinder consistency gives a point in the allegedly empty intersection.
  obtain ⟨x, hx⟩ := PathLaws.nonempty_iInter_compact_cylinders F K hK h_finite
  have hxE : x ∈ ⋂ n, E n :=
    mem_iInter.mpr fun n => hKE n (mem_iInter.mp hx n)
  rw [h_empty] at hxE
  exact notMem_empty x hxE

end PathLaws
