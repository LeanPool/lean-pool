/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NativeOrbitMean
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Combination

/-! # Cor3 Compact Haar Quadrature -/

public section
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology

namespace C181Broader

/-- Positive finite quadrature of a Bochner integral over a compact
probability space. Applied below in C(Sphere), its approximation is
one uniform approximation by genuine rotated supports, not a
direction-dependent family of finite lists. -/
theorem cor3_compact_probability_finite_quadrature
    {T E : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure T) [IsProbabilityMeasure μ]
    (f : T → E) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (ℝ × T), (∀ q ∈ L, 0 < q.1) ∧ (L.map Prod.fst).sum = 1 ∧
      ‖(L.map (fun q => q.1 • f q.2)).sum-(∫ t, f t ∂μ)‖ < ε := by
  classical
  have hI : Integrable f μ := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hc : (∫ t, f t ∂μ) ∈ closure (convexHull ℝ (range f)) :=
    ((convex_convexHull ℝ (range f)).closure).integral_mem isClosed_closure
      (Eventually.of_forall (fun x => subset_closure (subset_convexHull ℝ _ ⟨x, rfl⟩))) hI
  obtain ⟨V, hV, hD⟩ := Metric.mem_closure_iff.mp hc ε hε
  obtain ⟨I, hI', w, z, hn, hw, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hV
  let _ : Fintype I := hI'
  choose R hR using hz
  let F : Finset I := Finset.univ.filter (fun i => 0 < w i)
  let L : List (ℝ × T) := F.val.toList.map (fun i => (w i, R i))
  have hwZ {i : I} (hi : ¬0 < w i) : w i = 0 := le_antisymm (le_of_not_gt hi) (hn i)
  have h₁ : (L.map Prod.fst).sum = 1 := by
    change ((F.val.toList.map (fun i => (w i, R i))).map Prod.fst).sum = 1
    rw [List.map_map, Multiset.sum_map_toList]
    change (∑ i ∈ F, w i) = 1
    rw [← hw, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < w i
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, hwZ hi]
  have h₂ : (L.map (fun q => q.1 • f q.2)).sum = V := by
    change ((F.val.toList.map (fun i => (w i, R i))).map (fun q => q.1 • f q.2)).sum = V
    rw [List.map_map, Multiset.sum_map_toList]
    change (∑ i ∈ F, w i • f (R i)) = V
    rw [← he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [hR i]
    by_cases hi : 0 < w i
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, hwZ hi, zero_smul]
  refine ⟨L, ?_, h₁, ?_⟩
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi' : i ∈ F := Finset.mem_def.mpr (Multiset.mem_toList.mp hi)
    change 0 < w i
    exact (Finset.mem_filter.mp hi').2
  · rw [h₂, ← dist_eq_norm, dist_comm]
    exact hD

end C181Broader
