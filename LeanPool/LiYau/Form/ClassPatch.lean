/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import LeanPool.LiYau.Form.ClassicalOn
public import LeanPool.LiYau.Form.PatchSmooth

/-! # Restricting local regular solutions to compact time windows -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {a b t ε : ℝ} {U : Set X} {u : Lp ℝ 2 μ} {f : ℝ → F}
  {I : Set ℝ} {v vt : ℝ → X → ℝ}

omit [CompleteSpace F] in
theorem CaloricPath.patch [OpensMeasurableSpace X] (q : D.CaloricPath I U v f) (hi : IsOpen I)
  (o : IsOpen U)
    (j : Icc a b ⊆ I) (n : ∀ t ∈ Icc a b, ∀ x ∈ U, 0 ≤ v t x) :
    ∃ g, D.SmoothPatch (Icc a b) U g ∧ ∀ t ∈ Icc a b, D.Matches U (g t) (v t) := by
  obtain ⟨V,hv,i,k,_⟩ := exists_open_between_and_isCompact_closure isCompact_Icc hi j
  obtain ⟨W,hw,l,r,_⟩ := exists_open_between_and_isCompact_closure isCompact_Icc hv i
  obtain ⟨φ,c,_,s,e⟩ := exists_contDiff_support_eq_eq_one_iff (n:=1) hv isClosed_closure r
  let g := fun t => φ t • f t
  have E (t : ℝ) (ht : t ∈ Icc a b) : g =ᶠ[𝓝 t] f := by
    filter_upwards [hw.eventually_mem (l ht)] with y hy
    simp [g,(e y).mp (subset_closure hy)]
  have M (t : ℝ) (ht : t ∈ Icc a b) : D.Matches U (g t) (v t) := by
    rw [(E t ht).eq_of_nhds]
    exact q.matches_on t (j ht)
  refine ⟨g,⟨?_,?_⟩,M⟩
  · intro t
    by_cases h : t ∈ I
    · exact (c.differentiable (by simp) t).smul (q.diff hi h).differentiableAt
    have H : g =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem (mt (@k t) h)] with y hy
      have z : y ∉ Function.support φ := by rw [s];exact fun h => hy (subset_closure h)
      simp [g,Function.notMem_support.mp z]
    exact (differentiableAt_const _).congr_of_eventuallyEq H
  intro t ht
  constructor
  · filter_upwards [(ae_restrict_iff' o.measurableSet).mp (M t ht)] with x hx hxo
    rw [hx hxo]
    exact n t ht x hxo
  intro w hw'
  rw [(E t ht).deriv_eq,(E t ht).eq_of_nhds]
  exact q.equation t (j ht) w hw'

end
end LiYau.FormData
