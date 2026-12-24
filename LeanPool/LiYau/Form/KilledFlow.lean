/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartDomination

/-! # The killed semigroup, acting on ambient L² by zero extension -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable (o : IsOpen U) {s t : ℝ} {u v : Lp ℝ 2 μ}

/-- The part heat operator extended by zero to the ambient L² space. -/
def killed (h : D.IsDirichlet) (o : IsOpen U) (t : ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (subMeasure μ U) := cutL2 o.measurableSet
  L.adjoint.comp ((h.partHeat o t).comp L)

theorem killed_lift (ht : 0 < t) (v : Lp ℝ 2 μ) :
    ∃ a : D.partSpace U, D.j a.val = h.killed o t v ∧
      (D.part o.measurableSet).j a = h.partHeat o t (cutL2 o.measurableSet v) := by
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (subMeasure μ U) := cutL2 o.measurableSet
  let H := h.part_dirichlet o
  let a := H.heatLift (L v) t
  have j : L (D.j a.val) = h.partHeat o t (L v) := H.j_heatLift _ ht
  refine ⟨a,ext_inner_left ℝ fun w => ?_,j⟩
  change _ = inner ℝ w (L.adjoint (h.partHeat o t (L v)))
  rw [ContinuousLinearMap.adjoint_inner_right,← j]
  exact (cutL2_inner o.measurableSet w _ (part_zero a.property)).symm

theorem cut_killed (ht : 0 < t) (v : Lp ℝ 2 μ) :
    cutL2 o.measurableSet (h.killed o t v) = h.partHeat o t (cutL2 o.measurableSet v) := by
  obtain ⟨a,i,j⟩ := h.killed_lift o ht v
  rw [← i]
  exact j

theorem killed_zero (ht : 0 < t) (v : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, x ∉ U → h.killed o t v x = 0 := by
  obtain ⟨a,i,_⟩ := h.killed_lift o ht v
  rw [← i]
  exact part_zero a.property

theorem killed_add (hs : 0 < s) (ht : 0 < t) (v : Lp ℝ 2 μ) :
    h.killed o (s+t) v = h.killed o s (h.killed o t v) := by
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (subMeasure μ U) := cutL2 o.measurableSet
  apply congrArg L.adjoint
    (show h.partHeat o (s+t) (L v) = h.partHeat o s (cutL2 o.measurableSet (h.killed o t v)) by
      rw [h.cut_killed o ht,h.partHeat_add o hs.le ht.le])

theorem killed_symm (ht : 0 < t) (u v : Lp ℝ 2 μ) :
    inner ℝ (h.killed o t u) v = inner ℝ u (h.killed o t v) := by
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (subMeasure μ U) := cutL2 o.measurableSet
  change inner ℝ (L.adjoint (h.partHeat o t (L u))) v = inner ℝ u (L.adjoint (h.partHeat o t (L v)))
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  exact (h.part_dirichlet o).heat_symm ht.le _ _

theorem killed_continuous (v : Lp ℝ 2 μ) : Continuous (fun t => h.killed o t v) :=
  (cutL2 (μ := μ) o.measurableSet).adjoint.continuous.comp
    (h.partHeat_continuous o (cutL2 o.measurableSet v))

theorem killed_bounds (ht : 0 < t) (hv : ∀ᵐ x ∂μ, 0 ≤ v x) :
    ∀ᵐ x ∂μ, 0 ≤ h.killed o t v x ∧ h.killed o t v x ≤ h.heat t v x := by
  have e : ∀ᵐ x ∂subMeasure μ U, 0 ≤ cutL2 o.measurableSet v x := by
    filter_upwards [cutL2_ae o.measurableSet v,
      (ae_restrict_iff_subtype o.measurableSet).mp (ae_restrict_of_ae hv)] with x hx hy
    rwa [hx]
  have i : ∀ᵐ x ∂μ.restrict U, 0 ≤ h.killed o t v x ∧ h.killed o t v x ≤ h.heat t v x := by
    apply (ae_restrict_iff_subtype o.measurableSet).mpr
    have j := cutL2_ae o.measurableSet (h.killed o t v)
    rw [h.cut_killed o ht] at j
    filter_upwards [j,h.part_dominated o v hv ht.le,(h.part_dirichlet o).heat_nonneg ht.le _ e]
      with x hx hy hz
    rw [← hx]
    exact ⟨hz,hy⟩
  filter_upwards [(ae_restrict_iff' o.measurableSet).mp i,h.killed_zero o ht v,
    h.heat_nonneg ht.le _ hv] with x hx hy hz
  by_cases a : x ∈ U
  · exact hx a
  rw [hy a]
  exact ⟨le_rfl,hz⟩

end IsDirichlet
end
end LiYau.FormData
