/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.RankPairLinearPivot
public import LeanPool.C179Clock.C179Analytic.VerticalRankPivotCore
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Rank Pair Analytic Chart

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic

open Module Set

/-- An analytic map with a genuine linear pivot derivative at the
original point has an analytic chart inside its original open set.
Center invertibility, not invertibility on a supplied neighborhood,
is the hypothesis. -/
theorem analyticPivotChartOfLinearEquivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {x : E} {f : E → F}
    (hU : IsOpen U) (hx : x ∈ U) (hf : AnalyticOnNhd ℝ f U)
    (L₀ : E ≃ₗ[ℝ] F) (h₀ : ∀ v, fderiv ℝ f x v = L₀ v) :
    ∃ e : OpenPartialHomeomorph E F,
      (e : E → F) = f ∧ x ∈ e.source ∧ e.source ⊆ U ∧
      AnalyticOnNhd ℝ (e.symm : F → E) e.target := by
  let L := L₀.toContinuousLinearEquiv
  have hL : fderiv ℝ f x = (L : E →L[ℝ] F) := ContinuousLinearMap.ext h₀
  let S : Set (E →L[ℝ] F) :=
    Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hS : IsOpen S := ContinuousLinearEquiv.isOpen
  let V : Set E := U ∩ (fderiv ℝ f) ⁻¹' S
  have hV : IsOpen V :=
    (hf.fderiv_of_isOpen hU).continuousOn.isOpen_inter_preimage hU hS
  have hxV : x ∈ V := ⟨hx, ⟨L, hL.symm⟩⟩
  have hVU : V ⊆ U := inter_subset_left
  have hInv : ∀ y ∈ V, ∃ J : E ≃L[ℝ] F, fderiv ℝ f y = (J : E →L[ℝ] F) := by
    intro y hy
    obtain ⟨J, hJ⟩ := hy.2
    exact ⟨J, hJ.symm⟩
  obtain ⟨e, he, hxe, hse, hea⟩ := analyticPivotChart hV hxV (hf.mono hVU) hInv
  exact ⟨e, he, hxe, hse.trans hVU, hea⟩

section RankCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Equal-rank branch: make the actual projected-host/free pivot map
into an analytic chart. This does not yet assert that height is
constant along an entire free fiber. -/
theorem rankPairEqualAnalyticPivotChart
    {U : Set E} {x : E} {q : E → (Fin 3 → ℝ)} {t : E → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hq : AnalyticOnNhd ℝ q U)
    (hr :
      let Dq := (fderiv ℝ q x).toLinearMap
      let Dt := (fderiv ℝ t x).toLinearMap
      finrank ℝ (LinearMap.range (Dq.prod Dt)) = finrank ℝ (LinearMap.range Dq)) :
    let Dq := (fderiv ℝ q x).toLinearMap
    ∃ p : (Fin 3 → ℝ) →ₗ[ℝ] LinearMap.range Dq,
    ∃ R : E →ₗ[ℝ] LinearMap.ker Dq.rangeRestrict,
    ∃ e : OpenPartialHomeomorph E (LinearMap.range Dq × LinearMap.ker Dq.rangeRestrict),
      p.comp Dq = Dq.rangeRestrict ∧
      (e : E → LinearMap.range Dq × LinearMap.ker Dq.rangeRestrict) =
        (fun y => (p (q y), R y)) ∧
      x ∈ e.source ∧ e.source ⊆ U ∧
      AnalyticOnNhd ℝ (e.symm : LinearMap.range Dq × LinearMap.ker Dq.rangeRestrict → E)
        e.target := by
  let Dq := (fderiv ℝ q x).toLinearMap
  let Dt := (fderiv ℝ t x).toLinearMap
  obtain ⟨p, R, L, hp, hL, _⟩ := rankPairEqualPivot Dq Dt hr
  let P := p.toContinuousLinearMap
  let Rc := R.toContinuousLinearMap
  let f : E → LinearMap.range Dq × LinearMap.ker Dq.rangeRestrict :=
    fun y => (P (q y), Rc y)
  have hf : AnalyticOnNhd ℝ f U := by
    intro y hy
    exact ((P.analyticAt (q y)).comp (hq y hy)).prod (Rc.analyticAt y)
  have hdq : HasFDerivAt q (fderiv ℝ q x) x := (hq x hx).differentiableAt.hasFDerivAt
  have hP := (P.hasFDerivAt (x := q x)).comp x hdq
  have hDf : fderiv ℝ f x = (P.comp (fderiv ℝ q x)).prod Rc :=
    (hP.prodMk (Rc.hasFDerivAt (x := x))).fderiv
  have hdf : ∀ v, fderiv ℝ f x v = L v := by
    intro v
    exact (congrArg (fun J => J v) hDf).trans (hL v).symm
  obtain ⟨e, he, hxe, hse, hea⟩ := analyticPivotChartOfLinearEquivAt hU hx hf L hdf
  exact ⟨p, R, e, hp, he, hxe, hse, hea⟩

/-- Rank-increment branch: the actual height is literally the middle
coordinate of the analytic pivot chart. This does not yet fix all
three nonheight host coordinates along a free fiber. -/
theorem rankPairRiseAnalyticPivotChart
    {U : Set E} {x : E} {q : E → (Fin 3 → ℝ)} {t : E → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hq : AnalyticOnNhd ℝ q U) (ht : AnalyticOnNhd ℝ t U)
    (hr :
      let Dq := (fderiv ℝ q x).toLinearMap
      let Dt := (fderiv ℝ t x).toLinearMap
      finrank ℝ (LinearMap.range (Dq.prod Dt)) = finrank ℝ (LinearMap.range Dq) + 1) :
    let Dq := (fderiv ℝ q x).toLinearMap
    let Dt := (fderiv ℝ t x).toLinearMap
    let g := Dq.rangeRestrict.prod Dt
    ∃ p : (Fin 3 → ℝ) →ₗ[ℝ] LinearMap.range Dq,
    ∃ R : E →ₗ[ℝ] LinearMap.ker g,
    ∃ e : OpenPartialHomeomorph E (LinearMap.range Dq × (ℝ × LinearMap.ker g)),
      p.comp Dq = Dq.rangeRestrict ∧
      (e : E → LinearMap.range Dq × (ℝ × LinearMap.ker g)) =
        (fun y => (p (q y), (t y, R y))) ∧
      x ∈ e.source ∧ e.source ⊆ U ∧
      AnalyticOnNhd ℝ (e.symm : LinearMap.range Dq × (ℝ × LinearMap.ker g) → E) e.target := by
  let Dq := (fderiv ℝ q x).toLinearMap
  let Dt := (fderiv ℝ t x).toLinearMap
  let g := Dq.rangeRestrict.prod Dt
  obtain ⟨p, R, L, hp, hL⟩ := rankPairRisePivot Dq Dt hr
  let P := p.toContinuousLinearMap
  let Rc := R.toContinuousLinearMap
  let f : E → LinearMap.range Dq × (ℝ × LinearMap.ker g) :=
    fun y => (P (q y), (t y, Rc y))
  have hf : AnalyticOnNhd ℝ f U := by
    intro y hy
    exact ((P.analyticAt (q y)).comp (hq y hy)).prod ((ht y hy).prod (Rc.analyticAt y))
  have hdq : HasFDerivAt q (fderiv ℝ q x) x := (hq x hx).differentiableAt.hasFDerivAt
  have hdt : HasFDerivAt t (fderiv ℝ t x) x := (ht x hx).differentiableAt.hasFDerivAt
  have hP := (P.hasFDerivAt (x := q x)).comp x hdq
  have hDf : fderiv ℝ f x = (P.comp (fderiv ℝ q x)).prod ((fderiv ℝ t x).prod Rc) :=
    (hP.prodMk (hdt.prodMk (Rc.hasFDerivAt (x := x)))).fderiv
  have hdf : ∀ v, fderiv ℝ f x v = L v := by
    intro v
    exact (congrArg (fun J => J v) hDf).trans (hL v).symm
  obtain ⟨e, he, hxe, hse, hea⟩ := analyticPivotChartOfLinearEquivAt hU hx hf L hdf
  exact ⟨p, R, e, hp, he, hxe, hse, hea⟩

end RankCharts
end C179Analytic
