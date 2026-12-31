/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicMeasurableExtension

/-! # Continuum dyadic core uniform continuity -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace PathLaws.DL

local notation "R[" m "]" => ((2 : ℝ) ^ (m + 1))
local notation "lo[" m "," j "]" => (ite (j = (3 : Fin 4)) (R[m])⁻¹ (-(R[m])))
private noncomputable def spatialApprox (m n : ℕ) (p : DyadicSpatialCore) : DyadicSpatialCore :=
  ((dyadicMeshFloor (m + 1 + n) p.1.1, dyadicMeshFloor (m + 1 + n) p.1.2), p.2)

private theorem spatialApprox_clock (m n : ℕ) (p : DyadicSpatialCore) :
    ((↑(spatialApprox m n p).1.1 : ℝ) ∈ Set.range (Subtype.val : DyadicClock → ℝ)) ∧
    ((↑(spatialApprox m n p).1.2 : ℝ) ∈ Set.range (Subtype.val : DyadicClock → ℝ)) := by
  constructor <;> refine ⟨⟨_, ?_⟩, rfl⟩
  · exact ⟨_, dyadicMeshFloor_mem_dyadic _ _⟩
  · exact ⟨_, dyadicMeshFloor_mem_dyadic _ _⟩

private theorem spatialApprox_mem (m n : ℕ) (p : DyadicSpatialCore)
    (hp : dyadicSpatialCorePoint p ∈ strictTimeDurationBox m) :
    dyadicSpatialCorePoint (spatialApprox m n p) ∈ strictTimeDurationBox m := by
  let v : strictTimeDurationBox m := ⟨dyadicSpatialCorePoint p, hp⟩
  -- The spatial floor preserves the original box bounds; time and duration are unchanged.
  have hx := dyadicMeshFloor_mem_bounds m n v 0
  have hy := dyadicMeshFloor_mem_bounds m n v 1
  change (∀ j, lo[m, j] ≤ (dyadicSpatialCorePoint (spatialApprox m n p)).val j) ∧
    (∀ j, (dyadicSpatialCorePoint (spatialApprox m n p)).val j ≤ R[m])
  have htlo := hp.1 2
  have hdlo := hp.1 3
  have hthi := hp.2 2
  have hdhi := hp.2 3
  constructor <;> intro j <;> fin_cases j <;>
    simp_all [v, dyadicSpatialCorePoint_val, spatialApprox]

private theorem spatialApprox_tendsto (m : ℕ) (p : DyadicSpatialCore) :
    Tendsto (fun n => dyadicSpatialCorePoint (spatialApprox m n p)) atTop
      (𝓝 (dyadicSpatialCorePoint p)) := by
  -- Refining the mesh preserves the interval and converges in both spatial coordinates.
  have hk : Tendsto (fun n : ℕ => m + 1 + n) atTop atTop := by
    simpa only [Nat.add_comm (m + 1)] using tendsto_add_atTop_nat (m + 1)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j <;> simp only [dyadicSpatialCorePoint_val, Fin.isValue,
    spatialApprox]
  · exact (tendsto_dyadicMeshFloor _).comp hk
  · exact (tendsto_dyadicMeshFloor _).comp hk
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

private theorem spatialApprox_eval_tendsto (m : ℕ) (p : DyadicSpatialCore)
    (f : DyadicLandscape) :
    Tendsto (fun n => f (spatialApprox m n p).2
      ((spatialApprox m n p).1.1, (spatialApprox m n p).1.2)) atTop
      (𝓝 (f p.2 (p.1.1, p.1.2))) := by
  -- Refining the mesh preserves the interval and converges in both spatial coordinates.
  have hk : Tendsto (fun n : ℕ => m + 1 + n) atTop atTop := by
    simpa only [Nat.add_comm (m + 1)] using tendsto_add_atTop_nat (m + 1)
  exact (f p.2).continuous.continuousAt.tendsto.comp
    (((tendsto_dyadicMeshFloor (p.1.1 : ℝ)).comp hk).prodMk_nhds
      ((tendsto_dyadicMeshFloor (p.1.2 : ℝ)).comp hk))

/-- DOV line 2735 asserts the extension constructed by
`exists_measurable_continuumDyadicExtension`. This omitted Lean step uses
fixed-sheet spatial approximation to transfer the uniform dyadic modulus `h`,
supplied upstream of this helper, to uniform continuity on the rational core. -/
theorem uniformContinuous_dyadicSpatialCoreBox_of_dyadic_modulus (f : DyadicLandscape)
    (h : ∀ m (ε : ℝ), 0 < ε → ∃ η > 0, ∀ p q : DyadicSpatialCore,
      dyadicSpatialCorePoint p ∈ strictTimeDurationBox (m + 1) →
      dyadicSpatialCorePoint q ∈ strictTimeDurationBox (m + 1) →
      (((↑p.1.1 : ℝ) ∈ Set.range (Subtype.val : DyadicClock → ℝ)) ∧
       ((↑p.1.2 : ℝ) ∈ Set.range (Subtype.val : DyadicClock → ℝ))) →
      (((↑q.1.1 : ℝ) ∈ Set.range (Subtype.val : DyadicClock → ℝ)) ∧
       ((↑q.1.2 : ℝ) ∈ Set.range (Subtype.val : DyadicClock → ℝ))) →
      dist (dyadicSpatialCorePoint p) (dyadicSpatialCorePoint q) < η →
      |f p.2 (p.1.1, p.1.2) - f q.2 (q.1.1, q.1.2)| ≤ ε) :
    ∀ m, UniformContinuous (fun v : dyadicSpatialCoreBox m => dyadicSpatialCoreBoxEval m v f) := by
  intro m
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  -- Choose one radius for all pairs, using half the desired error.
  obtain ⟨η, hη, hmod⟩ := h m (ε / 2) (half_pos hε)
  refine ⟨η / 2, half_pos hη, ?_⟩
  intro v w hvw
  obtain ⟨p, hp⟩ := v.property
  obtain ⟨q, hq⟩ := w.property
  have hpm : dyadicSpatialCorePoint p ∈ strictTimeDurationBox m := hp ▸ v.val.property
  have hqm : dyadicSpatialCorePoint q ∈ strictTimeDurationBox m := hq ▸ w.val.property
  have hv : (⟨⟨dyadicSpatialCorePoint p, hpm⟩, mem_range_self p⟩ :
      dyadicSpatialCoreBox m) = v := Subtype.ext (Subtype.ext hp)
  have hw : (⟨⟨dyadicSpatialCorePoint q, hqm⟩, mem_range_self q⟩ :
      dyadicSpatialCoreBox m) = w := Subtype.ext (Subtype.ext hq)
  have hpq : dist (dyadicSpatialCorePoint p) (dyadicSpatialCorePoint q) < η := by
    have : dist (dyadicSpatialCorePoint p) (dyadicSpatialCorePoint q) < η / 2 := by
      rw [← hv, ← hw] at hvw
      exact hvw
    linarith
  -- Fixed-interval spatial approximants converge in the duration chart.
  have hdist : Tendsto (fun n => dist (dyadicSpatialCorePoint (spatialApprox m n p))
      (dyadicSpatialCorePoint (spatialApprox m n q))) atTop
      (𝓝 (dist (dyadicSpatialCorePoint p) (dyadicSpatialCorePoint q))) :=
    (spatialApprox_tendsto m p).dist (spatialApprox_tendsto m q)
  have hevent := hdist.eventually (gt_mem_nhds hpq)
  -- Continuity of the two fixed sheets passes the closed bound to the limit.
  have hlim := (spatialApprox_eval_tendsto m p f).sub (spatialApprox_eval_tendsto m q f)
  have hbound : |f p.2 (p.1.1, p.1.2) - f q.2 (q.1.1, q.1.2)| ≤ ε / 2 := by
    apply le_of_tendsto hlim.abs
    filter_upwards [hevent] with n hn
    exact hmod _ _ (strictTimeDurationBox_mono (Nat.le_succ m) (spatialApprox_mem m n p hpm))
      (strictTimeDurationBox_mono (Nat.le_succ m) (spatialApprox_mem m n q hqm))
      (spatialApprox_clock m n p) (spatialApprox_clock m n q) hn
  rw [← hv, ← hw, dyadicSpatialCoreBoxEval_eq, dyadicSpatialCoreBoxEval_eq, Real.dist_eq]
  linarith

end PathLaws.DL
