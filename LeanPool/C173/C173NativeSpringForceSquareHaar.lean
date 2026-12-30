/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringExactBulkE6
public import LeanPool.C173.C173Call44NativeFubiniCandidate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Force Square Haar -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal
namespace C173.SpringBridge
open C173.Pathwise C173.Call40 C173.Call44

/-- Actual pair of horizon inclusions from the original force clock
preserves the full unnormalized real physical square measure. -/
theorem native_spring_force_square_Haar {H : ℝ≥0} :
    let ν := vertexTimeMeasure H .force
    MeasurePreserving
      (Prod.map (Subtype.val : Horizon (H : ℝ) → ℝ) Subtype.val)
      (ν.prod ν) (physicalSpringTimeSquare H) := by
  let ν := vertexTimeMeasure H .force
  let _ : IsFiniteMeasure ν := vertex_time_finite H .force
  have h : MeasurePreserving (Subtype.val : Horizon (H : ℝ) → ℝ) ν
      ((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))) :=
    ⟨measurable_subtypeVal, _root_.map_comap_subtypeVal measurableSet_Icc volume⟩
  change MeasurePreserving _ (ν.prod ν) _
  rw [physicalSpringTimeSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact h.prod h

/-- True pointwise readout on the same clock and the original physical
kernel. The power 16^4 is solely the unweighted bright lift, not a
clock normalization. -/
theorem native_spring_force_square_plain_kernel_readback
    {H : ℝ≥0} (y : Call34.BrightPath H) (α k : ℝ) :
    let ν := vertexTimeMeasure H .force
    let m (t : Horizon (H : ℝ)) := y t/16
    let R (t : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg t
    (∫ p : Horizon (H : ℝ) × Horizon (H : ℝ),
        m p.1 ^ 2 * m p.2 ^ 2 * C173.SpringProfile.twoTimeKernel α |(p.1 : ℝ)-(p.2 : ℝ)| k
          ∂(ν.prod ν)) =
      (1/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ, (y (R z.1)) ^ 2 * (y (R z.2)) ^ 2*
        C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂physicalSpringTimeSquare H) := by
  let ν := vertexTimeMeasure H .force
  let m (t : Horizon (H : ℝ)) := y t/16
  let R (t : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg t
  let F (z : ℝ × ℝ) := (y (R z.1)) ^ 2 * (y (R z.2)) ^ 2*
    C173.SpringProfile.twoTimeKernel α |z.1-z.2| k
  have em : MeasurableEmbedding (Subtype.val : Horizon (H : ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  have hm := native_spring_force_square_Haar (H := H)
  have h : (∫ p : Horizon (H : ℝ) × Horizon (H : ℝ),
      F (p.1, p.2) ∂(ν.prod ν)) = ∫ z, F z ∂physicalSpringTimeSquare H :=
    hm.integral_comp (em.prodMap em) F
  change (∫ p : Horizon (H : ℝ) × Horizon (H : ℝ),
      m p.1 ^ 2 * m p.2 ^ 2 * C173.SpringProfile.twoTimeKernel α |(p.1 : ℝ)-(p.2 : ℝ)| k
        ∂(ν.prod ν)) =
    (1/(16 : ℝ) ^ 4) * (∫ z, F z ∂physicalSpringTimeSquare H)
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  have e₁ : R p.1 = p.1 := projIcc_of_mem H.coe_nonneg p.1.property
  have e₂ : R p.2 = p.2 := projIcc_of_mem H.coe_nonneg p.2.property
  simp only [F, e₁, e₂, m]
  ring

end C173.SpringBridge
