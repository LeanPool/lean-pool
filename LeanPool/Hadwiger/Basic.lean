/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Geometry.Volume.CoveringNumbers
public import LeanPool.Hadwiger.Statements

/-!
# Fractional illumination and homothetic covering

Basic consequences of the statement definitions and their connection to the
translative covering API in Lean Convex Geometry.
-/

open Set ConvexGeom
open scoped ENat ENNReal NNReal Pointwise

namespace Hadwiger

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homothetic covering number is the infimum of the translative covering numbers
at all proper positive scales. -/
theorem homotheticCoveringNumber_eq_iInf_translativeCoveringNumber (K : ConvexBody E) :
    homotheticCoveringNumber K =
      ⨅ r : Ioo (0 : ℝ) 1, translativeCoveringNumber (K : Set E) ((r : ℝ) • (K : Set E)) :=
  rfl

/-- A cover at any scale strictly between zero and one bounds the homothetic covering number. -/
theorem homotheticCoveringNumber_le (K : ConvexBody E) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    homotheticCoveringNumber K ≤ translativeCoveringNumber (K : Set E) (r • (K : Set E)) := by
  rw [homotheticCoveringNumber_eq_iInf_translativeCoveringNumber]
  exact iInf_le (fun s : Ioo (0 : ℝ) 1 =>
    translativeCoveringNumber (K : Set E) ((s : ℝ) • (K : Set E))) ⟨r, hr⟩

/-- The points illuminated by a fixed direction form an open set. -/
theorem isOpen_setOf_illuminates (K : ConvexBody E) (u : Metric.sphere (0 : E) 1) :
    IsOpen {x | Illuminates K u x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨t, ht, hx⟩
  have hcont : Continuous fun y : E => y + t • (u : E) :=
    continuous_id.add continuous_const
  have hopen := (isOpen_interior (s := (K : Set E))).preimage hcont
  exact Filter.mem_of_superset (hopen.mem_nhds hx) fun y hy => ⟨t, ht, hy⟩

/-- The weight of any finite fractional illumination bounds the infimum. -/
theorem fractionalIlluminationNumber_le {K : ConvexBody E}
    {S : Finset (Metric.sphere (0 : E) 1)} {w : Metric.sphere (0 : E) 1 → ℝ≥0}
    (h : IsFractionalIllumination K S w) :
    fractionalIlluminationNumber K ≤ ∑ u ∈ S, (w u : ℝ≥0∞) :=
  sInf_le ⟨S, w, h, rfl⟩

end

end Hadwiger
