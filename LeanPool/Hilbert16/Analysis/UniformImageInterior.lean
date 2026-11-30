/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Uniform stability of a compact image inside an open set
Source: G11_FiniteC1Composition, steps 3 and 8, expanding source §2.4, lines 269–280.
-/

@[expose] public section

namespace Hilbert16
open Set Filter
/-- A uniformly converging family eventually maps a compact source into any open
set containing the limiting image. Source: G11_FiniteC1Composition, steps 3 and 8.
The limiting image is compact by continuity. Choose a positive thickening contained
in the open target and apply uniform convergence with that radius. Each perturbed
value is within that radius of its limiting value, hence belongs to the target.
-/
theorem uniform_image_interior {ι : Type*} {l : Filter ι} {I U : Set ℝ}
    {f : ℝ → ℝ} {fParam : ι → ℝ → ℝ}
    (hI : IsCompact I) (hf : ContinuousOn f I) (hU : IsOpen U)
    (hmap : MapsTo f I U) (hconv : TendstoUniformlyOn fParam f l I) :
    ∀ᶠ i in l, MapsTo (fParam i) I U := by
  obtain ⟨δ, hδ, hsub⟩ := (hI.image_of_continuousOn hf).exists_thickening_subset_open
    hU hmap.image_subset
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv δ hδ] with i hi x hx
  apply hsub
  exact Metric.mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx,
    (dist_comm _ _).trans_lt (hi x hx)⟩
end Hilbert16
