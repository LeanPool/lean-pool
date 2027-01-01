/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.CommonBackground
public import LeanPool.C19Bogoliubov.PhaseSpeed

/-! # A one-background upper obstruction from the exact occupied sound branch -/

@[expose] public section
namespace C19Landau

open C19Bogoliubov C19Jeans LeanDirac C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

/-- A speed above the slow acoustic speed produces a negative moving phase
rate on actual native modes of one fixed occupied background. This is an
upper obstruction, not a full-spectrum critical-speed equality. -/
theorem fixed_seed_superacoustic_witness :
    ∃ s : ℝ, s ∈ slowBand ∧
      ∀ v : ℝ, Real.sqrt (6*s) < v →
        ∀ᶠ n in atTop, ∃ u,
          LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
            seed (periodicSymbol n) (periodicRoot (64/1000) (65/1000) s n) u ∧
          measuredFrequency (periodicSymbol n)
            (periodicRoot (64/1000) (65/1000) s n) - v*pitch n < 0 := by
  obtain ⟨s,hs⟩ := slow_slope_exists
  refine ⟨s,hs.interior,?_⟩
  intro v hv
  have hlim := acoustic_phase_speed hs (by norm_num : (0:ℝ) < 64/1000)
  have hbelow := hlim.eventually (gt_mem_nhds hv)
  filter_upwards [periodic_root_exact hs,periodic_small_symbol,hbelow]
    with n hroot hk hspeed
  obtain ⟨u,hu⟩ := exact_sound (periodic_spatial_mode n)
    (axis_ripple_origin (n+3) 1) hk (Or.inl hroot.1) hroot.2
  refine ⟨u,hu,?_⟩
  have hp := pitch_pos n
  apply (sub_neg.mpr)
  exact (div_lt_iff₀ hp).mp hspeed

end
end C19Landau
