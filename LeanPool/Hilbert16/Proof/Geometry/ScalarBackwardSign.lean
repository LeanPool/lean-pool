/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.Order.IntermediateValue

/-! # Signs of scalar solutions in backward time -/

@[expose] public section

noncomputable section
open Set

namespace Hilbert16.SeparatrixGap

/-- A scalar linear equation with a continuous coefficient cannot cross zero in finite
backward time. Source: the scalar axis equation in the corrected saddle-chart route,
PROOF_ROUTE Section 2 item 4. If the solution vanished at a negative time, boundedness
of the coefficient on the compact interval to zero and Grönwall would force its value
at zero to vanish. The intermediate value theorem then preserves its positive sign. -/
theorem scalarBackwardSign (v b : ℝ → ℝ) (hb : ContinuousOn b (Iic 0))
    (hv : ∀ t ≤ 0, HasDerivAt v (v t * b t) t) (hzero : 0 < v 0) :
    ∀ t ≤ 0, 0 < v t := by
  have hcont : ContinuousOn v (Iic 0) := fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt
  have hne (t : ℝ) (ht : t ≤ 0) : v t ≠ 0 := by
    intro hz
    have hsub : Icc t 0 ⊆ Iic (0 : ℝ) := fun _ hx ↦ hx.2
    obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image ((hb.mono hsub).norm)
    have hvanish := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (hcont.mono hsub) (fun s (hs : s ∈ Ico t 0) ↦ (hv s hs.2.le).hasDerivWithinAt) hz
      (K := K) (by
        intro s hs
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ ⟨hs.1, hs.2.le⟩))
          (norm_nonneg _))
    exact (ne_of_gt hzero) (hvanish 0 ⟨ht, le_rfl⟩)
  intro t ht
  by_contra hn
  obtain ⟨s, hs, hvs⟩ := (isPreconnected_Iic (a := (0 : ℝ))).intermediate_value
    ht self_mem_Iic hcont ⟨le_of_not_gt hn, hzero.le⟩
  exact hne s hs hvs

end Hilbert16.SeparatrixGap
