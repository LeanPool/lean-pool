/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.OneSidedKernel
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel

/-! The RECENTER cancellation identifies the packed kernel with the extended kernel. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem oneSidedPackedKernel_eq_mqr_of_inputs
    (h_mqrHeightIntegrand_eq_left_of_nonpos :
      ∀ {m : ℕ} (h : FiniteWedge) (_hh : ∀ y : h.sites, y.val ≤ 0) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (z : ℝ),
        mqrHeightIntegrand h r ξ u v z =
          hittingAiryKernel h true r (-ξ u.1) z u.2 * airyKernel r (ξ v.1) z v.2)
    {k m : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (hc : c ≤ h.time 0) (r : TASEP.Positive) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    oneSidedPackedKernel h c r ξ = mqrExtendedKernel (packedReflectionWedge h c) r ξ hξ := by
  have hs (y : (packedReflectionWedge h c).sites) : y.val ≤ 0 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
    rw [← hi]
    exact sub_nonpos.mpr (hc.trans (h.time_strictMono.monotone (Fin.zero_le i)))
  funext u v
  unfold oneSidedPackedKernel mqrExtendedKernel orderedHeat
  rw [show (fun z => mqrHeightIntegrand (packedReflectionWedge h c) r ξ u v z) = _ from
    funext (h_mqrHeightIntegrand_eq_left_of_nonpos _ hs r ξ u v)]
  simp only [hξ.lt_iff_lt]

end KPZDirectedLandscape.KPZFixedPoint
