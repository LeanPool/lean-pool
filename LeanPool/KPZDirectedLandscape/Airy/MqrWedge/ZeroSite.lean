/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
At the zero wedge both half-lines hit precisely at time zero when the anchor height
is nonpositive. This reduces the three scattering terms in MQR (4.5) to one product.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- The order condition holds vacuously for a single observation. -/
theorem strictMono_zeroObservation : StrictMono (fun _ : Fin 1 => (0 : ℝ)) := by
  intro i j hij
  exact ((Subsingleton.elim i j).not_lt hij).elim

/-- The narrow wedge supported at zero with height zero. -/
def zeroWedge : FiniteWedge where
  sites := {0}
  nonempty := Finset.singleton_nonempty 0
  height := fun _ => 0

private theorem zeroWedge_site_eq_zero (i : zeroWedge.sites) : (i : ℝ) = 0 :=
  Finset.mem_singleton.mp i.property

private instance : Unique zeroWedge.sites where
  default := ⟨0, Finset.mem_singleton_self 0⟩
  uniq i := Subtype.ext (zeroWedge_site_eq_zero i)

private theorem zeroWedge_gridBrownian (i : zeroWedge.sites) (g : zeroWedge.sites → ℝ) :
    gridBrownian zeroWedge.sites g i = 0 := by
  simp [gridBrownian, zeroWedge_site_eq_zero i]

private theorem zeroWedge_sideDistance (left : Bool) (i : zeroWedge.sites) :
    sideDistance left i = 0 := by
  cases left <;> simp [sideDistance, zeroWedge_site_eq_zero i]

private theorem zeroWedge_hittingAiryIntegrand (left : Bool) (r : Ioi (0 : ℝ))
    (x z v : ℝ) (i : zeroWedge.sites) (g : zeroWedge.sites → ℝ) :
    hittingAiryIntegrand zeroWedge left r x z v i g =
      if z ≤ 0 then airyKernel r x z v else 0 := by
  have hheight (j : zeroWedge.sites) : zeroWedge.height j = 0 := rfl
  simp [hittingAiryIntegrand, zeroWedge_sideDistance, zeroWedge_gridBrownian, hheight]

private theorem zeroWedge_hittingAiryKernel (left : Bool) (r : Ioi (0 : ℝ)) (x z v : ℝ) :
    hittingAiryKernel zeroWedge left r x z v = if z ≤ 0 then airyKernel r x z v else 0 := by
  classical
  let : IsProbabilityMeasure (gridGaussian zeroWedge.sites) := by
    unfold gridGaussian
    infer_instance
  unfold hittingAiryKernel
  simp only [zeroWedge_hittingAiryIntegrand, Fintype.sum_unique, integral_const, probReal_univ,
    one_smul]

private theorem zeroWedge_heightIntegrand (r : Ioi (0 : ℝ)) (v w z : ℝ) :
    mqrHeightIntegrand zeroWedge r (fun _ : Fin 1 => 0) (0, v) (0, w) z =
      (Iic (0 : ℝ)).indicator (fun z => airyKernel r 0 z v * airyKernel r 0 z w) z := by
  by_cases hz : z ≤ 0 <;>
    simp [mqrHeightIntegrand, zeroWedge_hittingAiryKernel, Set.indicator, hz]

/-- The singleton extended kernel is the integral over anchor heights with a hit. -/
theorem mqrExtendedKernel_zeroWedge_eq_integral (r : Ioi (0 : ℝ)) (v w : ℝ) :
    mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0)
        strictMono_zeroObservation (0, v) (0, w) =
      ∫ z in Iic (0 : ℝ), airyKernel r 0 z v * airyKernel r 0 z w := by
  simp only [mqrExtendedKernel, orderedHeat, lt_irrefl, dite_false, sub_zero,
    zeroWedge_heightIntegrand, integral_indicator measurableSet_Iic]

end KPZDirectedLandscape.Airy

end
