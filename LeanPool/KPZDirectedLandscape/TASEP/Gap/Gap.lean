/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Gap.GapCarrier
public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Transfer2
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Gap.WindowLimit
import LeanPool.KPZDirectedLandscape.TASEP.Gap.MinorsBelow
import Mathlib.Probability.ConditionalProbability

/-!
# BFPS gap probabilities for finite TASEP

BFPS Theorem 2.1 and MQR (2.5)–(2.6), in the strict-threshold convention
of MQR. The coefficient argument includes time zero.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem bfps_gap_nonneg {N m : ℕ} (t : ℝ≥0) (y : Config N)
    (labels : Fin m ↪ Fin N) (a : Fin m → ℝ) :
    let K := fun u v : Fin m × ℤ => biorthogonalKernel t y (labels u.1, u.2) (labels v.1, v.2)
    ∃ h : Fredholm.IsAdmissible (gapMeasure a) K,
      (law t y).real {x | ∀ i, a i < (x.val (labels i) : ℝ)} =
        Fredholm.detOneSub (⟨K, h⟩ : Fredholm.Kernel ℝ (gapMeasure a)) := by
  obtain ⟨L, hL⟩ := (Set.finite_range fun j : Fin N => y.val j - (N : ℤ)).bddBelow
  have hfloor (j : Fin N) : L ≤ y.val j - (N : ℤ) := hL (Set.mem_range_self j)
  obtain ⟨h, hdet⟩ := fredholm_gap_eq_window t y labels a L hfloor
  exact ⟨h, (bfps_gap_window_det t y labels a L hfloor).trans hdet.symm⟩

open Classical in
theorem bfps_gap {N m : ℕ} (t : Set.Ioi (0 : ℝ)) (y : Config N)
    (labels : Fin m ↪ Fin N) (a : Fin m → ℝ) :
    let K := fun u v : Fin m × ℤ => biorthogonalKernel t.val y (labels u.1, u.2) (labels v.1, v.2)
    ∃ h : Fredholm.IsAdmissible (gapMeasure a) K,
      (law ⟨t.val, t.property.le⟩ y).real {x | ∀ i, a i < (x.val (labels i) : ℝ)} =
        Fredholm.detOneSub (⟨K, h⟩ : Fredholm.Kernel ℝ (gapMeasure a)) :=
  bfps_gap_nonneg ⟨t.val, t.property.le⟩ y labels a

end KPZDirectedLandscape.TASEP
