/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Discrete.Kernel
public import LeanPool.KPZDirectedLandscape.TASEP.Gap.GapCarrier
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Discrete.HitProduct2
import LeanPool.KPZDirectedLandscape.TASEP.Gap.Gap
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass

/-! MQR Theorem 2.6 for finitely many particles, with strict thresholds
and with the time-zero determinant included. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem mqr_discrete_gap {N m : ℕ} (t : ℝ≥0) (y : Config N)
    (labels : Fin m ↪ Fin N) (a : Fin m → ℝ) :
    let K := fun u v : Fin m × ℤ => hittingKernel t y (labels u.1, u.2) (labels v.1, v.2)
    ∃ h : Fredholm.IsAdmissible (gapMeasure a) K,
      (law t y).real {x | ∀ i, a i < (x.val (labels i) : ℝ)} =
        Fredholm.detOneSub (⟨K, h⟩ : Fredholm.Kernel ℝ (gapMeasure a)) := by
  intro K
  let B := fun u v : Fin m × ℤ => biorthogonalKernel t y (labels u.1, u.2) (labels v.1, v.2)
  have heq : B = K := by simp only [B, K, biorthogonal_kernel_eq_hitting t y]
  obtain ⟨hB, hdet⟩ := bfps_gap_nonneg t y labels a
  change Fredholm.IsAdmissible (gapMeasure a) B at hB
  have hK : Fredholm.IsAdmissible (gapMeasure a) K := heq ▸ hB
  refine ⟨hK, hdet.trans ?_⟩
  exact congrArg Fredholm.detOneSub (Subtype.ext heq)

open Classical in
theorem mqr_discrete_gap_zero {N m : ℕ} (y : Config N) (labels : Fin m ↪ Fin N)
    (a : Fin m → ℝ) :
    let K := fun u v : Fin m × ℤ => hittingKernel 0 y (labels u.1, u.2) (labels v.1, v.2)
    ∃ h : Fredholm.IsAdmissible (gapMeasure a) K,
      (if ∀ i, a i < (y.val (labels i) : ℝ) then 1 else 0) =
        Fredholm.detOneSub (⟨K, h⟩ : Fredholm.Kernel ℝ (gapMeasure a)) := by
  obtain ⟨h, hd⟩ := mqr_discrete_gap 0 y labels a
  refine ⟨h, ?_⟩
  rw [law_zero, measureReal_def, Measure.dirac_apply' _ (Set.to_countable _).measurableSet] at hd
  by_cases hy : ∀ i, a i < (y.val (labels i) : ℝ) <;> simpa [hy] using hd

end KPZDirectedLandscape.TASEP
