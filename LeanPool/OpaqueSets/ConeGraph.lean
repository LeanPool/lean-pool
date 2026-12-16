/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.ConeBoundary
public import LeanPool.OpaqueSets.Infimum

/-! Hausdorff estimates for a cone graph using only Lipschitz distortion. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

/-- A Lipschitz map multiplies normalized Hausdorff k-measure by at most L^k.
The domain has Euclidean dimension k, so its normalized measure is volume. -/
theorem graph_measure_le {k d : ℕ} {f : Space k → Space d} {L : NNReal}
    (hf : LipschitzWith L f) (D : Set (Space k)) :
    hmeasure k (f '' D) ≤ (L : ℝ≥0∞) ^ k * volume D := by
  have hu := hf.hausdorffMeasure_image_le (d := (k : ℝ)) (by positivity) D
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume k]
  simp only [hmeasure, Measure.euclideanHausdorffMeasure_def, smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  rw [← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa only [ENNReal.rpow_natCast] using hu) bot_le

/-- A compact Lipschitz image is admissibly countably rectifiable, using the
one chart repeatedly. It has finite measure whenever its base does. -/
theorem rectifiable_graph {k d : ℕ} {f : Space k → Space d} {L : NNReal}
    (hf : LipschitzWith L f) {D : Set (Space k)} (hD : IsCompact D) :
    Rectifiable k (f '' D) := by
  refine ⟨(hD.image hf.continuous).measurableSet.nullMeasurableSet,
    (fun _ => D), (fun _ => f), (fun _ => ⟨L, hf.lipschitzOnWith⟩), ?_⟩
  rw [Set.iUnion_const, Set.sdiff_self, measure_empty]

/-- Parameterize the lateral surface of the cone above its horizontal base. -/
noncomputable def coneRoof {k : ℕ} (w : Fin k → ℝ) (H : ℝ) (x : Space k) : Space (k + 1) :=
  joinHeight x (H * (1 - ‖diagonalMap (fun i => (w i)⁻¹) x‖))

/-- The Euclidean distance on the graph yields a Lipschitz factor 1+(H/u)^2.
Keeping the squared slope is essential when the cone is flat. -/
theorem coneRoof_lipschitz {k : ℕ} (w : Fin k → ℝ) {H u : ℝ} (hH : 0 < H)
    (hu : 0 < u) (hw : ∀ i, u ≤ w i) :
    LipschitzWith ⟨1 + (H / u) ^ 2, by positivity⟩ (coneRoof w H) := by
  let inv := diagonalMap (fun i => (w i)⁻¹)
  have hInv : LipschitzWith ⟨1 / u, by positivity⟩ inv := by
    apply diagonalMap_lipschitz
    intro i
    rw [abs_of_pos (inv_pos.mpr (hu.trans_le (hw i))), ← one_div]
    exact one_div_le_one_div_of_le hu (hw i)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hnum : |‖inv x‖ - ‖inv y‖| ≤ (1 / u) * dist x y :=
    (abs_norm_sub_norm_le (inv x) (inv y)).trans
      (by
        rw [← dist_eq_norm]
        exact hInv.dist_le_mul x y)
  have hs : |H * (1-‖inv x‖) - H * (1-‖inv y‖)| ≤ (H / u) * dist x y := by
    rw [show H * (1-‖inv x‖) - H * (1-‖inv y‖) = -(H * (‖inv x‖-‖inv y‖)) by ring,
      abs_neg, abs_mul, abs_of_pos hH]
    calc
      _ ≤ H * ((1 / u) * dist x y) := mul_le_mul_of_nonneg_left hnum hH.le
      _ = _ := by ring
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hs2
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by positivity : 0 ≤ 1 + (H / u) ^ 2) dist_nonneg)).mp
  change dist (joinHeight x _) (joinHeight y _) ^ 2 ≤ ((1 + (H / u) ^ 2) * dist x y) ^ 2
  rw [joinHeight_dist_sq]
  change dist x y ^ 2 + (H * (1-‖inv x‖) - H * (1-‖inv y‖)) ^ 2 ≤ _
  nlinarith only [hs2, sq_nonneg ((H / u) * dist x y), sq_nonneg ((H / u) ^ 2 * dist x y)]

/-- The specified graph is precisely the lateral surface, as an actual point set. -/
theorem roof_image_eq_lateral {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (H : ℝ) (hH : 0 < H) :
    coneRoof w H '' (baseEquiv w hw '' closedBall 0 1) =
      stretchedConeMap w hw H hH '' unitConeLateral (Space k) := by
  ext v
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hn : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    refine ⟨(x, 1-‖x‖), ⟨sub_nonneg.mpr hn, by simp⟩, ?_⟩
    change joinHeight _ _ = joinHeight _ (H * (1-‖(baseEquiv w hw).symm (baseEquiv w hw x)‖))
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · rintro ⟨⟨x, z⟩, ⟨hz, he⟩, rfl⟩
    change ‖x‖ + z = 1 at he
    have hn : ‖x‖ ≤ 1 := by change 0 ≤ z at hz; linarith
    refine ⟨baseEquiv w hw x, ⟨x, by simpa [mem_closedBall] using hn, rfl⟩, ?_⟩
    change joinHeight _ (H * (1-‖(baseEquiv w hw).symm (baseEquiv w hw x)‖)) = joinHeight _ (H * z)
    rw [LinearEquiv.symm_apply_apply, show 1-‖x‖ = z by linarith]
    rfl

end OpaqueSets
