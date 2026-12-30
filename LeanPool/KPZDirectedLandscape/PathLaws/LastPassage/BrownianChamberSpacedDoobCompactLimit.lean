/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSpacedConditionedLimit

/-! # Compact spaced Doob paths -/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace PathLaws

/-- The actual spaced Doob path laws converge weakly to the restriction of the
zero entrance, by `tendsto_spaced_doob_test` and the bounded Lipschitz criterion. -/
theorem tendsto_spaced_doob_compact {n : ℕ} (s : ℝ≥0) (hs : 0 < s)
    (R : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (hR : ∀ᵐ X ∂(R : Measure (Fin n → C(ℝ≥0, ℝ))), ∀ i, X i 0 = 0)
    (hw : ∀ (a q : ℝ≥0) (ha : 0 < a), (R : Measure _).map
      (brownianChamberEntranceGlobalRestrict a q ha ∘ brownianChamberEntrancePositiveRestrict) =
        brownianChamberEntranceWindow n a q) :
    let P : {ε : ℝ // 0 < ε} → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) := fun ε =>
      (⟨brownianChamberDoobPathLaw s
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩,
        ⟨brownianChamberDoobPathLaw_mass s _⟩⟩ :
          ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))
    Tendsto P
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (R.map (brownianChamberGlobalRestrict s))) := by
  intro P
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨D, hD⟩ ⟨L, hf⟩
  -- Normalize an arbitrary bounded Lipschitz test to have norm at most one.
  let B := ‖f 0‖ + |D| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let g := fun X => f X / B
  have hg : LipschitzWith (L / ⟨B, hB.le⟩) g := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    change |f X / B - f Y / B| ≤ (L / B) * dist X Y
    rw [← sub_div, abs_div, abs_of_pos hB, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hf.dist_le_mul X Y) hB.le
  have hb X : ‖g X‖ ≤ 1 := by
    rw [show ‖g X‖ = ‖f X‖ / B by
      dsimp only [g]
      rw [norm_div, Real.norm_eq_abs B, abs_of_pos hB], div_le_one hB]
    calc
      ‖f X‖ ≤ ‖f X - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
      _ ≤ B := by
        have h := hD X 0
        rw [dist_eq_norm] at h
        dsimp [B]
        rw [Real.norm_eq_abs] at h
        linarith [le_abs_self D]
  -- Apply the accepted test convergence and restore the original scaling.
  have ht := (tendsto_spaced_doob_test s hs R hR hw g _ hg hb).2.2.const_mul B
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_brownianChamberGlobalRestrict s).aemeasurable
      hf.continuous.aestronglyMeasurable]
  simpa only [P, ProbabilityMeasure.coe_mk, g, integral_div, mul_div_cancel₀ _ hB.ne', mul_comm B]
    using ht
end PathLaws
