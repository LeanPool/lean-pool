/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowAuxPrimeMeanAuxBasic

/-! # Uniform raw and marked gauge mean estimates -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.WindowAuxPrimeMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem near_mono {δ ε : ℝ} (h : δ ≤ ε) (hg : NearFaceEndpoints δ g) : NearFaceEndpoints ε g := by
  rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.trans h, h2.trans h⟩
  · exact Or.inr ⟨h1.trans h, h2.trans h⟩

section Inputs
variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)

include hPF hp hMoment hAtom hμ

/-- The raw bound is uniform in the copy, label, translation and initial marked cut. -/
theorem raw_uniform :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, 0 < R ∧
      ∀ g : RoadGeometry f, NearFaceEndpoints δ g → ∃ N : ℕ+,
        ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (c : RoadCopy Λ) (i : ℤ) (j : ℕ),
        j ≤ 100 →
        ∫⁻ x, ENNReal.ofReal |copyForward π c x i j| ∂(worldLaw P π.U Λ) ≤
          ENNReal.ofReal (R * (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) := by
  obtain ⟨δ, hδ, hbox⟩ := windowInBox P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨B, hB, hbox⟩ := hbox 100
  obtain ⟨D, hD⟩ := metric_lowerDeficit_mean P F hPF p hp hMoment hAtom μ hμ B hB
  let D' := max D 0
  have hD' : 0 ≤ D' := le_max_right _ _
  refine ⟨δ, hδ, 100 + 2 * D', by positivity, ?_⟩
  intro g hg
  obtain ⟨N, hN⟩ := hbox B le_rfl g hg
  refine ⟨N, fun n hn π Λ c i j hj => ?_⟩
  let a := (n : ℝ) • copyNominal g n c i
  have hr : 0 ≤ (n : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hk : ∫⁻ ω, deficit μ n a B ω ∂P ≤ ENNReal.ofReal (D' * (n : ℝ) ^ (9 / 10 : ℝ)) :=
    (hD n n.pos a).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left D 0) hr))
  have hk' := deficit_world_bound (Λ := Λ) π a B _ hk
  have hb := hN n hn π c (copyNominal g n c i) i ((i : ℝ) + 100)
    (fun t ht => nominal_bound c i t ht)
  have hraw := raw_bound F hPF p hp hMoment hAtom hμ π c i j hj a B
    (D' * (n : ℝ) ^ (9 / 10 : ℝ)) (mul_nonneg hD' hr) hk' hb
  refine hraw.trans (ENNReal.ofReal_le_ofReal ?_)
  have hβ : 0 ≤ π.value := by
    have h := GridJourneyCondMeanAux.one_le_value hPF p hp hMoment hAtom hμ π
    linarith only [h]
  have h1 := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hD') hβ
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 100 by norm_num) hr
  nlinarith only [h1, h2]

omit hp hMoment hAtom hμ in
/-- Product integration makes the marked gauge measurable. -/
theorem measurable_gauge (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) :
    Measurable (fun x => markedGauge π c x i) := by
  have := worldLaw_isProbabilityMeasure P π.U Λ
  have hm := mergeWorld_measurePreserving P F hPF π.U (Λ := Λ) (gaugeWindow g n c i)
  have hΦ := measurable_forward π c i 100
  have h : Measurable (fun z : World π.U Λ × World π.U Λ =>
      copyForward π c (mergeWorld (gaugeWindow g n c i) z.1 z.2) i 100) := hΦ.comp hm.measurable
  have hc : Measurable (fun x => condMean P (gaugeWindow g n c i)
      (fun y => copyForward π c y i 100) x) := h.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.sub (hc.sub measurable_const)

omit hp hMoment hAtom hμ in
/-- The marked gauge costs its deterministic offset plus twice the raw forward mean. -/
theorem gauge_bound (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (A R T : ℝ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (ha : |anchorOffset π c.isB| ≤ A * T)
    (hr : ∫⁻ x, ENNReal.ofReal |copyForward π c x i 100| ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (R * T)) :
    ∫⁻ x, ENNReal.ofReal |markedGauge π c x i| ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal ((A + 2 * R) * T) := by
  have := worldLaw_isProbabilityMeasure P π.U Λ
  have hL := centeredCond_L1 P F hPF π.U (gaugeWindow g n c i)
    (fun y => copyForward π c y i 100) (measurable_forward π c i 100)
  calc ∫⁻ x, ENNReal.ofReal |markedGauge π c x i| ∂(worldLaw P π.U Λ)
      ≤ ∫⁻ x, (ENNReal.ofReal |anchorOffset π c.isB| +
          ENNReal.ofReal |centeredCond P (gaugeWindow g n c i)
            (fun y => copyForward π c y i 100) x|) ∂(worldLaw P π.U Λ) := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
    _ = ENNReal.ofReal |anchorOffset π c.isB| +
        ∫⁻ x, ENNReal.ofReal |centeredCond P (gaugeWindow g n c i)
          (fun y => copyForward π c y i 100) x| ∂(worldLaw P π.U Λ) := by
      rw [lintegral_add_left measurable_const]; simp
    _ ≤ ENNReal.ofReal (A * T) + 2 * ENNReal.ofReal (R * T) :=
      add_le_add (ENNReal.ofReal_le_ofReal ha) (hL.trans (mul_le_mul_of_nonneg_left hr (by
        norm_num)))
    _ = ENNReal.ofReal ((A + 2 * R) * T) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (mul_nonneg hA hT) (by positivity)]
      congr 1
      ring

end Inputs
end AhlbergHoffman.Strict.Improvement.WindowAuxPrimeMeanAux
