/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTrackingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTrackingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeInterpolationAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-!
# Transfer of a copy's forward excess to the prepared input (helpers for `markedGauge_mean`)

The walk of a copy is the lattice translate of the output of its rule on the prepared and shifted
input
`preparedInput π c x`, which has the input law `P ⊗ Π U.law` (`prepare_law`, and the shift
invariance of the
input law). By tracking, every edge occurrence of the walk lies in the strip, so the physical
weights `x.1` read by the
forward excess are the prepared weights. Hence, almost surely, the forward excess of the copy is the
forward excess
`refForward` of the rule on its input (`copyForward_ae_eq`), and tracking at the input level
(`ae_tracking_copyRule`) is the form used to bound it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.MarkedGaugeMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The rule of a copy, as a function of its input. -/
noncomputable def copyRule (π : RoadPair P g n) (c : RoadCopy Λ) :
    Config × (π.U.Index → π.U.Sample) → ParametrizedWalk :=
  cond c.isB π.roadB.rule π.roadA.rule

/-- The input read by the rule of a copy in a world: the prepared configuration and the label's
private array, both
shifted by the lattice translation of the copy. -/
noncomputable def preparedInput (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) :
    Config × (π.U.Index → π.U.Sample) :=
  (mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2 ∘
      ⇑(Bridge.edgeShift c.shift),
    (x.2 c.label).1 ∘ ⇑(π.U.shift c.shift))

/-- The forward excess of the rule of a copy on its input, from the first cut of level `i` to the
one of level
`i + j`. -/
noncomputable def refForward (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ)
    (q : Config × (π.U.Index → π.U.Sample)) : ℝ :=
  forwardExcess f.h n q.1 (copyRule π c q) (cutParameter (copyRule π c q) i)
    (cutParameter (copyRule π c q) (i + j))

theorem copyWalk_eq (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) :
    copyWalk π c x = translateWalk (copyRule π c (preparedInput π c x)) c.shift := rfl

/-- The prepared input of a copy has the input law of an unprepared rule. -/
theorem measurePreserving_preparedInput
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (c : RoadCopy Λ) :
    letI := worldMeasurableSpace π.U Λ
    letI := π.U.sampleMeasurable
    MeasurePreserving (preparedInput π c) (worldLaw P π.U Λ)
      (P.prod (Measure.infinitePi π.U.law)) := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  exact (measurePreserving_shiftInput hPF π.U c.shift).comp
    (prepare_law P F hPF p hp hMoment hAtom μ hμ f g n π c)

/-- The tracking clause of the rule of a copy, for almost every input. -/
theorem ae_tracking_copyRule (π : RoadPair P g n) (c : RoadCopy Λ) :
    letI := π.U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi π.U.law)), ∀ u : ℝ,
      ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyRule π c q) u -
        (copyRule π c q).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000 := by
  let := π.U.sampleMeasurable
  unfold copyRule
  cases hb : c.isB
  · simpa [copyDirection, hb] using π.roadA.tracking
  · simpa [copyDirection, hb] using π.roadB.tracking

/-- Almost surely every edge occurrence of the walk of a copy lies in its strip. -/
theorem ae_mem_stripEdges
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (c : RoadCopy Λ) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ k : ℤ,
      (⟨s((copyWalk π c x).val.1 k, (copyWalk π c x).val.1 (k + 1)),
          (copyWalk π c x).property.1 k⟩ : Edge) ∈
        stripEdges g n (copyDirection g c) c.shift := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  have hmp := measurePreserving_preparedInput F hPF p hp hMoment hAtom hμ π c
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_tracking_copyRule π c)] with x hx k
  have hk := hx ((k : ℝ) + 1 / 2)
  rw [walkPoint_intCast_add_half] at hk
  exact mem_stripEdges_of_tracking g n (copyDirection g c) c.shift _ _ _ rfl _ hk

/-- The forward excess only reads the weights of the edges of the walk. -/
theorem forwardExcess_congr_edges (h : Plane →L[ℝ] ℝ) (n : ℕ+) {ω₁ ω₂ : Config} (p :
ParametrizedWalk)
    (hω : ∀ k : ℤ, ω₁ ⟨s(p.val.1 k, p.val.1 (k + 1)),
        p.property.1 k⟩ = ω₂ ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1
    k⟩)
    (a b : ℝ) : forwardExcess h n ω₁ p a b = forwardExcess h n ω₂ p a b := by
  unfold forwardExcess fractionalOccurrenceCost
  simp only [hω]

/-- The forward excess of a translated walk is the forward excess of the walk in the translated
environment.
-/
theorem forwardExcess_translateWalk_eq (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (R :
ParametrizedWalk)
    (z : ℤ × ℤ) (a b : ℝ) :
    forwardExcess h n ω (translateWalk R z) a b =
      forwardExcess h n (ω ∘ ⇑(Bridge.edgeShift z)) R a b := by
  have hw : walkPoint (translateWalk R z) b - walkPoint (translateWalk R z) a =
      walkPoint R b - walkPoint R a := by
    rw [walkPoint_translateWalk, walkPoint_translateWalk]
    abel
  unfold forwardExcess fractionalOccurrenceCost
  rw [hw]
  congr 1

/-- Almost surely the forward excess of a copy is that of its rule on its input. -/
theorem copyForward_ae_eq
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), copyForward π c x i j = refForward π c i j (preparedInput π c x) := by
  let := worldMeasurableSpace π.U Λ
  filter_upwards [ae_mem_stripEdges F hPF p hp hMoment hAtom hμ π c] with x hx
  unfold copyForward copyCut refForward
  rw [copyWalk_eq]
  refine (forwardExcess_congr_edges f.h n
    (translateWalk (copyRule π c (preparedInput π c x)) c.shift)
    (ω₂ := mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2)
    (fun k => (mixConfig_of_mem (hx k) _ _).symm) _ _).trans ?_
  rw [forwardExcess_translateWalk_eq]
  rfl


theorem fractionalOccurrenceCost_nonneg (ω : Config) (p : ParametrizedWalk) (a b : ℝ) :
    0 ≤ fractionalOccurrenceCost ω p a b := by
  unfold fractionalOccurrenceCost
  exact Finset.sum_nonneg fun k _ => mul_nonneg (le_max_left _ _) (NNReal.coe_nonneg _)

/-- The raw cost between the first cuts of levels `i` and `i + j` is the sum of the `j` period
costs.
-/
theorem fractionalOccurrenceCost_cuts (ω : Config) (R : ParametrizedWalk) (i : ℤ) (j : ℕ) :
    fractionalOccurrenceCost ω R (cutParameter R i) (cutParameter R (i + j)) =
      ∑ m ∈ Finset.range j, roadPeriodCost ω R (i + m) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty]
    have := GaugeInterpolationAux.fractionalOccurrenceCost_add ω R
      (le_refl (cutParameter R (i : ℝ))) (le_refl (cutParameter R (i : ℝ)))
    linarith only [this]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hmono := Roads.monotone_cutParameter R
    have h0 : cutParameter R (i : ℝ) ≤ cutParameter R ((i : ℝ) + j) :=
      hmono (by linarith only [Nat.cast_nonneg (α := ℝ) j])
    have h1 : cutParameter R ((i : ℝ) + j) ≤ cutParameter R ((i : ℝ) + ((j + 1 : ℕ) : ℝ)) :=
      hmono (by push_cast; linarith only)
    rw [← GaugeInterpolationAux.fractionalOccurrenceCost_add ω R h0 h1]
    congr 1
    have e1 : ((i + (j : ℤ) : ℤ) : ℝ) = (i : ℝ) + j := by push_cast; ring
    have e2 : (i : ℝ) + ((j + 1 : ℕ) : ℝ) = (i : ℝ) + j + 1 := by push_cast; ring
    rw [e2]
    unfold roadPeriodCost
    simp only [e1]
    rfl

/-- On the first cuts of two levels the displacement of a tracked walk is controlled, up to the
nominal one.
-/
theorem abs_apply_displacement_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (d : Plane) (r : ℝ) (R : ParametrizedWalk)
    (hR : ∀ u : ℝ, ‖frame ((1 / (n : ℝ)) • walkPoint R u - R.val.2 u • d)‖ ≤ r) (a b : ℝ) :
    |h (walkPoint R (cutParameter R b) - walkPoint R (cutParameter R a))| ≤
      (n : ℝ) * ‖h.comp (frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (2 * r + |b - a| * ‖frame d‖) :=
      by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hb := hR (cutParameter R b)
  have ha := hR (cutParameter R a)
  rw [Roads.clock_cutParameter] at hb ha
  set wb := walkPoint R (cutParameter R b)
  set wa := walkPoint R (cutParameter R a)
  have hv : frame ((1 / (n : ℝ)) • (wb - wa)) =
      frame ((1 / (n : ℝ)) • wb - b • d) - frame ((1 / (n : ℝ)) • wa - a • d) + (b - a) • frame d :=
      by
    simp only [map_sub, map_smul, smul_sub, sub_smul]
    abel
  have hvn : ‖frame ((1 / (n : ℝ)) • (wb - wa))‖ ≤ 2 * r + |b - a| * ‖frame d‖ := by
    rw [hv]
    calc ‖frame ((1 / (n : ℝ)) • wb - b • d) - frame ((1 / (n : ℝ)) • wa - a • d) +
          (b - a) • frame d‖
        ≤ ‖frame ((1 / (n : ℝ)) • wb - b • d) - frame ((1 / (n : ℝ)) • wa - a • d)‖ +
          ‖(b - a) • frame d‖ := norm_add_le _ _
      _ ≤ (‖frame ((1 / (n : ℝ)) • wb - b • d)‖ + ‖frame ((1 / (n : ℝ)) • wa - a • d)‖) +
          |b - a| * ‖frame d‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact norm_sub_le _ _
      _ ≤ 2 * r + |b - a| * ‖frame d‖ := by linarith only [ha, hb]
  have hh : h (wb - wa) =
      (n : ℝ) * (h.comp (frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)) (frame ((1 / (n : ℝ)) • (wb - wa)))
      := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, map_smul, smul_eq_mul]
    field_simp
  rw [hh, abs_mul, abs_of_pos hn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  calc |(h.comp (frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)) (frame ((1 / (n : ℝ)) • (wb - wa)))|
      ≤ ‖h.comp (frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖frame ((1 / (n : ℝ)) • (wb - wa))‖ :=
        (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hvn (norm_nonneg _)

/-- The deterministic bound on the tilted displacement of a copy rule between levels `i` and `i +
j`.
-/
noncomputable def displacementBound (_π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) : ℝ :=
  |tilt n| * ((n : ℝ) * ‖f.h.comp (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
    (2 * ((g.s : ℝ) / 1000) + |((i : ℝ) + j) - i| * ‖g.frame (copyDirection g c)‖))

/-- Pointwise bound of the forward excess of a tracked rule by its period costs. -/
theorem abs_refForward_le (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ)
    (q : Config × (π.U.Index → π.U.Sample))
    (hq : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyRule π c q) u -
        (copyRule π c q).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000) :
    |refForward π c i j q| ≤
      ∑ m ∈ Finset.range j, roadPeriodCost q.1 (copyRule π c q) (i + m) + displacementBound π c i j
      := by
  unfold refForward forwardExcess displacementBound
  rw [fractionalOccurrenceCost_cuts]
  have hS : 0 ≤ ∑ m ∈ Finset.range j, roadPeriodCost q.1 (copyRule π c q) (i + m) := by
    rw [← fractionalOccurrenceCost_cuts]
    exact fractionalOccurrenceCost_nonneg _ _ _ _
  have hT := abs_apply_displacement_le f.h n g.frame (copyDirection g c) ((g.s : ℝ) / 1000)
    (copyRule π c q) hq (i : ℝ) ((i : ℝ) + j)
  have hT' : |tilt n * f.h (walkPoint (copyRule π c q) (cutParameter (copyRule π c q) ((i : ℝ) + j))
  -
      walkPoint (copyRule π c q) (cutParameter (copyRule π c q) i))| ≤
      |tilt n| * ((n : ℝ) * ‖f.h.comp (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
        (2 * ((g.s : ℝ) / 1000) + |((i : ℝ) + j) - i| * ‖g.frame (copyDirection g c)‖)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
  calc _ ≤ |∑ m ∈ Finset.range j, roadPeriodCost q.1 (copyRule π c q) (i + m)| + |tilt n * f.h _| :=
        abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hS]
      linarith only [hT']

/-- The forward excess of the rule of a copy on its input is integrable. -/
theorem integrable_refForward (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) :
    letI := π.U.sampleMeasurable
    Integrable (refForward π c i j) (P.prod (Measure.infinitePi π.U.law)) := by
  let := π.U.sampleMeasurable
  have : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
  have hR : Measurable (fun q : Config × (π.U.Index → π.U.Sample) => (copyRule π c q).val) := by
    unfold copyRule
    cases c.isB
    · exact π.roadA.measurable_rule
    · exact π.roadB.measurable_rule
  have hmeas : Measurable (refForward π c i j) :=
    copyMeasurable_forward f.h n measurable_fst hR (Roads.measurable_cutParameter hR _)
      (Roads.measurable_cutParameter hR _)
  have hper : ∀ m : ℤ, Integrable (fun q : Config × (π.U.Index → π.U.Sample) =>
      roadPeriodCost q.1 (copyRule π c q) m) (P.prod (Measure.infinitePi π.U.law)) := by
    intro m
    unfold copyRule
    cases c.isB
    · exact π.roadA.finite_period_mean m
    · exact π.roadB.finite_period_mean m
  have hint : Integrable (fun q : Config × (π.U.Index → π.U.Sample) =>
      ∑ m ∈ Finset.range j, roadPeriodCost q.1 (copyRule π c q) (i + m) + displacementBound π c i j)
      (P.prod (Measure.infinitePi π.U.law)) :=
    (integrable_finsetSum (Finset.range j) fun m _ => hper (i + m)).add (integrable_const _)
  refine hint.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_tracking_copyRule π c] with q hq
  rw [Real.norm_eq_abs]
  exact abs_refForward_le π c i j q hq

/-- The forward excess of a copy is integrable under the world law. -/
theorem integrable_copyForward
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) :
    letI := worldMeasurableSpace π.U Λ
    Integrable (fun x : World π.U Λ => copyForward π c x i j) (worldLaw P π.U Λ) := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  have hmp := measurePreserving_preparedInput F hPF p hp hMoment hAtom hμ π c
  have h1 : Integrable (refForward π c i j ∘ preparedInput π c) (worldLaw P π.U Λ) :=
    hmp.integrable_comp_of_integrable (integrable_refForward π c i j)
  refine h1.congr ?_
  filter_upwards [copyForward_ae_eq F hPF p hp hMoment hAtom hμ π c i j] with x hx
  exact hx.symm

end AhlbergHoffman.Strict.Improvement.MarkedGaugeMeanAux
