/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SameRoadIncrementFarAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExteriorProjectionAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectPathwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectMean

/-!
# Helpers for `markedGauge_increment_transverse`: the assembly

Source: Part V, Lemma 4.2, (4.4).

* `defect`, `copyForward_eq`, `defect_eq`, `increment_eq`: the defect of a copy over the hundred
periods from a marked cut,
  and the decomposition `W = [P(X') - P(X)] - [P(Y') - P(Y)] + [P(Y') - P(X')]` of the potential
  increment.
* `measurable_copyForward`, `measurable_defect`, `lintegral_defect_le`, `integrable_defect`: the
defect is measurable,
  nonnegative, and has mean at most `100 (β - 1)`.
* `centeredCond_sub_ae`, `centeredCond_five_ae`: the centered projection is linear on integrable
variables.
* `lintegral_four_le`, `sum_bound`: the final `L¹` and constant bookkeeping.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementTransverseAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The defect of a copy over the hundred periods from its marked cut of level `i`. -/
noncomputable def defect (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (w : World π.U Λ) : ℝ :=
  occurrenceDefect f.h n w.1 (copyWalk π c w) (copyCut π c w i) (copyCut π c w ((i : ℝ) + 100))

/-- The forward excess over the hundred periods, with the end level written as `i + 100`. -/
theorem copyForward_eq (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (w : World π.U Λ) :
    copyForward π c w i 100 =
      forwardExcess f.h n w.1 (copyWalk π c w) (copyCut π c w i) (copyCut π c w ((i : ℝ) + 100)) :=
        by
  unfold copyForward
  norm_num

/-- The defect is the forward excess minus the increment of the potential. -/
theorem defect_eq (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (w : World π.U Λ) :
    defect π c i w = copyForward π c w i 100 - ExteriorProjectionAux.pot π c ((i : ℝ) + 100) w +
      ExteriorProjectionAux.pot π c i w := by
  unfold defect occurrenceDefect ExteriorProjectionAux.pot
  rw [copyForward_eq]

/-- The potential increment as a sum of the two forward increments and the far comparison. -/
theorem increment_eq (π : RoadPair P g n) (cA cB : RoadCopy Λ) (i i' : ℤ) (w : World π.U Λ) :
    ExteriorProjectionAux.pot π cB i' w - ExteriorProjectionAux.pot π cA i w =
      ((copyForward π cA w i 100 - defect π cA i w) - (copyForward π cB w i' 100 - defect π cB i'
        w)) +
        (ExteriorProjectionAux.pot π cB ((i' : ℝ) + 100) w - ExteriorProjectionAux.pot π cA ((i :
          ℝ) + 100) w) := by
  rw [defect_eq, defect_eq]
  ring

/-- The forward excess between marked cuts is measurable. -/
theorem measurable_copyForward (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) :
    Measurable (fun w : World π.U Λ => copyForward π c w i j) := by
  have hR := copyMeasurable_walk π c
  have hcut (s : ℝ) : Measurable (fun x : World π.U Λ => copyCut π c x s) :=
    Roads.measurable_cutParameter hR s
  exact copyMeasurable_forward f.h n measurable_fst hR (hcut i) (hcut (i + j))

/-- The defect is measurable. -/
theorem measurable_defect (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) :
    Measurable (defect π c i) := by
  have e : defect π c i = fun w => copyForward π c w i 100 - ExteriorProjectionAux.pot π c ((i : ℝ)
    + 100) w +
      ExteriorProjectionAux.pot π c i w := funext (defect_eq π c i)
  rw [e]
  exact ((measurable_copyForward π c i 100).sub (ExteriorProjectionAux.measurable_pot π c _)).add
    (ExteriorProjectionAux.measurable_pot π c _)

/-- The defect over a hundred periods has mean at most `100 (β - 1)` and is nonnegative (`L¹` form).
-/
theorem lintegral_defect_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) :
    ∫⁻ x, ENNReal.ofReal |defect π c i x| ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (100 * (π.value -
      1)) := by
  have hpath := coveringDefect_pathwise P F hPF p hp hMoment hAtom μ hμ f n
  have hnn : ∀ᵐ x ∂(worldLaw P π.U Λ), 0 ≤ defect π c i x := by
    have := (SameRoadIncrementFarAux.measurePreserving_world_fst P π.U Λ).quasiMeasurePreserving.ae
      hpath
    filter_upwards [this] with x hx
    refine (hx (copyWalk π c x) i (i + 100) (copyCut π c x i) (copyCut π c x ((i : ℝ) + 100))
      (le_of_eq rfl) (SameRoadIncrementFarAux.copyCut_mono π c x (by linarith)) ?_).1
    change copyCut π c x ((i : ℝ) + 100) ≤ cutParameter (copyWalk π c x) (((i + 100 : ℤ)) : ℝ)
    push_cast
    exact le_of_eq rfl
  have hmean := coveringDefect_mean P F hPF p hp hMoment hAtom μ hμ f g n π c i (i + 100) (by omega)
  calc ∫⁻ x, ENNReal.ofReal |defect π c i x| ∂(worldLaw P π.U Λ)
      = ∫⁻ x, ENNReal.ofReal (defect π c i x) ∂(worldLaw P π.U Λ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hnn] with x hx
        rw [abs_of_nonneg hx]
    _ ≤ ∫⁻ x, ⨆ (a : ℝ) (b : ℝ) (_ : copyCut π c x (i : ℤ) ≤ a ∧ a ≤ b ∧ b ≤ copyCut π c x ((i +
      100 : ℤ) : ℝ)),
        ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x) a b) ∂(worldLaw P π.U Λ) := by
        refine lintegral_mono fun x => ?_
        refine le_iSup₂_of_le (copyCut π c x i) (copyCut π c x ((i : ℝ) + 100)) ?_
        refine le_iSup_of_le ⟨le_rfl, SameRoadIncrementFarAux.copyCut_mono π c x (by linarith),
          ?_⟩ le_rfl
        push_cast
        exact le_rfl
    _ ≤ ENNReal.ofReal (((i + 100 - i : ℤ) : ℝ) * (π.value - 1)) := hmean
    _ = ENNReal.ofReal (100 * (π.value - 1)) := by
        congr 1
        push_cast
        ring

/-- The defect is integrable. -/
theorem integrable_defect
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) :
    Integrable (defect π c i) (worldLaw P π.U Λ) := by
  refine ⟨(measurable_defect π c i).aestronglyMeasurable, ?_⟩
  refine hasFiniteIntegral_iff_norm _ |>.2 ?_
  simp only [Real.norm_eq_abs]
  exact lt_of_le_of_lt (lintegral_defect_le F hPF p hp hMoment hAtom hμ π c i) ENNReal.ofReal_lt_top

omit [IsProbabilityMeasure P] in
/-- The centered projection of `-D` is `-𝓒 D`. -/
theorem centeredCond_neg' (R : Set Plane) {U : PrivateField} (D : World U Λ → ℝ) (x : World U Λ) :
    centeredCond P R (fun w => -D w) x = -centeredCond P R D x := by
  unfold centeredCond condMean
  simp only [integral_neg]
  ring

/-- The centered projection is subtractive on integrable variables, almost surely. -/
theorem centeredCond_sub_ae
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) (R : Set Plane) (Φ D : World U Λ → ℝ)
    (hΦ : Integrable Φ (worldLaw P U Λ)) (hD : Integrable D (worldLaw P U Λ)) :
    ∀ᵐ x ∂(worldLaw P U Λ),
      centeredCond P R (fun w => Φ w - D w) x = centeredCond P R Φ x - centeredCond P R D x := by
  have h := SameRoadIncrementFarAux.centeredCond_add_ae P F hPF U R Φ (fun w => -D w) hΦ hD.neg
  filter_upwards [h] with x hx
  have e : (fun w => Φ w - D w) = fun w => Φ w + -D w := by
    funext w
    ring
  rw [e, hx, centeredCond_neg']
  ring

/-- Linearity of the centered projection on the five pieces of the decomposition. -/
theorem centeredCond_five_ae
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) (R : Set Plane) (W FX DX FY DY W' : World U Λ → ℝ)
    (hW : ∀ w, W w = ((FX w - DX w) - (FY w - DY w)) + W' w)
    (hFX : Integrable FX (worldLaw P U Λ)) (hDX : Integrable DX (worldLaw P U Λ))
    (hFY : Integrable FY (worldLaw P U Λ)) (hDY : Integrable DY (worldLaw P U Λ))
    (hW' : Integrable W' (worldLaw P U Λ)) :
    ∀ᵐ x ∂(worldLaw P U Λ),
      centeredCond P R W x =
        centeredCond P R FX x - centeredCond P R DX x - centeredCond P R FY x + centeredCond P R DY
          x +
          centeredCond P R W' x := by
  have e : W = fun w => ((FX w - DX w) - (FY w - DY w)) + W' w := funext hW
  subst e
  have s1 := centeredCond_sub_ae F hPF U R FX DX hFX hDX
  have s2 := centeredCond_sub_ae F hPF U R FY DY hFY hDY
  have s3 := centeredCond_sub_ae F hPF U R (fun w => FX w - DX w) (fun w => FY w - DY w)
    (hFX.sub hDX) (hFY.sub hDY)
  have s4 := SameRoadIncrementFarAux.centeredCond_add_ae P F hPF U R
    (fun w => (FX w - DX w) - (FY w - DY w)) W' ((hFX.sub hDX).sub (hFY.sub hDY)) hW'
  filter_upwards [s1, s2, s3, s4] with x h1 h2 h3 h4
  rw [h4, h3, h1, h2]
  ring

/-- The forward excess over the hundred periods is almost surely unchanged by resampling the inputs
outside a tube
that carries the local window of the copy. -/
theorem forward_local_ae {T : Set Plane} (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ)
    {B : World π.U Λ → World π.U Λ → Prop}
    (h : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ),
      (∀ (k : ℤ) (j : ℕ), (i : ℝ) ≤ (k : ℝ) → (k : ℝ) + j ≤ (i : ℝ) + 100 →
        copyForward π c (mergeWorld T x y) k j = copyForward π c x k j) ∧ B x y) :
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ),
      copyForward π c (mergeWorld T x y) i 100 = copyForward π c x i 100 := by
  filter_upwards [h] with x hx
  filter_upwards [hx] with y hy
  refine hy.1 i 100 le_rfl ?_
  push_cast
  exact le_rfl

/-- The `L¹` size of a sum of four pieces is at most the sum of the sizes. -/
theorem lintegral_four_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {h a b c d : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hle : ∀ᵐ x ∂ν, |h x| ≤ |a x| + |b x| + |c x| + |d x|) :
    ∫⁻ x, ENNReal.ofReal |h x| ∂ν ≤ ∫⁻ x, ENNReal.ofReal |a x| ∂ν + ∫⁻ x, ENNReal.ofReal |b x| ∂ν +
      ∫⁻ x, ENNReal.ofReal |c x| ∂ν + ∫⁻ x, ENNReal.ofReal |d x| ∂ν := by
  have ha' : Measurable fun x => ENNReal.ofReal |a x| := (continuous_abs.measurable.comp
  ha).ennreal_ofReal
  have hb' : Measurable fun x => ENNReal.ofReal |b x| := (continuous_abs.measurable.comp
  hb).ennreal_ofReal
  have hc' : Measurable fun x => ENNReal.ofReal |c x| := (continuous_abs.measurable.comp
  hc).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal |h x| ∂ν
      ≤ ∫⁻ x, (ENNReal.ofReal |a x| + ENNReal.ofReal |b x| + ENNReal.ofReal |c x| + ENNReal.ofReal
      |d x|) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hle] with x hx
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg
          _))
            (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hx
    _ = _ := by
        have hab : Measurable fun x => ENNReal.ofReal |a x| + ENNReal.ofReal |b x| := ha'.add hb'
        have habc : Measurable fun x =>
            ENNReal.ofReal |a x| + ENNReal.ofReal |b x| + ENNReal.ofReal |c x| :=
          hab.add hc'
        rw [lintegral_add_left habc, lintegral_add_left hab, lintegral_add_left ha']

/-- The final bookkeeping of constants. -/
theorem sum_bound (C₁ C₂ β : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ENNReal.ofReal (C₁ * β) + 2 * ENNReal.ofReal (100 * (β - 1)) + 2 * ENNReal.ofReal (100 * (β -
    1)) +
      ENNReal.ofReal (C₂ * β) ≤ ENNReal.ofReal ((C₁ + C₂ + 400) * β) := by
  rcases le_or_gt 0 β with hβ | hβ
  · have h1 : ENNReal.ofReal (100 * (β - 1)) ≤ ENNReal.ofReal (100 * β) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hE₁ : 0 ≤ C₁ * β := by positivity
    have hE₂ : 0 ≤ C₂ * β := by positivity
    have hE₃ : 0 ≤ 100 * β := by positivity
    have e2 : 2 * ENNReal.ofReal (100 * β) = ENNReal.ofReal (200 * β) := by
      rw [two_mul, ← ENNReal.ofReal_add hE₃ hE₃]
      congr 1
      ring
    calc ENNReal.ofReal (C₁ * β) + 2 * ENNReal.ofReal (100 * (β - 1)) + 2 * ENNReal.ofReal (100 * (β
    - 1)) +
          ENNReal.ofReal (C₂ * β)
        ≤ ENNReal.ofReal (C₁ * β) + 2 * ENNReal.ofReal (100 * β) + 2 * ENNReal.ofReal (100 * β) +
          ENNReal.ofReal (C₂ * β) := by gcongr
      _ = ENNReal.ofReal (C₁ * β + 200 * β + 200 * β + C₂ * β) := by
        rw [e2, ← ENNReal.ofReal_add hE₁ (by positivity), ← ENNReal.ofReal_add (by positivity) (by
        positivity),
          ← ENNReal.ofReal_add (by positivity) hE₂]
      _ = ENNReal.ofReal ((C₁ + C₂ + 400) * β) := by
        congr 1
        ring
  · have h1 : 100 * (β - 1) ≤ 0 := by linarith
    have h2 : C₁ * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC₁ hβ.le
    have h3 : C₂ * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC₂ hβ.le
    rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2, ENNReal.ofReal_of_nonpos h3]
    simp

end AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementTransverseAux
