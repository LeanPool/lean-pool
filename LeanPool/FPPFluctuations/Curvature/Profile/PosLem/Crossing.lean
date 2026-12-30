/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.Envelope
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.Estimator
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.ProfileWindow
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.StripWindow
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive exponential crossing estimate, conditional on its profile and scale inputs. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance.Infra.FPP

private abbrev PosLemCrossing (a : ℤ) (s : ℕ) (h w : ℝ) :=
  {p : (Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y) //
    p.1.1 = a ∧ h ≤ p.1.2 0 ∧ (p.1.2 0 : ℝ) ≤ h + w ∧ p.2.1.1 = a + s}

private theorem posLem_stretched_small {c C θ p : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (hp : 0 < p) :
    ∃ v : ℝ, 1 ≤ v ∧ C * Real.exp (-(c * v ^ θ)) ≤ p := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc).comp (tendsto_rpow_atTop hθ)
  simp only [Real.rpow_zero, one_mul, neg_mul, Function.comp_def] at h
  have h' := tendsto_const_nhds (x := C) |>.mul h
  rw [mul_zero] at h'
  obtain ⟨v, hv⟩ := eventually_atTop.1 (h'.eventually (gt_mem_nhds hp))
  exact ⟨max v 1, le_max_right _ _, (hv _ (le_max_left _ _)).le⟩

private theorem posLem_vertex_eq (x : Vertex 1) (a : ℤ) (h : x.1 = a) :
    x = vtx a (x.2 0) :=
  Prod.ext h (funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl)

private theorem posLem_normalized_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : PtNorm 1) {X₀ : Ω → ℝ} {l s t m M : ℝ} (hl₁ : 1 ≤ l)
    (hls : l ≤ s) (hslower : s ≤ 2 * l) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hX₀int : Integrable X₀ P) (hX₂int₀ : Integrable (fun ω => X₀ ω ^ 2) P)
    (hX₀mean : m * scaleR μ s t ≤ ∫ ω, X₀ ω ∂P)
    (hX₂bound : (∫ ω, X₀ ω ^ 2 ∂P) ≤ M * scaleR μ s t ^ 2) :
    let Q := scaleR μ l t
    let X := fun ω => X₀ ω / Q
    Integrable X P ∧ m ≤ (∫ ω, X ω ∂P) ∧
      Integrable (fun ω => X ω ^ 2) P ∧ (∫ ω, X ω ^ 2 ∂P) ≤ 4 * M := by
  intro Q X
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hl₁) t).1
  have hXint : Integrable X P := hX₀int.div_const _
  have hXmean : m ≤ ∫ ω, X ω ∂P := by
    rw [show (∫ ω, X ω ∂P) = _ from integral_div Q (X₀)]
    exact (le_div_iff₀ hQ).2 ((mul_le_mul_of_nonneg_left
      (scaleR_mono μ (zero_lt_one.trans_le hl₁) hls t) hm).trans hX₀mean)
  have hX₂eq (ω : Ω) : X ω ^ 2 = X₀ ω ^ 2 / Q ^ 2 := div_pow _ _ _
  have hX₂int : Integrable (fun ω => X ω ^ 2) P := by
    simp_rw [hX₂eq]
    exact hX₂int₀.div_const _
  have hQs : scaleR μ s t ≤ 2 * Q := by
    have hsl : s / l ≤ 2 := (div_le_iff₀ (zero_lt_one.trans_le hl₁)).2
      (by simpa only [mul_comm] using hslower)
    have hsq : Real.sqrt (s / l) ≤ 2 := (Real.sqrt_le_sqrt hsl).trans
      ((Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩)
    exact (scaleR_le_sqrt_mul μ (zero_lt_one.trans_le hl₁) hls t).trans
      (mul_le_mul_of_nonneg_right hsq hQ.le)
  have hX₂ : (∫ ω, X ω ^ 2 ∂P) ≤ 4 * M := by
    simp_rw [hX₂eq]
    rw [integral_div]
    apply (div_le_iff₀ (sq_pos_of_pos hQ)).2
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le (hl₁.trans hls)) t).1.le hQs 2)
        hM
    exact hX₂bound.trans (by nlinarith only [h])
  exact ⟨hXint, hXmean, hX₂int, hX₂⟩

private theorem posLem_measurable_crossing_exception
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Countable ι] [Countable κ]
    (R : ι → κ → Prop) {f : ι → κ → Ω → ℝ} (hf : ∀ i j, Measurable (f i j)) (u : ℝ) :
    MeasurableSet {ω | ∃ i j, R i j ∧ u < f i j ω} := by
  have heq : {ω | ∃ i j, R i j ∧ u < f i j ω} =
      ⋃ i, ⋃ j, ⋃ (_ : R i j), {ω | u < f i j ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [heq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion
    fun _ => measurableSet_lt measurable_const (hf i j)

private theorem posLem_flat_bad_measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (h w u : ℝ) :
    MeasurableSet {ω | ∃ i j : ℤ, (i : ℝ) ∈ Icc h (h + w) ∧ (j : ℝ) ∈ Icc h (h + w) ∧
      u < |X i ω - X j ω|} := by
  simpa only [and_assoc, Function.comp_apply, Pi.sub_apply] using
    posLem_measurable_crossing_exception
      (fun (i j : ℤ) => (i : ℝ) ∈ Icc h (h + w) ∧ (j : ℝ) ∈ Icc h (h + w))
      (fun i j => continuous_abs.measurable.comp ((hX i).sub (hX j))) u

private theorem posLem_union_budget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A B : Set Ω} {p : ℝ} (hp : 0 ≤ p)
    (hA : P A ≤ ENNReal.ofReal (p / 2)) (hB : P B ≤ ENNReal.ofReal (p / 2)) :
    P (A ∪ B) ≤ ENNReal.ofReal p := by
  refine (measure_union_le _ _).trans ((add_le_add hA hB).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private theorem posLem_near_budget {m Q η A B x u : ℝ} (hQ : 0 < Q)
    (hη : 0 ≤ η) (hnear : A ≤ B) (hηB : η * B ≤ m / 12)
    (hcost : x - 2 * (m / 12) * Q ≤ u) :
    x / Q - m / 4 ≤ u / Q - η * A := by
  have h : x / Q - 2 * (m / 12) ≤ u / Q := by
    rw [← mul_div_cancel_right₀ (2 * (m / 12)) hQ.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hcost hQ.le
  have hpen := (mul_le_mul_of_nonneg_left hnear hη).trans hηB
  linarith only [h, hpen]

private theorem posLem_crossing_parameters {e v c K : ℝ}
    (he : 0 < e) (hv₀ : 0 < v) (hc : 0 < c) (hK : 0 < K) :
    ∃ δ B η : ℝ, 0 < δ ∧ 0 < B ∧ 2 * K ≤ c / 2 * B ∧
      0 < η ∧ η ≤ c / 2 ∧ η * B ≤ e ∧ δ ≤ (e / v) ^ 2 ∧ δ ≤ 1 := by
  let δ := min 1 ((e / v) ^ 2)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  let B := 4 * K / c + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hBK : 2 * K ≤ c / 2 * B := by
    have hh := div_mul_cancel₀ (4 * K) hc.ne'
    dsimp [B]
    nlinarith only [hh, hc]
  let η := min (c / 2) (e / B)
  have hη : 0 < η := lt_min (half_pos hc) (by positivity)
  have hηc : η ≤ c / 2 := min_le_left _ _
  have hηB : η * B ≤ e := (le_div_iff₀ hB).mp (min_le_right _ _)
  exact ⟨δ, B, η, hδ, hB, hBK, hη, hηc, hηB, min_le_right _ _, min_le_left _ _⟩

private theorem posLem_oscillation_budget {e v δ' Q : ℝ}
    (he : 0 ≤ e) (hv₀ : 0 < v) (hδ : 0 ≤ δ') (hQ : 0 ≤ Q)
    (hδsq : δ' ≤ (e / v) ^ 2) : v * Real.sqrt (δ' * Q ^ 2) ≤ e * Q := by
  have hsq := Real.sqrt_le_sqrt hδsq
  rw [Real.sqrt_sq (div_nonneg he hv₀.le)] at hsq
  rw [Real.sqrt_mul hδ, Real.sqrt_sq hQ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hsq hv₀.le).trans_eq
    (by field_simp [hv₀.ne'])) hQ

/-- The statement assumed as `h_flat_mean_variance_moments_of_useful` in
`crossing_positive_exponential_of_useful_of_inputs`. -/
private abbrev FlatMeanVarianceMomentsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
            (∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
              (∀ᵐ ω ∂P, ∃ y : ℤ, regFlat μ t (deriv (slopeCost μ) t) a a' x ω =
                  regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ∧
                regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ≠ ⊤) ∧
              Integrable (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P ∧
              c * scaleR μ s t ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
              ENNReal.ofReal (c * scaleR μ s t ^ 2) ≤
                evariance (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P) ∧
            ∀ l : ℝ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧
              ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
                Integrable (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l) P
                  ∧
                ∫ ω, |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l ∂P ≤
                  C * scaleR μ s t ^ l

/-- The statement assumed as `h_profile_holder_of_useful` in
`crossing_positive_exponential_of_useful_of_inputs`. -/
private abbrev ProfileHolderOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (α : ℝ) (_hα : 0 < α) (_hα' : α < 1 / 2),
          ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
            ∀ a w : ℝ, 0 < w → ∀ v : ℝ, 1 ≤ v →
            MeasurableSet {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
                v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
                |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
                  linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ∧
            P {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
                v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
                |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
                  linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))

/-- The statement assumed as `h_measure_stripTime_sub_passageTime_stretched_of_useful` in
`crossing_positive_exponential_of_useful_of_inputs`. -/
private abbrev MeasureStripTimeSubPassageTimeStretchedOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (M : ℝ),
          ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
            |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ M * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
            P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))

/-- The statement assumed as `h_allwalk_reducedCost_lower_of_useful` in
`crossing_positive_exponential_of_useful_of_inputs`. -/
private abbrev AllwalkReducedCostLowerOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
            ∀ v : ℝ, 1 ≤ v →
            P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
                a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤
                  b + scaleW μ m t ∧
                reducedCost μ t (deriv (slopeCost μ) t) ω π <
                  c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                  c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                  C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
            P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
                a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤
                  b + scaleW μ m t ∧
                reducedCost μ t (deriv (slopeCost μ) t) ω π <
                  c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                  c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                  C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v)))

/-- The statement assumed as `h_scaleR_growth` in
`crossing_positive_exponential_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP :
            IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The conclusion of `crossing_positive_exponential_of_useful_of_inputs`. -/
private abbrev CrossingPositiveExponentialOfUsefulOfInputsConclusion
    (P : Measure (Config 1)) (μ : PtNorm 1) : Prop :=
    ∃ δ η lam b : ℝ, 0 < δ ∧ 0 < η ∧ 0 < lam ∧ 0 < b ∧ ∃ l₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, (l' = l ∨ l' = l + 1) → ∀ a : ℤ, ∀ h δ' : ℝ, 0 < δ' → δ' ≤ δ →
      ∫⁻ ω, ⨆ (x : Vertex 1) (y : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (_ : x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + δ' * scaleW μ l t ∧ y.1 = a + l'),
          ENNReal.ofReal (Real.exp (-(lam * (reducedCost μ t (deriv (slopeCost μ) t) ω π /
            scaleR μ l t - η * |lineOffset t 0 (y - x)| / scaleW μ l t)))) ∂P ≤
        ENNReal.ofReal (Real.exp (-b))

private theorem crossing_positive_exponential_of_useful_of_inputs_core_part1 (μ : PtNorm (1 : ℕ))
    (N₀ : ℕ) (_hN₀ : (2 : ℕ) ≤ N₀) (c C : ℝ) (hC : (0 : ℝ) < C) (δ : ℝ) (_hδone : δ ≤ (1 : ℝ))
    (N₁ : ℕ) (t : ℝ) (l : ℕ) (_hl : max N₀ N₁ ≤ l) (s : ℕ) (_hs : s = l ∨ s = l + (1 : ℕ)) (a : ℤ)
    (h δ' : ℝ) (_hδ'd : δ' ≤ δ) (_hlN : N₀ ≤ l) (_hl₂ : (2 : ℕ) ≤ l) (_hls : l ≤ s)
    (_hs₂ : (2 : ℕ) ≤ s) (hsr : (↑s : ℝ) ≤ (2 : ℝ) * (↑l : ℝ)) (hl₁ : (1 : ℝ) ≤ (↑l : ℝ)) :
    let Q : ℝ := scaleR μ (↑l : ℝ) t
    let W : ℝ := scaleW μ (↑l : ℝ) t
    ∀ (_hQ : (0 : ℝ) < Q) (_hW : (0 : ℝ) < W) (_hδ'₁ : δ' ≤ (1 : ℝ)),
    let w : ℝ := δ' * W
    ∀ (_hwW : w ≤ W),
    let I : Type := PosLemCrossing a s h w
    let A : I → ℝ := fun (i : I) ↦ |lineOffset t (0 : ℝ) ((↑i : (x : Vertex (1 : ℕ)) × (y : Vertex
        (1 : ℕ)) × (latticeGraph (1 : ℕ)).Walk x y).snd.fst - (↑i : (x : Vertex (1 : ℕ)) × (y :
        Vertex (1 : ℕ)) × (latticeGraph (1 : ℕ)).Walk x y).fst)| / W
    let U : I → Config (1 : ℕ) → ℝ := fun (i : I) (ω : Config (1 : ℕ)) ↦ reducedCost μ t (deriv
        (slopeCost μ) t) ω (↑i : (x : Vertex (1 : ℕ)) × (y : Vertex (1 : ℕ)) × (latticeGraph (1 :
        ℕ)).Walk x y).snd.snd / Q
    let G : ℕ → Set (Config (1 : ℕ)) := fun (n : ℕ) ↦ ⋂ (i : I), {ω : Config (1 : ℕ) | c * A i - C
        * ((↑n : ℝ) + (3 : ℝ)) ≤ U i ω}
    ∀ (n : ℕ) (ω : Config (1 : ℕ)) (_hω : ω ∈ (G n)ᶜ),
    ω ∈ {ω : Config (1 : ℕ) | ∃ (x : Vertex (1 : ℕ)) (y : Vertex (1 : ℕ)) (π : (latticeGraph (1 :
        ℕ)).Walk x y), (↑a : ℝ) ≤ (↑x.1 : ℝ) ∧ (↑x.1 : ℝ) ≤ (↑a : ℝ) + (↑l : ℝ) ∧ h - t * (↑a : ℝ)
        ≤ lineOffset t (0 : ℝ) x ∧ lineOffset t (0 : ℝ) x ≤ h - t * (↑a : ℝ) + scaleW μ (↑l : ℝ) t
        ∧ reducedCost μ t (deriv (slopeCost μ) t) ω π < c * |lineOffset t (0 : ℝ) (y - x)| /
        scaleR μ (↑l : ℝ) t + c * (max (-(↑(y - x).1 : ℝ)) (0 : ℝ) / (↑l : ℝ)) * scaleR μ (↑l : ℝ)
        t - C * ((↑n : ℝ) + (1 : ℝ) + max (↑(y - x).1 : ℝ) (0 : ℝ) / (↑l : ℝ)) * scaleR μ (↑l : ℝ)
        t} := by
  intro Q W hQ hW hδ'₁ w hwW I A U G n ω hω
  have hex : ∃ i : I, U i ω < c * A i - C * ((n : ℝ) + 3) := by
    simpa only [G, mem_compl_iff, mem_iInter, mem_ofPred_eq, not_forall, not_le] using hω
  obtain ⟨i, hi⟩ := hex
  let x := i.val.1
  let y := i.val.2.1
  obtain ⟨hx, hxl, hxu, hy⟩ := i.property
  have hx' : x.1 = a := hx
  have hy' : y.1 = a + s := hy
  have hxy : (y - x).1 = (s : ℤ) := by
    change y.1 - x.1 = s
    omega
  refine ⟨x, y, i.val.2.2, by rw [hx'], ?_, ?_, ?_, ?_⟩
  · rw [hx']
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · simp only [lineOffset, hx', sub_zero]
    linarith only [hxl]
  · simp only [lineOffset, hx', sub_zero]
    change (x.2 0 : ℝ) ≤ h + w at hxu
    change (x.2 0 : ℝ) - t * a ≤ h - t * a + W
    linarith only [hxu, hwW]
  · rw [hxy, Int.cast_natCast, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _)),
      max_eq_left (Nat.cast_nonneg _), zero_div, mul_zero, zero_mul, add_zero]
    have hsl : (s : ℝ) / l ≤ 2 :=
      (div_le_iff₀ (zero_lt_one.trans_le hl₁)).2 (by simpa only [mul_comm] using hsr)
    change _ < c * |lineOffset t 0 (y - x)| / Q - C * ((n : ℝ) + 1 + (s : ℝ) / l) * Q
    have h₁ := (div_lt_iff₀ hQ).mp hi
    have heq : A i * Q = |lineOffset t 0 (y - x)| / Q := by
      change |lineOffset t 0 (y - x)| / Q ^ 2 * Q = _
      field_simp [hQ.ne']
    have h₂ : (c * A i - C * ((n : ℝ) + 3)) * Q ≤
        c * |lineOffset t 0 (y - x)| / Q - C * ((n : ℝ) + 1 + (s : ℝ) / l) * Q := by
      rw [sub_mul, mul_assoc, heq, mul_div_assoc]
      have hsum : (n : ℝ) + 1 + (s : ℝ) / l ≤ (n : ℝ) + 3 := by linarith only [hsl]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum hC.le) hQ.le) _
    exact h₁.trans_le h₂

/-- The proof of `crossing_positive_exponential_of_useful_of_inputs`, stated with names for its
long hypotheses and its conclusion. -/
private theorem crossing_positive_exponential_of_useful_of_inputs_core
    (h_flat_mean_variance_moments_of_useful : FlatMeanVarianceMomentsOfUsefulInput)
    (h_profile_holder_of_useful : ProfileHolderOfUsefulInput)
    (h_measure_stripTime_sub_passageTime_stretched_of_useful :
      MeasureStripTimeSubPassageTimeStretchedOfUsefulInput)
    (h_allwalk_reducedCost_lower_of_useful : AllwalkReducedCostLowerOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    CrossingPositiveExponentialOfUsefulOfInputsConclusion P μ := by
  unfold CrossingPositiveExponentialOfUsefulOfInputsConclusion
  classical
  obtain ⟨m, hm, N₀, hN₀, hmean, hmom⟩ := h_flat_mean_variance_moments_of_useful F hU P hP μ hμ
  obtain ⟨M, hM, hmom₂⟩ := hmom 2 (by norm_num)
  obtain ⟨c, C, hc, hC, hall⟩ := h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  obtain ⟨k, hk, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨ρ, D, hρ, hD, hEnvelope⟩ := posLem_exists_envelope hC hc hC
  obtain ⟨K, p, lam, b, hK, hp, hlam, hb, hEstimator⟩ :=
    posLem_exp_of_comparison hρ hD (show 0 < 4 * M by positivity) hm
  obtain ⟨cH, CH, θH, hcH, _, hθH, hHolder⟩ :=
    h_profile_holder_of_useful F hU P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨v, hv, hvsmall⟩ := posLem_stretched_small (C := CH) hcH hθH (half_pos hp)
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  let e := m / 12
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, B, η, hδ, hB, hBK, hη, hηc, hηB, hδsq, hδone⟩ :=
    posLem_crossing_parameters he hv₀ hc hK
  obtain ⟨W₀, hW₀, hWupper⟩ := posLem_scaleW_le_linear μ
  obtain ⟨cS, CS, θS, hcS, hCS, hθS, hStrip⟩ :=
    h_measure_stripTime_sub_passageTime_stretched_of_useful F hU P hP μ hμ (5 / 4 + B * W₀)
  obtain ⟨N₁, hWindow⟩ := posLem_strip_window μ hW₀ hB hk he (half_pos hp) hcS hCS hθS hStrip
  refine ⟨δ, η, lam, b, hδ, hη, hlam, hb, max N₀ N₁, ?_⟩
  intro t ht l hl s hs a h δ' hδ' hδ'd
  have hlN : N₀ ≤ l := (le_max_left _ _).trans hl
  have hl₂ : 2 ≤ l := hN₀.trans hlN
  have hls : l ≤ s := by rcases hs with rfl | rfl <;> omega
  have hs₂ : 2 ≤ s := hl₂.trans hls
  have hsr : (s : ℝ) ≤ 2 * l := by
    have hs' : s ≤ 2 * l := by rcases hs with rfl | rfl <;> omega
    exact_mod_cast hs'
  have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hlsr : (l : ℝ) ≤ s := by exact_mod_cast hls
  let Q := scaleR μ l t
  let W := scaleW μ l t
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hl₁) t).1
  have hW : 0 < W := by dsimp [W, scaleW]; positivity
  have hδ'₁ : δ' ≤ 1 := hδ'd.trans hδone
  let w := δ' * W
  have hw : 0 < w := mul_pos hδ' hW
  have hwW : w ≤ W := by dsimp [w]; linarith only [mul_le_mul_of_nonneg_right hδ'₁ hW.le]
  let i₀ : ℤ := ⌈h⌉
  by_cases hi₀ : (i₀ : ℝ) ≤ h + w
  swap
  · have hempty (x y : Vertex 1) :
        ¬ (x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + δ' * scaleW μ l t ∧ y.1 = a + s) := by
      intro hx
      have hix : (i₀ : ℝ) ≤ x.2 0 := by exact_mod_cast (Int.ceil_le.mpr hx.2.1 : i₀ ≤ x.2 0)
      exact hi₀ (hix.trans hx.2.2.1)
    refine (lintegral_mono (g := fun _ => 0) ?_).trans ?_
    · intro ω
      exact iSup_le fun x => iSup_le fun y => iSup_le fun _ => iSup_le fun ha =>
        (hempty x y ha).elim
    · rw [lintegral_zero]
      exact zero_le
  have hi₀' : (i₀ : ℝ) ∈ Icc h (h + w) := ⟨Int.le_ceil _, hi₀⟩
  let I := PosLemCrossing a s h w
  let A (i : I) := |lineOffset t 0 (i.val.2.1 - i.val.1)| / W
  have hA (i : I) : 0 ≤ A i := div_nonneg (abs_nonneg _) hW.le
  let U (i : I) (ω : Config 1) :=
    reducedCost μ t (deriv (slopeCost μ) t) ω i.val.2.2 / Q
  have hU₀ (i : I) : Measurable (U i) :=
    ((measurable_walkCost_real i.val.2.2).sub_const _).div_const _
  let f (i : I) (ω : Config 1) := U i ω - η * A i
  let G (n : ℕ) : Set (Config 1) := ⋂ i : I, {ω | c * A i - C * ((n : ℝ) + 3) ≤ U i ω}
  have hG n : MeasurableSet (G n) :=
    MeasurableSet.iInter fun i => measurableSet_le measurable_const (hU₀ i)
  have hGtail n : P (G n)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(c * n))) := by
    have htone : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    obtain ⟨hleft, _⟩ := hall t ht l hl₁ a (h - t * a) ((n : ℝ) + 1) htone
    refine (measure_mono ?_).trans (hleft.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      exact crossing_positive_exponential_of_useful_of_inputs_core_part1 μ N₀ hN₀ c C hC δ hδone
        N₁ t l hl s hs a h δ' hδ'd hlN hl₂ hls hs₂ hsr hl₁ hQ hW hδ'₁ hwW n ω hω
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hc])) hC.le
  obtain ⟨V, hV, hV₀, hVint, hVbound, hVgood⟩ := hEnvelope P G hG hGtail
  have hlower : ∀ᵐ ω ∂P, ∀ i : I, c * A i - V ω ≤ U i ω := by
    filter_upwards [hVgood] with ω ⟨n, hn, hVn⟩ i
    rw [hVn]
    exact mem_iInter.1 hn i
  have hglobal : ∀ᵐ ω ∂P, ∀ i : I, -V ω ≤ f i ω := by
    filter_upwards [hlower] with ω hω i
    dsimp [f]
    nlinarith only [hω i, mul_le_mul_of_nonneg_right hηc (hA i), mul_nonneg hc.le (hA i)]
  let X₀ (i : ℤ) (ω : Config 1) := (regFlat μ t (deriv (slopeCost μ) t) a (a + s) i ω).toReal
  let X (ω : Config 1) := X₀ i₀ ω / Q
  have hX₀ i : Measurable (X₀ i) := (regFlat_measurable ..).ereal_toReal
  have hX : Measurable X := (hX₀ i₀).div_const _
  have hsabs : |a + (s : ℤ) - a| = s := by
    rw [add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg s)]
  have hsN := hlN.trans hls
  obtain ⟨_, hX₀int, hX₀mean, _⟩ := hmean t ht s hsN a (a + s) i₀ hsabs
  obtain ⟨hX₂', hX₂bound⟩ := hmom₂ t ht s hsN a (a + s) i₀ hsabs
  simp only [Real.rpow_two, sq_abs] at hX₂' hX₂bound
  obtain ⟨hXint, hXmean, hX₂int, hX₂⟩ := posLem_normalized_moments P μ hl₁ hlsr hsr
    hm.le hM.le hX₀int hX₂' hX₀mean hX₂bound
  let Hbad : Set (Config 1) := {ω | ∃ i j : ℤ, (i : ℝ) ∈ Icc h (h + w) ∧ (j : ℝ) ∈ Icc h (h + w) ∧
    v * Real.sqrt w < |X₀ i ω - X₀ j ω|}
  let Sbad : Set (Config 1) := {ω | ∃ x y : Vertex 1, posLemWindow a s t h W B x y ∧
    e * Q < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)}
  have hHbad : MeasurableSet Hbad := posLem_flat_bad_measurable hX₀ _ _ _
  have hSbad : MeasurableSet Sbad :=
    posLem_measurable_crossing_exception (posLemWindow a s t h W B)
      (fun x y => (measurable_stripTime _ _ _ _).ennreal_toReal.sub
        (measurable_passageTime_real x y)) (e * Q)
  have hHprob : P Hbad ≤ ENNReal.ofReal (p / 2) := by
    have hh := (hHolder t ht s (by omega) h w hw v hv).2
    exact (posLem_measure_flat_oscillation hP μ t s a hw hv₀.le (by norm_num)
      (by norm_num) hh).trans (ENNReal.ofReal_le_ofReal hvsmall)
  have hSprob : P Sbad ≤ ENNReal.ofReal (p / 2) :=
    hWindow t ht l s ((le_max_right _ _).trans hl) hl₂ hls
      (hgrowth t ht l l hl₁ le_rfl).2.2 (hWupper t ht l hl₁) a h
  let E := (Hbad ∪ Sbad)ᶜ
  have hE : MeasurableSet E := (hHbad.union hSbad).compl
  have hEp : P Eᶜ ≤ ENNReal.ofReal p := by
    rw [show Eᶜ = Hbad ∪ Sbad from compl_compl _]
    exact posLem_union_budget P hp.le hHprob hSprob
  have hosc : v * Real.sqrt w ≤ e * Q :=
    posLem_oscillation_budget he.le hv₀ hδ'.le hQ.le (hδ'd.trans hδsq)
  have hfinite := ae_all_iff.2 (fun i : ℤ => (hmean t ht s hsN a (a + s) i hsabs).1)
  have hlocal : ∀ᵐ ω ∂P, ω ∈ E → |X ω| ≤ K → V ω ≤ K → ∀ i : I, X ω - m / 4 ≤ f i ω := by
    filter_upwards [hlower, hfinite] with ω hlo hfin hω hXK hVK i
    have hXK' := (abs_le.mp hXK).2
    by_cases hnear : A i ≤ B
    · let x := i.val.1
      let y := i.val.2.1
      obtain ⟨hx, hxl, hxu, hy⟩ := i.property
      have hdist : |lineOffset t 0 (y - x)| ≤ B * W := (div_le_iff₀ hW).mp hnear
      have hwin : posLemWindow a s t h W B x y :=
        ⟨hx, hy, hxl, hxu.trans (add_le_add_right hwW _), hdist⟩
      have hωH : ω ∉ Hbad := fun hb => hω (Or.inl hb)
      have hωS : ω ∉ Sbad := fun hb => hω (Or.inr hb)
      have hs' := le_of_not_gt (fun hz => hωS ⟨x, y, hwin, hz⟩)
      have hdiff : |X₀ i₀ ω - X₀ (x.2 0) ω| ≤ v * Real.sqrt w :=
        le_of_not_gt (fun hz => hωH ⟨i₀, x.2 0, hi₀', ⟨hxl,hxu⟩, hz⟩)
      have hfstrip := posLem_flat_le_strip μ t s hs₂ a (x.2 0) (y.2 0) ω (hfin (x.2 0))
      rw [← posLem_vertex_eq x a hx, ← posLem_vertex_eq y (a + s) hy] at hfstrip
      have hx' : x.1 = a := hx
      have hy' : y.1 = a + s := hy
      rw [hx', hy'] at hs'
      have hfree := NNReal.coe_le_coe.2 (passageTime_le_walkCost i.val.2.2 (ω := ω))
      have hq : X₀ i₀ ω - 2 * e * Q ≤ reducedCost μ t (deriv (slopeCost μ) t) ω i.val.2.2 := by
        change _ ≤ (walkCost ω i.val.2.2 : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)
        linarith only [hfstrip, hs', hfree, (abs_le.mp hdiff).2, hosc]
      exact posLem_near_budget hQ hη.le hnear hηB hq
    · have hfar := mul_le_mul_of_nonneg_left (le_of_not_ge hnear) (half_pos hc).le
      change X ω - m / 4 ≤ U i ω - η * A i
      nlinarith only [hlo i, hfar, hBK, hXK', hVK, hm,
        mul_le_mul_of_nonneg_right hηc (hA i)]
  refine (lintegral_mono ?_).trans (hEstimator P E f hX hV hE hV₀ hX₂int hX₂
    hXint hXmean hVint hVbound hEp hglobal hlocal)
  intro ω
  refine iSup_le fun x => iSup_le fun y => iSup_le fun π => iSup_le fun ha => ?_
  let i : I := ⟨⟨x, y, π⟩, ha⟩
  refine le_iSup_of_le i ?_
  have heq : η * A i = η * |lineOffset t 0 (y - x)| / W := by
    change η * (|lineOffset t 0 (y - x)| / W) = _
    rw [mul_div_assoc]
  simp only [f, U, i, heq]
  exact le_rfl

/-- k:positive / k:pos (pl:2614–2633), with the published inputs as explicit hypotheses. -/
theorem crossing_positive_exponential_of_useful_of_inputs
    (h_flat_mean_variance_moments_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
            (∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
              (∀ᵐ ω ∂P, ∃ y : ℤ, regFlat μ t (deriv (slopeCost μ) t) a a' x ω =
                  regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ∧
                regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ≠ ⊤) ∧
              Integrable (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P ∧
              c * scaleR μ s t ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
              ENNReal.ofReal (c * scaleR μ s t ^ 2) ≤
                evariance (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P) ∧
            ∀ l : ℝ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧
              ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
                Integrable (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l) P
                  ∧
                ∫ ω, |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l ∂P ≤
                  C * scaleR μ s t ^ l)
    (h_profile_holder_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (α : ℝ) (_hα : 0 < α) (_hα' : α < 1 / 2),
          ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
            ∀ a w : ℝ, 0 < w → ∀ v : ℝ, 1 ≤ v →
            MeasurableSet {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
                v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
                |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
                  linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ∧
            P {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
                v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
                |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
                  linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_measure_stripTime_sub_passageTime_stretched_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (M : ℝ),
          ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
            |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ M * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
            P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_allwalk_reducedCost_lower_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
            ∀ v : ℝ, 1 ≤ v →
            P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
                a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤
                  b + scaleW μ m t ∧
                reducedCost μ t (deriv (slopeCost μ) t) ω π <
                  c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                  c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                  C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
            P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
                a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤
                  b + scaleW μ m t ∧
                reducedCost μ t (deriv (slopeCost μ) t) ω π <
                  c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                  c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                  C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
              ENNReal.ofReal (C * Real.exp (-(c * v))))
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP :
            IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ δ η lam b : ℝ, 0 < δ ∧ 0 < η ∧ 0 < lam ∧ 0 < b ∧ ∃ l₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, (l' = l ∨ l' = l + 1) → ∀ a : ℤ, ∀ h δ' : ℝ, 0 < δ' → δ' ≤ δ →
      ∫⁻ ω, ⨆ (x : Vertex 1) (y : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (_ : x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + δ' * scaleW μ l t ∧ y.1 = a + l'),
          ENNReal.ofReal (Real.exp (-(lam * (reducedCost μ t (deriv (slopeCost μ) t) ω π /
            scaleR μ l t - η * |lineOffset t 0 (y - x)| / scaleW μ l t)))) ∂P ≤
        ENNReal.ofReal (Real.exp (-b)) :=
  crossing_positive_exponential_of_useful_of_inputs_core h_flat_mean_variance_moments_of_useful
    h_profile_holder_of_useful h_measure_stripTime_sub_passageTime_stretched_of_useful
    h_allwalk_reducedCost_lower_of_useful h_scaleR_growth F hU P hP μ hμ

end FPPCurvature
