/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import all LeanPool.KPZDirectedLandscape.Brownian.Modification.Interpolation
import LeanPool.KPZDirectedLandscape.FieldProbability.Boxes.Cover
import LeanPool.KPZDirectedLandscape.FieldProbability.Holder.Moment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The Hölder bound for interpolant laws controls one countable dyadic seminorm. -/

namespace KPZDirectedLandscape.Brownian

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private abbrev dyadicSize (n : ℕ) : ℕ := 2 ^ n

private noncomputable def dyadicStep (S : ℝ≥0) (n : ℕ) : ℝ≥0 := S / (2 ^ n)

private theorem dyadicStep_pos {S : ℝ≥0} (hS : 0 < S) (n : ℕ) :
    0 < dyadicStep S n := div_pos hS (by positivity)

private theorem dyadicStep_coe (S : ℝ≥0) (n : ℕ) :
    (dyadicStep S n : ℝ) = (S : ℝ) * ((1 / 2 : ℝ) ^ n) := by
  simp [dyadicStep, div_eq_mul_inv]

private theorem dyadicStep_end (S : ℝ≥0) (n : ℕ) :
    meshTime (dyadicStep S n) (dyadicSize n) = S := by
  simp [meshTime, dyadicSize, dyadicStep, mul_div_cancel₀]

private noncomputable def dyadicNode (S : ℝ≥0) (n : ℕ) (i : Fin (dyadicSize n + 1)) :
    ModWindow S :=
  ⟨meshTime (dyadicStep S n) i, zero_le,
    (meshTime_mono _ (Nat.le_of_lt_succ i.isLt)).trans (dyadicStep_end S n).le⟩

private def dyadicRefine (n : ℕ) (i : Fin (dyadicSize n + 1)) :
    Fin (dyadicSize (n + 1) + 1) :=
  ⟨(i : ℕ) * 2, by
    have hi := i.isLt
    change (i : ℕ) * 2 < 2 ^ (n + 1) + 1
    rw [pow_succ]
    change (i : ℕ) < 2 ^ n + 1 at hi
    omega⟩

private theorem dyadicNode_refine (S : ℝ≥0) (n : ℕ) (i : Fin (dyadicSize n + 1)) :
    dyadicNode S (n + 1) (dyadicRefine n i) = dyadicNode S n i := by
  apply Subtype.ext
  apply NNReal.coe_injective
  change (meshTime (dyadicStep S (n + 1)) (i.val * 2) : ℝ) =
    (meshTime (dyadicStep S n) i.val : ℝ)
  rw [coe_meshTime, coe_meshTime, dyadicStep_coe, dyadicStep_coe, pow_succ, Nat.cast_mul]
  push_cast
  ring

private noncomputable def dyadicInterpolant {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {S : ℝ≥0} (hS : 0 < S) (n : ℕ) (ω : Ω) : C(ModWindow S, ℝ) :=
  (modInterpolant X (dyadicStep S n) (dyadicStep_pos hS n) (dyadicSize n) ω).comp
    ⟨fun t => ⟨t, t.property.1, t.property.2.trans (dyadicStep_end S n).ge⟩,
      continuous_subtype_val.subtype_mk _⟩

private theorem measurable_dyadicInterpolant {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    {S : ℝ≥0} (hS : 0 < S) (n : ℕ) : Measurable (dyadicInterpolant X hS n) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    ContinuousMap.measurable_iff_eval.1 (measurable_modInterpolant X hX _ (dyadicStep_pos hS n) _)
      ⟨t, t.property.1, t.property.2.trans (dyadicStep_end S n).ge⟩

private theorem dyadicInterpolant_node {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {S : ℝ≥0} (hS : 0 < S) (n : ℕ) (i : Fin (dyadicSize n + 1)) (ω : Ω) :
    dyadicInterpolant X hS n ω (dyadicNode S n i) = X (dyadicNode S n i) ω :=
  modInterpolant_node X (dyadicStep_pos hS n) (Nat.le_of_lt_succ i.isLt) ω

private theorem modWindow_cover (S : ℝ≥0) (r : ℝ≥0) (hr : 0 < r)
    (hrD : (r : ℝ) ≤ Metric.diam (univ : Set (ModWindow S))) :
    ∃ s : Finset (ModWindow S), (s.card : ℝ) ≤
      (4 * ((S : ℝ) + 1)) * (r : ℝ) ^ (- (1 : ℝ)) ∧
        ∀ x : ModWindow S, ∃ y ∈ s, dist x y ≤ r := by
  let e (x : ModWindow S) : Fin 1 → ℝ := fun _ => x.val
  have he : Isometry e := by
    intro x y
    simp [e, edist_pi_def, Finset.univ_unique]
    rfl
  have hbox (x : ModWindow S) (i : Fin 1) : |e x i| ≤ (S : ℝ) + 1 := by
    have hx : (x.val : ℝ) ≤ S := x.property.2
    simpa [e, abs_of_nonneg x.val.coe_nonneg] using hx.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨s, hs, hcov⟩ := FieldProbability.exists_finset_cover_of_isometry_pi e he
    ((S : ℝ) + 1) (by positivity) hbox r hr hrD
  exact ⟨s, by simpa using hs, hcov⟩

private noncomputable def dyadicPair {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ)
    (x y : ModWindow S) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (dist (X x ω) (X y ω) ^ 4 / dist x y ^ (1 / 2 : ℝ))

private theorem measurable_dyadicPair {Ω : Type*} [MeasurableSpace Ω] {S : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (x y : ModWindow S) :
    Measurable (dyadicPair X x y) :=
  (((hX x).dist (hX y)).pow_const 4 |>.div_const _).ennreal_ofReal

private noncomputable def dyadicStage {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i : Fin (dyadicSize n + 1), ⨆ j : Fin (dyadicSize n + 1),
    dyadicPair X (dyadicNode S n i) (dyadicNode S n j) ω

private theorem monotone_dyadicStage {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ) :
    Monotone (dyadicStage (S := S) X) := by
  apply monotone_nat_of_le_succ
  intro n ω
  refine iSup_le fun i => iSup_le fun j => ?_
  have h : dyadicPair X (dyadicNode S (n + 1) (dyadicRefine n i))
      (dyadicNode S (n + 1) (dyadicRefine n j)) ω ≤ dyadicStage X (n + 1) ω :=
    le_iSup_of_le (dyadicRefine n i) (le_iSup_of_le (dyadicRefine n j) le_rfl)
  simpa only [dyadicNode_refine] using h

private theorem measurable_dyadicStage {Ω : Type*} [MeasurableSpace Ω] {S : ℝ≥0}
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (n : ℕ) :
    Measurable (dyadicStage (S := S) X n) :=
  Measurable.iSup fun _ => Measurable.iSup fun _ => measurable_dyadicPair hX _ _

private noncomputable def dyadicSeminorm {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ)
    (ω : Ω) : ℝ≥0∞ := ⨆ n, dyadicStage (S := S) X n ω

private theorem measurable_dyadicSeminorm {Ω : Type*} [MeasurableSpace Ω] {S : ℝ≥0}
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t)) :
    Measurable (dyadicSeminorm (S := S) X) :=
  Measurable.iSup (measurable_dyadicStage X hX)

private theorem dyadicStage_le_holderSeminormPow {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {S : ℝ≥0} (hS : 0 < S) (n : ℕ) (ω : Ω) :
    dyadicStage (S := S) X n ω ≤
      FieldProbability.holderSeminormPow 4 (1 / 8) (dyadicInterpolant X hS n ω) := by
  refine iSup_le fun i => iSup_le fun j => ?_
  let x := dyadicNode S n i
  let y := dyadicNode S n j
  change dyadicPair X x y ω ≤ _
  by_cases h : x = y
  · simp [dyadicPair, h]
  · unfold FieldProbability.holderSeminormPow
    refine le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h ?_))
    change dyadicPair X x y ω ≤ ENNReal.ofReal
      (dist (dyadicInterpolant X hS n ω x) (dyadicInterpolant X hS n ω y) ^
        ((4 : ℝ≥0) : ℝ) / dist x y ^ (((1 / 8 : ℝ≥0) : ℝ) * ((4 : ℝ≥0) : ℝ)))
    dsimp only [dyadicPair, x, y]
    rw [dyadicInterpolant_node, dyadicInterpolant_node]
    norm_num [Real.rpow_natCast]

private theorem ae_dyadicSeminorm_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (A : ℝ≥0)
    (hA : ∀ s t, modFourth P (X s) (X t) ≤ ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - s) ^ 2))
    {S : ℝ≥0} (hS : 0 < S) :
    ∀ᵐ ω ∂P, dyadicSeminorm (S := S) X ω < ⊤ := by
  let K := ModWindow S
  let C₀ := 4 * ((S : ℝ) + 1)
  have hβ : ((1 / 8 : ℝ≥0) : ℝ) ∈ Ioo (0 : ℝ) ((2 - 1) / ((4 : ℝ≥0) : ℝ)) := by
    norm_num [mem_Ioo]
  obtain ⟨B, hB⟩ := FieldProbability.exists_holderSeminormPow_moment_le
    C₀ 1 4 2 (1 / 8) (by dsimp [C₀]; positivity) (by norm_num) (by norm_num) (by norm_num) hβ
  let M : ℝ≥0 := (27 * A) * B (Metric.diam (univ : Set K))
  refine ae_lt_top (measurable_dyadicSeminorm X hX) ?_
  have hstage (n : ℕ) : (∫⁻ ω, dyadicStage (S := S) X n ω ∂P) ≤ (M : ℝ≥0∞) := by
    let F := dyadicInterpolant X hS n
    have hF : Measurable F := measurable_dyadicInterpolant X hX hS n
    let μ : ProbabilityMeasure C(K, ℝ) := ⟨P.map F, inferInstance⟩
    have hμ : ∀ x y : K, ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ ((4 : ℝ≥0) : ℝ))
        ∂(μ : Measure C(K, ℝ)) ≤ ENNReal.ofReal (((27 * A : ℝ≥0) : ℝ) * dist x y ^ (2 : ℝ)) := by
      intro x y
      change ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ ((4 : ℝ≥0) : ℝ))
        ∂(P.map F) ≤ _
      have hm : Measurable fun f : C(K, ℝ) => ENNReal.ofReal
          (dist (f x) (f y) ^ ((4 : ℝ≥0) : ℝ)) := by
        exact (((continuous_eval_const x).dist (continuous_eval_const y)).rpow_const
          (fun _ => Or.inr (by positivity))).measurable.ennreal_ofReal
      rw [lintegral_map hm hF]
      let x' : ModWindow (meshTime (dyadicStep S n) (dyadicSize n)) :=
        ⟨x, x.property.1, x.property.2.trans (dyadicStep_end S n).ge⟩
      let y' : ModWindow (meshTime (dyadicStep S n) (dyadicSize n)) :=
        ⟨y, y.property.1, y.property.2.trans (dyadicStep_end S n).ge⟩
      have hd : dist x y ^ (2 : ℝ) = ((x.val : ℝ) - y.val) ^ 2 := by
        rw [Real.rpow_two, Subtype.dist_eq, NNReal.dist_eq, sq_abs]
      rw [hd]
      simp only [NNReal.coe_ofNat, NNReal.coe_mul, Real.rpow_ofNat]
      change (∫⁻ ω, ENNReal.ofReal (dist (modInterpolant X _ (dyadicStep_pos hS n) _ ω x')
        (modInterpolant X _ (dyadicStep_pos hS n) _ ω y') ^ 4) ∂P) ≤ _
      simp only [Real.dist_eq]
      exact modFourth_interpolant P X hX A hA (dyadicStep_pos hS n)
        (show 0 < dyadicSize n by positivity) y' x'
    have hbound := hB K (modWindow_cover S) (27 * A) μ hμ
    have hm := (FieldProbability.lowerSemicontinuous_holderSeminormPow (K := K) 4 (1 /
      8)).measurable
    calc
      _ ≤ ∫⁻ ω, FieldProbability.holderSeminormPow 4 (1 / 8) (F ω) ∂P :=
        lintegral_mono (dyadicStage_le_holderSeminormPow X hS n)
      _ = ∫⁻ f, FieldProbability.holderSeminormPow 4 (1 / 8) f ∂(μ : Measure C(K, ℝ)) :=
        (lintegral_map hm hF).symm
      _ ≤ _ := by simpa only [M, ENNReal.coe_mul] using hbound
  have hbound : (∫⁻ ω, dyadicSeminorm (S := S) X ω ∂P) ≤ (M : ℝ≥0∞) := by
    change (∫⁻ ω, ⨆ n, dyadicStage (S := S) X n ω ∂P) ≤ _
    rw [lintegral_iSup (measurable_dyadicStage X hX) (monotone_dyadicStage X)]
    exact iSup_le hstage
  exact ne_of_lt (hbound.trans_lt ENNReal.coe_lt_top)

end KPZDirectedLandscape.Brownian
