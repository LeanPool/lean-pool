/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Locality
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api
import LeanPool.FPPFluctuations.Curvature.Natural.Coupling.Conditioning
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Downward conditioning and the fresh-randomness test for the approach bands (pl:3897–3899). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP SimpleGraph

private theorem make_bandEdges_finite (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    (c : ℝ) : (bandEdges μ t L ρ b κ y c).Finite := by
  let R := bandRegion μ t L ρ b κ y c
  let x₀ : ℤ := κ * L
  let J : Set ℤ := Icc x₀ ((κ + b) * L)
  let center (x : ℤ) : ℝ := y + t * ((x : ℝ) - x₀)
  let w := c * scaleW μ (ρ * L) t
  let fibers (x : ℤ) : Set (ℤ × ℤ) := {x} ×ˢ Icc ⌊center x - w⌋ ⌈center x + w⌉
  let proj (v : Vertex 1) : ℤ × ℤ := (v.1, v.2 0)
  have hinj : Function.Injective proj := by
    intro u v huv
    refine Prod.ext (congrArg (fun z : ℤ × ℤ => z.1) huv) ?_
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact congrArg (fun z : ℤ × ℤ => z.2) huv
  have hJ : J.Finite := finite_Icc _ _
  have hfibers : (⋃ x ∈ J, fibers x).Finite :=
    hJ.biUnion fun x _ => (finite_singleton x).prod (finite_Icc _ _)
  have hR : R.Finite := by
    refine (hfibers.preimage hinj.injOn).subset ?_
    intro v hv
    obtain ⟨hl, hr, hw⟩ := hv
    have hoff : lineOffset t 0 (v - cutSite L κ y) = (v.2 0 : ℝ) - center v.1 := by
      simp [lineOffset, cutSite, vtx, center, x₀]
      ring
    rw [hoff] at hw
    obtain ⟨hlo, hhi⟩ := abs_le.mp hw
    have hlo' : (⌊center v.1 - w⌋ : ℝ) ≤ v.2 0 :=
      (Int.floor_le _).trans (by linarith)
    have hhi' : (v.2 0 : ℝ) ≤ ⌈center v.1 + w⌉ :=
      (show (v.2 0 : ℝ) ≤ center v.1 + w by linarith).trans (Int.le_ceil _)
    change proj v ∈ ⋃ x ∈ J, fibers x
    exact mem_iUnion₂.2 ⟨v.1, ⟨hl, hr⟩, rfl, by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
  have hs : R.sym2.Finite := by
    rw [sym2_eq_mk_image]
    exact (hR.prod hR).image _
  refine (hs.preimage Subtype.val_injective.injOn).subset ?_
  intro e he
  exact mem_sym2_iff_subset.mpr he.2.2.2

private def makeSavingEvent (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    (h : ℝ) : Set (Config 1) :=
  {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
    IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 1) π ∧
    h ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π}

private theorem make_savingEvent_measurable (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    (h : ℝ) : MeasurableSet (makeSavingEvent μ t L ρ b κ y h) := by
  unfold makeSavingEvent
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
    MeasurableSet.iUnion fun π => ?_
  have hm : MeasurableSet {ω | h ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} :=
    measurableSet_le measurable_const ((measurable_walkCost π).coe_nnreal_real.sub_const _).neg
  by_cases hp : IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 1) π
  · simpa only [hp, true_and] using hm
  · simp only [hp, false_and, Set.ofPred_false, MeasurableSet.empty]

private theorem make_savingEvent_lower (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    (h : ℝ) : IsLowerSet (makeSavingEvent μ t L ρ b κ y h) := by
  rintro ω ω' hle ⟨u, v, π, hπ, hs⟩
  refine ⟨u, v, π, hπ, hs.trans (neg_le_neg ?_)⟩
  unfold reducedCost
  exact sub_le_sub_right (by exact_mod_cast walkCost_mono hle π) _

private theorem make_savingEvent_local (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    (h : ℝ) : IsDeterminedOutside (bandEdges μ t L ρ b κ y 1)ᶜ
      (makeSavingEvent μ t L ρ b κ y h) := by
  intro ω ω' he
  have hcost {u v : Vertex 1} {π : (latticeGraph 1).Walk u v}
      (hπ : IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 1) π) :
      reducedCost μ t (deriv (slopeCost μ) t) ω π =
        reducedCost μ t (deriv (slopeCost μ) t) ω' π := by
    have hw : walkCost ω π = walkCost ω' π := walkCost_congr ω π fun e hmem =>
      he e (fun hc => hc (approach_walkEdgeSet_subset_regionEdges hπ hmem))
    simp only [reducedCost, hw]
  constructor <;> rintro ⟨u, v, π, hπ, hs⟩
  · exact ⟨u, v, π, hπ, hcost hπ ▸ hs⟩
  · exact ⟨u, v, π, hπ, (hcost hπ).symm ▸ hs⟩

private theorem make_test_probability {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {f : Config 1 × Fresh → Config 1} (hf : Measurable f) {B : Set (Config 1)}
    (hB : MeasurableSet B) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hfail : ((P.prod freshLaw).map f) Bᶜ ≤ ENNReal.ofReal (ξ / 2)) :
    ENNReal.ofReal (1 - ξ) ≤ P {ω | (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | f (ω, u) ∈ B}} := by
  let G := {ω | (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | f (ω, u) ∈ B}}
  let fail (ω : Config 1) := freshLaw {u | f (ω, u) ∈ Bᶜ}
  have hG : MeasurableSet G :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left (hf hB))
  have hm : Measurable fail := measurable_measure_prodMk_left (hf hB.compl)
  have hsubset : Gᶜ ⊆ {ω | (1 / 2 : ℝ≥0∞) ≤ fail ω} := by
    intro ω hω
    have hs : freshLaw {u | f (ω, u) ∈ B} < (1 / 2 : ℝ≥0∞) := lt_of_not_ge hω
    have hmeas : MeasurableSet {u | f (ω, u) ∈ B} :=
      (hf.comp measurable_prodMk_left) hB
    change (1 / 2 : ℝ≥0∞) ≤ freshLaw ({u | f (ω, u) ∈ B}ᶜ)
    rw [prob_compl_eq_one_sub hmeas]
    exact (by norm_num : (1 / 2 : ℝ≥0∞) = 1 - 1 / 2).le.trans
      (tsub_le_tsub_left hs.le _)
  have hmarkov : (1 / 2 : ℝ≥0∞) * P Gᶜ ≤ ENNReal.ofReal (ξ / 2) := calc
    _ ≤ (1 / 2 : ℝ≥0∞) * P {ω | (1 / 2 : ℝ≥0∞) ≤ fail ω} :=
      mul_le_mul_right (measure_mono hsubset) _
    _ ≤ ∫⁻ ω, fail ω ∂P := mul_meas_ge_le_lintegral hm _
    _ = ((P.prod freshLaw).map f) Bᶜ := by
      rw [Measure.map_apply hf hB.compl, Measure.prod_apply (hf hB.compl)]
      rfl
    _ ≤ _ := hfail
  have hbad : P Gᶜ ≤ ENNReal.ofReal ξ := by
    have h := (ENNReal.div_le_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ⊤)).1
      (show P Gᶜ / 2 ≤ ENNReal.ofReal (ξ / 2) by
        simpa only [div_eq_mul_inv, one_mul, mul_comm] using hmarkov)
    rwa [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ξ / 2),
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  change ENNReal.ofReal (1 - ξ) ≤ P G
  rw [ENNReal.ofReal_sub 1 hξ, ENNReal.ofReal_one, ← compl_compl G,
    prob_compl_eq_one_sub hG.compl]
  exact tsub_le_tsub_left hbad _

private def make_raiseBound {F : Measure ℝ≥0}
    {S : Set (Edge 1)} {C C' : ℝ≥0∞}
    (T : LocalChange (fun _ : Edge 1 => F) S C) (hC : C ≤ C') :
    LocalChange (fun _ : Edge 1 => F) S C' where
  toFun := T.toFun
  measurable_toFun := T.measurable_toFun
  apply_of_notMem := T.apply_of_notMem
  cond_map_le x := T.cond_map_le x |>.trans (Measure.le_iff.2 fun D _ => by
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_left hC _)

private theorem make_band_test (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ) (h Hmax M₀ CF ξ : ℝ)
    (hCF : 1 ≤ CF) (hξ : 0 ≤ ξ)
    (hprob : ENNReal.ofReal CF⁻¹ ≤ P (makeSavingEvent μ t L ρ b κ y h))
    (hfail : P (makeSavingEvent μ t L ρ b κ y h ∩
        {ω | ¬ MakeGood μ t L ρ b κ y h Hmax M₀ ω}) ≤
      ENNReal.ofReal (ξ / 2) * P (makeSavingEvent μ t L ρ b κ y h)) :
    ∃ (G : Set (Config 1))
      (T : LocalChange (fun _ : Edge 1 => F) (bandEdges μ t L ρ b κ y 1) (ENNReal.ofReal CF)),
      MeasurableSet G ∧ IsDeterminedOutside (bandEdges μ t L ρ b κ y 3)ᶜ G ∧
      ENNReal.ofReal (1 - ξ) ≤ P G ∧ T.IsDecreasing ∧
      T.ReadsOutside (bandEdges μ t L ρ b κ y 1)ᶜ ∧
      ∀ ω ∈ G, (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | MakeGood μ t L ρ b κ y h Hmax M₀ (T.toFun (ω, u))} :=
        by
  let S := bandEdges μ t L ρ b κ y 1
  let A := makeSavingEvent μ t L ρ b κ y h
  let B := {ω | MakeGood μ t L ρ b κ y h Hmax M₀ ω}
  let s := (make_bandEdges_finite μ t L ρ b κ y 1).toFinset
  have hs : (↑s : Set (Edge 1)) = S := Set.Finite.coe_toFinset _
  have hA := make_savingEvent_measurable μ t L ρ b κ y h
  have hB := measurableSet_makeGood μ t L ρ b κ y h Hmax M₀
  have hpos : 0 < P A :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith))).trans_le hprob
  have hlaw := IsIIDWeights.eq_infinitePi hP
  have hex : ∃ U : LocalChange (fun _ : Edge 1 => F) S (P A)⁻¹,
      U.IsDecreasing ∧ U.ReadsOutside Sᶜ ∧
        (P.prod freshLaw).map U.toFun = (P A)⁻¹ • P.restrict A := by
    rw [← hs, hlaw]
    exact exists_decreasing_localChange_cond F s A hA
      (by rw [hs]; exact make_savingEvent_local μ t L ρ b κ y h)
      (make_savingEvent_lower μ t L ρ b κ y h) (by rwa [← hlaw])
  obtain ⟨U, hdec, hread, hmap⟩ := hex
  have hC : (P A)⁻¹ ≤ ENNReal.ofReal CF := by
    rw [ENNReal.ofReal_inv_of_pos (by linarith : 0 < CF)] at hprob
    simpa only [inv_inv] using ENNReal.inv_le_inv' hprob
  let T := make_raiseBound U hC
  let G := {ω | (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | T.toFun (ω, u) ∈ B}}
  refine ⟨G, T, measurableSet_le measurable_const (measurable_measure_prodMk_left
    (T.measurable_toFun hB)), ?_, ?_, hdec, hread, fun _ hw => hw⟩
  · have hsub : S ⊆ bandEdges μ t L ρ b κ y 3 := by
      intro e he
      refine ⟨he.1, he.2.1, he.2.2.1, fun v hv => ?_⟩
      exact approach_band_subset (by norm_num) (sq_nonneg _) (he.2.2.2 v hv)
    intro ω ω' hw
    have heq : {u | T.toFun (ω, u) ∈ B} = {u | T.toFun (ω', u) ∈ B} := by
      ext u
      apply isDeterminedOutside_makeGood μ t L ρ b κ y h Hmax M₀
      intro e he
      by_cases hes : e ∈ S
      · exact hread (ω, u) (ω', u) rfl (fun j hj => hw j (by
          exact fun hc => hj fun hmem => hc (hsub hmem))) e hes
      · rw [T.apply_of_notMem _ _ hes, T.apply_of_notMem _ _ hes]
        exact hw e he
    change ((1 / 2 : ℝ≥0∞) ≤ freshLaw {u | T.toFun (ω, u) ∈ B}) ↔
      (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | T.toFun (ω', u) ∈ B}
    rw [heq]
  · apply make_test_probability T.measurable_toFun hB hξ
    change ((P.prod freshLaw).map U.toFun) Bᶜ ≤ _
    rw [hmap, smul_apply, smul_eq_mul, Measure.restrict_apply hB.compl, inter_comm]
    calc
      _ ≤ (P A)⁻¹ * (ENNReal.ofReal (ξ / 2) * P A) := mul_le_mul_right hfail _
      _ = ENNReal.ofReal (ξ / 2) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top P A), mul_one]

/-- Lemma e:make (pl:3856–3899), conditional on the published approach rate estimate. -/
theorem approach_make_of_useful_of_inputs
    (h_approach_rate_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ M₀ : ℝ, 1 ≤ M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ Hmax CF : ℝ, 0 < Hmax ∧ 1 ≤ CF ∧ ∃ k₀ ρ₀ : ℕ,
    ∃ (b : ℕ → ℝ → ℕ → ℕ) (hgt : ℕ → ℝ → ℕ → ℝ),
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      1 ≤ b k t ρ ∧ 2 * b k t ρ ≤ ρ ∧
      2 * M₀ * scaleR μ (ρ * k ^ 19 : ℕ) t ≤ hgt k t ρ ∧
      hgt k t ρ ≤ Hmax * scaleR μ (ρ * k ^ 19 : ℕ) t ∧
      ∀ κ y : ℤ,
        ENNReal.ofReal CF⁻¹ ≤ P {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
          hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} ∧
        P ({ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
            IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
            hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} ∩
          {ω | ¬ MakeGood μ t (k ^ 19) ρ (b k t ρ) κ y (hgt k t ρ) Hmax M₀ ω}) ≤
        ENNReal.ofReal (ξ / 2) * P {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
          hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ M₀ : ℝ, 1 ≤ M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ Hmax CF : ℝ, 0 < Hmax ∧ 1 ≤ CF ∧ ∃ k₀ ρ₀ : ℕ,
    ∃ (b : ℕ → ℝ → ℕ → ℕ) (hgt : ℕ → ℝ → ℕ → ℝ) (Gstar : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1))
      (T : ∀ (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ), LocalChange (fun _ : Edge 1 => F)
        (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1) (ENNReal.ofReal CF)),
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      1 ≤ b k t ρ ∧ 2 * b k t ρ ≤ ρ ∧
      2 * M₀ * scaleR μ (ρ * k ^ 19 : ℕ) t ≤ hgt k t ρ ∧
      hgt k t ρ ≤ Hmax * scaleR μ (ρ * k ^ 19 : ℕ) t ∧
      ∀ κ y : ℤ,
        MeasurableSet (Gstar k t ρ κ y) ∧
        IsDeterminedOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 3)ᶜ (Gstar k t ρ κ y) ∧
        ENNReal.ofReal (1 - ξ) ≤ P (Gstar k t ρ κ y) ∧
        (T k t ρ κ y).IsDecreasing ∧
        (T k t ρ κ y).ReadsOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1)ᶜ ∧
        ∀ ω ∈ Gstar k t ρ κ y, (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | MakeGood μ t (k ^ 19) ρ (b k t ρ) κ y
          (hgt k t ρ) Hmax M₀ ((T k t ρ κ y).toFun (ω, u))} := by
  classical
  intro M₀ hM ξ hξ
  obtain ⟨Hmax, CF, hH, hCF, k₀, ρ₀, b, hgt, hrate⟩ :=
    h_approach_rate_of_useful F hU P hP μ hμ M₀ hM ξ hξ
  let Valid (k : ℕ) (t : ℝ) (ρ : ℕ) :=
    k₀ ≤ k ∧ |t| ≤ 5 / 4 ∧ ρ₀ ≤ ρ ∧
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ)
  have htest (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ) :
      ∃ (G : Set (Config 1))
        (T : LocalChange (fun _ : Edge 1 => F) (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1)
          (ENNReal.ofReal CF)),
        Valid k t ρ →
          MeasurableSet G ∧
          IsDeterminedOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 3)ᶜ G ∧
          ENNReal.ofReal (1 - ξ) ≤ P G ∧ T.IsDecreasing ∧
          T.ReadsOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1)ᶜ ∧
          ∀ ω ∈ G, (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | MakeGood μ t (k ^ 19) ρ (b k t ρ) κ y
            (hgt k t ρ) Hmax M₀ (T.toFun (ω, u))} := by
    by_cases hv : Valid k t ρ
    · obtain ⟨hk, ht, hρ, hsize⟩ := hv
      obtain ⟨_, _, _, _, hr⟩ := hrate k hk t ht ρ hρ hsize
      obtain ⟨G, T, hG⟩ := make_band_test F P hP μ t (k ^ 19) ρ (b k t ρ) κ y (hgt k t ρ)
        Hmax M₀ CF ξ hCF hξ.le (hr κ y).1 (hr κ y).2
      exact ⟨G, T, fun _ => hG⟩
    · have hC : (1 : ℝ≥0∞) ≤ ENNReal.ofReal CF := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hCF
      let S := bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1
      let U : LocalChange (fun _ : Edge 1 => F) S 1 := LocalChange.id S
      exact ⟨∅, make_raiseBound U hC, fun h => (hv h).elim⟩
  choose Gstar T hGT using htest
  refine ⟨Hmax, CF, hH, hCF, k₀, ρ₀, b, hgt, Gstar, T, ?_⟩
  intro k hk t ht ρ hρ hsize
  obtain ⟨hb, hbρ, hlo, hhi, _⟩ := hrate k hk t ht ρ hρ hsize
  exact ⟨hb, hbρ, hlo, hhi, fun κ y => hGT k t ρ κ y ⟨hk, ht, hρ, hsize⟩⟩

end FPPCurvature
