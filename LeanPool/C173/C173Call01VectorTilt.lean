/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173GridTilt
public import LeanPool.C173.C173PalomarModel
public import TauCeti.Probability.Distributions.Gaussian.Conditional.ChangeOfMeasure
public import TauCeti.MeasureTheory.Measure.PiWithDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Predictable finite Gaussian vector tilts on the original Brownian input -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open TauCeti TauCeti.Probability

namespace C173.Call01

variable {ι Ω : Type*} [Fintype ι] {m mΩ : MeasurableSpace Ω}
/-- Real coordinate vectors indexed by the site type. -/
abbrev Vec (ι : Type*) := ι → ℝ

/-- Independent standard-Wiener increments over one deterministic interval. -/
abbrev γ (ι : Type*) [Fintype ι] (v : ℝ≥0) : Measure (Vec ι) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 v

/-- Product form of the exponential: the exponent is the sum of the scalar exponents. -/
def weight (v : ℝ≥0) (c y : Vec ι) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (Real.exp (c i * y i - v * (c i)^2 / 2))

/-- The Brownian increment under the new law, with the predictable shift removed. -/
def correct (v : ℝ≥0) (c y : Vec ι) : Vec ι :=
  fun i ↦ y i - v * c i

/-- A predictable Gaussian factor is jointly measurable in its coefficient and increment. -/
theorem measWeight (v : ℝ≥0) :
    Measurable fun p : Vec ι × Vec ι ↦ weight v p.1 p.2 := by unfold weight; fun_prop

/-- A predictable Gaussian factor is measurable for any common input sigma-algebra. -/
theorem measurable_weight_apply {X : Type*} [MeasurableSpace X] {a y : X → Vec ι}
    (v : ℝ≥0) (ha : Measurable a) (hy : Measurable y) :
    Measurable (fun x ↦ weight v (a x) (y x)) := by
  have hprod : Measurable (fun x ↦ (a x, y x)) := ha.prodMk hy
  have hw : Measurable (fun p : Vec ι × Vec ι ↦ weight v p.1 p.2) := measWeight v
  change Measurable ((fun p : Vec ι × Vec ι ↦ weight v p.1 p.2) ∘ (fun x ↦ (a x, y x)))
  exact hw.comp hprod

omit [Fintype ι] in
/-- Gaussian translation is jointly measurable in its coefficient and increment. -/
theorem measCorrect (v : ℝ≥0) :
    Measurable fun p : Vec ι × Vec ι ↦ correct v p.1 p.2 := by unfold correct; fun_prop

/-- Deterministic Esscher translation on the actual finite product, including zero variance. -/
theorem frozenLaw (v : ℝ≥0) (c : Vec ι) :
    HasLaw (correct v c) (γ ι v) ((γ ι v).withDensity (weight v c)) := by
  classical
  let f (i : ι) (x : ℝ) := ENNReal.ofReal (Real.exp (c i * x - v * (c i)^2 / 2))
  let μ (i : ι) := (gaussianReal 0 v).withDensity (f i)
  let d (i : ι) (x : ℝ) := x - v * c i
  have h (i : ι) : HasLaw (d i) (gaussianReal 0 v) (μ i) := by
    simpa [μ, d, f] using
      (hasLaw_sub_mul_gaussianReal_withDensity_exp_of_indep_gaussian
        (P := gaussianReal 0 v) (v := v) (a := fun _ : ℝ ↦ c i) (Y := id)
        aemeasurable_const (indepFun_const_left (c i) id) HasLaw.id)
  let (i : ι) : IsProbabilityMeasure (μ i) := (h i).isProbabilityMeasure
  let (i : ι) : IsProbabilityMeasure ((μ i).map (d i)) := by
    rw [(h i).map_eq]; infer_instance
  have hprod : Measure.pi μ = (γ ι v).withDensity (weight v c) := by
    exact pi_withDensity (fun _ : ι ↦ gaussianReal 0 v)
      (fun i ↦ (by dsimp [f]; fun_prop : Measurable (f i)))
  refine ⟨((measCorrect v).comp (measurable_const.prodMk measurable_id)).aemeasurable, ?_⟩
  rw [← hprod]
  change (Measure.pi μ).map (fun x i ↦ d i (x i)) = Measure.pi (fun _ : ι ↦ gaussianReal 0 v)
  rw [Measure.pi_map_pi (fun i ↦ (h i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i ↦ (h i).map_eq)

private theorem frozen_event_integral (v : ℝ≥0) (c : Vec ι)
    {B : Set (Vec ι)} (hB : MeasurableSet B) :
    ∫⁻ y, weight v c y * B.indicator 1 (correct v c y) ∂γ ι v = γ ι v B := by
  let q : Vec ι → ℝ≥0∞ := weight v c
  let d : Vec ι → Vec ι := correct v c
  have hp : Measurable (fun y : Vec ι ↦ (c, y)) :=
    measurable_const.prodMk measurable_id
  have hd : Measurable d := (measCorrect v).comp hp
  have hset : MeasurableSet (d ⁻¹' B) := hd hB
  have hmap : ((γ ι v).withDensity q).map d = γ ι v := (frozenLaw v c).map_eq
  calc
    _ = ((γ ι v).withDensity q) (d ⁻¹' B) := by
      rw [withDensity_apply q hset, ← lintegral_indicator hset]
      apply lintegral_congr
      intro y
      change q y * B.indicator 1 (d y) = (d ⁻¹' B).indicator q y
      by_cases h : d y ∈ B <;> simp [h]
    _ = ((γ ι v).withDensity q).map d B := (Measure.map_apply hd hB).symm
    _ = _ := congrArg (fun μ : Measure (Vec ι) ↦ μ B) hmap

/-- Under one predictable vector tilt, every past event and every Borel event of
the corrected vector factor with their *original* marginal measures. -/
theorem past_inter_corrected {P : @Measure Ω mΩ} {v : ℝ≥0} {a Y : Ω → Vec ι}
    (hm : m ≤ mΩ) (ha : Measurable[m] a)
    (hi : Indep (.comap Y inferInstance) m P) (hl : HasLaw Y (γ ι v) P)
    {A : Set Ω} (hA : MeasurableSet[m] A) {B : Set (Vec ι)} (hB : MeasurableSet B) :
    P.withDensity (fun ω ↦ weight v (a ω) (Y ω))
      (A ∩ (fun ω ↦ correct v (a ω) (Y ω)) ⁻¹' B) = P A * γ ι v B := by
  have := hl.isProbabilityMeasure
  have ha' : Measurable a := ha.mono hm le_rfl
  have hY := hl.aemeasurable
  have hi' : Indep (.comap (hY.mk Y) inferInstance) m P := by
    have h : @IndepFun Ω (Vec ι) Ω mΩ _ m Y id P := by simpa [IndepFun_iff_Indep] using hi
    simpa [IndepFun_iff_Indep] using h.congr hY.ae_eq_mk Filter.EventuallyEq.rfl
  have hprod : (P.restrict A).map (fun ω ↦ (a ω, Y ω)) =
      ((P.restrict A).map a).prod (P.map Y) := by
    calc
      _ = (P.restrict A).map (fun ω ↦ (a ω, hY.mk Y ω)) :=
        Measure.map_congr (by
          filter_upwards [ae_restrict_of_ae hY.ae_eq_mk] with ω hω
          exact congrArg (fun y ↦ (a ω,y)) hω)
      _ = ((P.restrict A).map a).prod (P.map (hY.mk Y)) :=
        map_restrict_prodMk_eq_prod_of_indep hm ha hY.measurable_mk hi' hA
      _ = _ := by rw [Measure.map_congr hY.ae_eq_mk]
  let F (z : Vec ι × Vec ι) := weight v z.1 z.2 * B.indicator 1 (correct v z.1 z.2)
  have hF : Measurable F := (measWeight v).mul ((measurable_one.indicator hB).comp (measCorrect v))
  have hfreeze (c : Vec ι) : ∫⁻ y, F (c,y) ∂γ ι v = γ ι v B :=
    frozen_event_integral v c hB
  have hD := (measCorrect v).comp_aemeasurable (ha'.aemeasurable.prodMk hY)
  have hAB : NullMeasurableSet (A ∩ (fun ω ↦ correct v (a ω) (Y ω)) ⁻¹' B) P :=
    (hm A hA).nullMeasurableSet.inter (hD.nullMeasurableSet_preimage hB)
  calc
    _ = ∫⁻ ω in A, F (a ω, Y ω) ∂P := by
      rw [withDensity_apply₀ _ hAB, ← lintegral_indicator₀ hAB, ← lintegral_indicator (hm A hA)]
      apply lintegral_congr
      intro ω
      by_cases hω : ω ∈ A <;> by_cases hωB : correct v (a ω) (Y ω) ∈ B <;> simp [F, hω, hωB]
    _ = ∫⁻ z, F z ∂(P.restrict A).map (fun ω ↦ (a ω, Y ω)) :=
      (lintegral_map' hF.aemeasurable (ha'.aemeasurable.prodMk hY).restrict).symm
    _ = ∫⁻ c, ∫⁻ y, F (c,y) ∂γ ι v ∂(P.restrict A).map a := by
      rw [hprod, hl.map_eq, lintegral_prod _ hF.aemeasurable]
    _ = P A * γ ι v B := by
      simp only [hfreeze, lintegral_const, Measure.map_apply ha' MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]
      rw [mul_comm]

/-- Package the change of law, agreement on the original past, and independence
of the whole corrected vector for direct use by the next grid step. -/
theorem oneStep {P : @Measure Ω mΩ} {v : ℝ≥0} {a Y : Ω → Vec ι}
    (hm : m ≤ mΩ) (ha : Measurable[m] a)
    (hi : Indep (.comap Y inferInstance) m P) (hl : HasLaw Y (γ ι v) P) :
    let Q := P.withDensity (fun ω ↦ weight v (a ω) (Y ω))
    let D := fun ω ↦ correct v (a ω) (Y ω)
    (∀ A, MeasurableSet[m] A → Q A = P A) ∧ HasLaw D (γ ι v) Q ∧
      Indep m (.comap D inferInstance) Q := by
  let Q := P.withDensity (fun ω ↦ weight v (a ω) (Y ω))
  let D := fun ω ↦ correct v (a ω) (Y ω)
  change (∀ A, MeasurableSet[m] A → Q A = P A) ∧ HasLaw D (γ ι v) Q ∧
    Indep m (.comap D inferInstance) Q
  have := hl.isProbabilityMeasure
  have he {A : Set Ω} (hA : MeasurableSet[m] A) {B : Set (Vec ι)} (hB : MeasurableSet B) :
      Q (A ∩ D ⁻¹' B) = P A * γ ι v B := past_inter_corrected hm ha hi hl hA hB
  have hp (A) (hA : MeasurableSet[m] A) : Q A = P A := by simpa using he hA MeasurableSet.univ
  have hD : AEMeasurable D Q := ((measCorrect v).comp_aemeasurable
    ((ha.mono hm le_rfl).aemeasurable.prodMk hl.aemeasurable)).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hL : HasLaw D (γ ι v) Q := by
    refine ⟨hD, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply_of_aemeasurable hD hB]
    simpa using he (A := univ) MeasurableSet.univ hB
  refine ⟨hp, hL, ?_⟩
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  rw [he hA hC, hp A hA, ← hL.map_eq, Measure.map_apply_of_aemeasurable hD hC]

/-- The scaled physical noise independence field really concerns the full vector.
Undoing its nonzero scalar scale recovers the independence input for the grid. -/
theorem independent_native_increment {P : @Measure Ω mΩ} {K : ι → ι → ℝ} {g h : Vec ι}
    {T : ℝ} (path : GibbsQuarticPath P K g h T) (hT : 0 < T)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    Indep (path.past t) (.comap
      (fun w i ↦ path.noise i (t+s).toNNReal w - path.noise i t.toNNReal w) inferInstance) P := by
  let c := Real.sqrt (2*T)
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  apply indep_of_indep_of_le_right (path.future_independent t ht s hs)
  apply MeasurableSpace.comap_le_comap_of_eq_comp (fun x : Vec ι ↦ fun i ↦ x i / c)
    (by fun_prop)
  funext w i
  change _ = (c * _ - c * _) / c
  apply (eq_div_iff hc).2
  ring

/-- Coordinate path independence and the marginal increment laws give the joint product law. -/
theorem native_increment_law {P : @Measure Ω mΩ} {K : ι → ι → ℝ} {g h : Vec ι}
    {T : ℝ} (path : GibbsQuarticPath P K g h T) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun w i ↦ path.noise i t w - path.noise i s w) (γ ι (t-s)) P := by
  have hi := path.independentCoordinates.comp
    (fun (_ : ι) (x : ℝ≥0 → ℝ) ↦ x t - x s)
    (fun _ ↦ (measurable_pi_apply t).sub (measurable_pi_apply s))
  apply hi.hasLaw_pi
  intro i
  have hv : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)),
      NNReal.coe_sub hst]
  rw [← hv]
  change HasLaw (fun w ↦ path.noise i t w - path.noise i s w)
    (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P
  exact (path.brownian i).hasLaw_sub t s

end C173.Call01
