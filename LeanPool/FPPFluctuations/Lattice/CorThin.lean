/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.ProductMeasure
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite-coordinate minimum thinning

The single-edge minimum law and finite-coordinate change of measure used in
`corridors.tex:214–220` and `power.tex:702–709`. The construction and the
second-moment estimate apply to probability laws on nonnegative weights,
including laws with atoms.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- The law of the smaller of two independent weights with law `F`. -/
noncomputable def corMinLaw (F : Measure ℝ≥0) : Measure ℝ≥0 :=
  (F.prod F).map (fun uv => min uv.1 uv.2)

/-- The configuration law after independently thinning the edges of `A`. -/
noncomputable def corThinLaw (F : Measure ℝ≥0) (A : Finset (Edge 1))
    (α : Icc (0 : ℝ≥0) 1) : Measure (Config 1) := by
  classical
  exact Measure.infinitePi (fun e =>
    if e ∈ A then (1 - (α.val : ℝ≥0∞)) • F + (α.val : ℝ≥0∞) • corMinLaw F else F)

private theorem measurable_cor_min : Measurable (fun uv : ℝ≥0 × ℝ≥0 => min uv.1 uv.2) :=
  measurable_fst.min measurable_snd

instance corMinLaw.instIsProbabilityMeasure (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (corMinLaw F) :=
  (Measure.isProbabilityMeasure_map_iff measurable_cor_min.aemeasurable).2 inferInstance

theorem corMinLaw_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    corMinLaw F ≤ (2 : ℝ≥0∞) • F := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [corMinLaw, Measure.map_apply measurable_cor_min hs, smul_apply, smul_eq_mul, two_mul]
  have hsub : (fun uv : ℝ≥0 × ℝ≥0 => min uv.1 uv.2) ⁻¹' s ⊆
      Prod.fst ⁻¹' s ∪ Prod.snd ⁻¹' s := by
    rintro ⟨u, v⟩ huv
    change min u v ∈ s at huv
    rcases le_total u v with h | h
    · exact Or.inl (min_eq_left h ▸ huv)
    · exact Or.inr (min_eq_right h ▸ huv)
  have hfst : (F.prod F) (Prod.fst ⁻¹' s) = F s := by
    rw [← Measure.map_apply measurable_fst hs, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (F.prod F) (Prod.snd ⁻¹' s) = F s := by
    rw [← Measure.map_apply measurable_snd hs, Measure.map_snd_prod, measure_univ, one_smul]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hfst, hsnd]))

private theorem corMinLaw_ac (F : Measure ℝ≥0) [IsProbabilityMeasure F] : corMinLaw F ≪ F := by
  intro s hs
  exact le_antisymm ((corMinLaw_le F s).trans_eq (by simp [smul_apply, hs])) bot_le

private theorem corMinLaw_rnDeriv_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    (corMinLaw F).rnDeriv F ≤ᵐ[F] fun _ => 2 := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv _ _) fun s hs _ => ?_
  rw [Measure.setLIntegral_rnDeriv' (corMinLaw_ac F) hs, setLIntegral_const]
  exact corMinLaw_le F s

/-- The single-edge mixture density relative to the original weight law. -/
noncomputable def corThinDensity (F : Measure ℝ≥0) (α : Icc (0 : ℝ≥0) 1)
    (x : ℝ≥0) : ℝ≥0∞ :=
  1 - (α.val : ℝ≥0∞) + (α.val : ℝ≥0∞) * (corMinLaw F).rnDeriv F x

theorem measurable_corThinDensity (F : Measure ℝ≥0) (α : Icc (0 : ℝ≥0) 1) :
    Measurable (corThinDensity F α) :=
  measurable_const.add (measurable_const.mul (Measure.measurable_rnDeriv _ _))

theorem corThinDensity_withDensity (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (α : Icc (0 : ℝ≥0) 1) :
    F.withDensity (corThinDensity F α) =
      (1 - (α.val : ℝ≥0∞)) • F + (α.val : ℝ≥0∞) • corMinLaw F := by
  have h : corThinDensity F α = (1 - (α.val : ℝ≥0∞)) • (1 : ℝ≥0 → ℝ≥0∞) +
      (α.val : ℝ≥0∞) • (corMinLaw F).rnDeriv F := by
    funext x
    simp only [corThinDensity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  rw [h, withDensity_add_left (by fun_prop), withDensity_smul _ (f := (1 : ℝ≥0 →
    ℝ≥0∞)) (by fun_prop),
    withDensity_smul _ (Measure.measurable_rnDeriv _ _), withDensity_one,
    Measure.withDensity_rnDeriv_eq _ _ (corMinLaw_ac F)]

private theorem corThin_mix_mass (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (α : Icc (0 : ℝ≥0) 1) :
    IsProbabilityMeasure ((1 - (α.val : ℝ≥0∞)) • F + (α.val : ℝ≥0∞) • corMinLaw F) := by
  constructor
  have ha : (α.val : ℝ≥0∞) ≤ 1 := by exact_mod_cast α.property.2
  simpa only [add_apply, MeasurableSet.univ, smul_apply, smul_eq_mul,
    measure_univ, mul_one] using tsub_add_cancel_of_le ha

open scoped Classical in
private theorem corThinLaw_coordinate_probability (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (A : Finset (Edge 1)) (α : Icc (0 : ℝ≥0) 1) (e : Edge 1) :
    IsProbabilityMeasure
      (if e ∈ A then (1 - (α.val : ℝ≥0∞)) • F + (α.val : ℝ≥0∞) • corMinLaw F else F) := by
  split
  · exact corThin_mix_mass F α
  · infer_instance

instance corThinLaw.instIsProbabilityMeasure (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (A : Finset (Edge 1)) (α : Icc (0 : ℝ≥0) 1) : IsProbabilityMeasure (corThinLaw F A α) := by
  classical
  unfold corThinLaw
  let (e : Edge 1) := corThinLaw_coordinate_probability F A α e
  infer_instance

open scoped Classical in
/-- Each edge marginal is the single-edge mixture on `A` and the old law off `A`. -/
theorem corThinLaw_map_eval (F : Measure ℝ≥0) [IsProbabilityMeasure F] (A : Finset (Edge 1))
    (α : Icc (0 : ℝ≥0) 1) (e : Edge 1) :
    (corThinLaw F A α).map (fun x => x e) =
      if e ∈ A then (1 - (α.val : ℝ≥0∞)) • F + (α.val : ℝ≥0∞) • corMinLaw F else F := by
  unfold corThinLaw
  let (i : Edge 1) := corThinLaw_coordinate_probability F A α i
  exact Measure.infinitePi_map_eval _ _

@[simp]
theorem corThinLaw_empty (F : Measure ℝ≥0) (α : Icc (0 : ℝ≥0) 1) :
    corThinLaw F ∅ α = Measure.infinitePi (fun _ : Edge 1 => F) := by
  simp [corThinLaw]

theorem corThinLaw_of_zero (F : Measure ℝ≥0) (A : Finset (Edge 1))
    (α : Icc (0 : ℝ≥0) 1) (hα : α.val = 0) :
    corThinLaw F A α = Measure.infinitePi (fun _ : Edge 1 => F) := by
  simp [corThinLaw, hα]

private theorem corThinDensity_sq_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (α : Icc (0 : ℝ≥0) 1) :
    ∫⁻ x, corThinDensity F α x ^ 2 ∂F ≤ 1 + (α.val : ℝ≥0∞) ^ 2 := by
  let a : ℝ≥0∞ := α.val
  let c : ℝ≥0∞ := 1 - a
  let f := (corMinLaw F).rnDeriv F
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hmass : ∫⁻ x, f x ∂F = 1 := by
    rw [← setLIntegral_univ, Measure.setLIntegral_rnDeriv' (corMinLaw_ac F) MeasurableSet.univ,
      measure_univ]
  have ha : a ≤ 1 := by
    change (α.val : ℝ≥0∞) ≤ 1
    exact_mod_cast α.property.2
  have hc : c + a = 1 := tsub_add_cancel_of_le ha
  change ∫⁻ x, (c + a * f x) ^ 2 ∂F ≤ 1 + a ^ 2
  calc
    (∫⁻ x, (c + a * f x) ^ 2 ∂F) ≤
        ∫⁻ x, c ^ 2 + (2 * c * a + 2 * a ^ 2) * f x ∂F := by
      apply lintegral_mono_ae
      filter_upwards [corMinLaw_rnDeriv_le F] with x hx
      have hfx : f x * f x ≤ 2 * f x := by gcongr
      calc
        (c + a * f x) ^ 2 = c ^ 2 + (2 * c * a) * f x + a ^ 2 * (f x * f x) := by ring
        _ ≤ c ^ 2 + (2 * c * a) * f x + a ^ 2 * (2 * f x) :=
          by gcongr
        _ = c ^ 2 + (2 * c * a + 2 * a ^ 2) * f x := by ring
    _ = c ^ 2 + (2 * c * a + 2 * a ^ 2) := by
      rw [lintegral_add_left measurable_const _, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hf, hmass, mul_one]
    _ = (c + a) ^ 2 + a ^ 2 := by ring
    _ = 1 + a ^ 2 := by rw [hc, one_pow]

section FiniteCoordinates

open ProbabilityTheory

variable {ι W : Type*} [MeasurableSpace W]

private theorem cor_lintegral_prod (F : Measure W) [IsProbabilityMeasure F]
    (s : Finset ι) (g : ι → W → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : ι → W, (∏ i ∈ s, g i (x i)) ∂Measure.infinitePi (fun _ : ι => F) =
      ∏ i ∈ s, ∫⁻ y, g i y ∂F := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i (x : ι → W) => g i (x i))
    (iIndepFun_infinitePi hg) (fun i => (hg i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← lintegral_map (hg i) (measurable_pi_apply i), Measure.infinitePi_map_eval]

omit [MeasurableSpace W] in
private theorem cor_pi_indicator_eq_prod (s : Finset ι) (t : ι → Set W) (x : ι → W) :
    ((s : Set ι).pi t).indicator (fun _ => (1 : ℝ≥0∞)) x =
      ∏ i ∈ s, (t i).indicator (fun _ => (1 : ℝ≥0∞)) (x i) := by
  classical
  by_cases hx : x ∈ (s : Set ι).pi t
  · rw [indicator_of_mem hx]
    exact (Finset.prod_eq_one fun i hi => indicator_of_mem (hx i hi) _).symm
  · rw [indicator_of_notMem hx]
    obtain ⟨i, hi, hxi⟩ : ∃ i ∈ s, x i ∉ t i := by
      change ¬ ∀ i ∈ s, x i ∈ t i at hx
      simpa only [not_forall, not_imp, exists_prop] using hx
    exact (Finset.prod_eq_zero hi (indicator_of_notMem hxi _)).symm

/-- The product formula for a change of probability density at finitely many coordinates. -/
private theorem cor_infinitePi_withDensity [DecidableEq ι] (F : Measure W) [IsProbabilityMeasure F]
    (A : Finset ι) (g : W → ℝ≥0∞) (hg : Measurable g)
    (ν : ι → Measure W) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, ν i = if i ∈ A then F.withDensity g else F) :
    (Measure.infinitePi (fun _ : ι => F)).withDensity (fun x => ∏ i ∈ A, g (x i)) =
      Measure.infinitePi ν := by
  refine Measure.eq_infinitePi ν fun s t ht => ?_
  let d : ι → W → ℝ≥0∞ := fun i => if i ∈ A then g else 1
  let b : ι → W → ℝ≥0∞ := fun i => (t i).indicator (fun _ => 1)
  let k : ι → W → ℝ≥0∞ := fun i y => d i y * (if i ∈ s then b i y else 1)
  have hd (i : ι) : Measurable (d i) := by
    by_cases hi : i ∈ A
    · simpa only [d, ite_eq_left hi] using hg
    · simp only [d, ite_eq_right hi]
      exact measurable_const
  have hb (i : ι) (hi : i ∈ s) : Measurable (b i) := measurable_const.indicator (ht i hi)
  have hk (i : ι) : Measurable (k i) := by
    by_cases hi : i ∈ s
    · simpa only [k, hi, ite_true] using (hd i).fun_mul (hb i hi)
    · simpa only [k, hi, ite_false, mul_one] using hd i
  have hbox : MeasurableSet ((s : Set ι).pi t) :=
    MeasurableSet.pi s.countable_toSet ht
  have hsplit (x : ι → W) :
      ((s : Set ι).pi t).indicator (fun x => ∏ i ∈ A, g (x i)) x =
        ∏ i ∈ A ∪ s, k i (x i) := by
    have hA : (∏ i ∈ A, g (x i)) = ∏ i ∈ A ∪ s, d i (x i) := by
      calc
        _ = ∏ i ∈ A, d i (x i) := Finset.prod_congr rfl fun i hi => by simp [d, hi]
        _ = _ := Finset.prod_subset Finset.subset_union_left fun i _ hi => by simp [d, hi]
    have hs : (∏ i ∈ s, b i (x i)) = ∏ i ∈ A ∪ s, (if i ∈ s then b i (x i) else 1) := by
      calc
        _ = ∏ i ∈ s, (if i ∈ s then b i (x i) else 1) :=
          Finset.prod_congr rfl fun i hi => by simp [hi]
        _ = _ := Finset.prod_subset Finset.subset_union_right fun i _ hi => by simp [hi]
    rw [show (∏ i ∈ A ∪ s, k i (x i)) =
        (∏ i ∈ A ∪ s, d i (x i)) * ∏ i ∈ A ∪ s, (if i ∈ s then b i (x i) else 1) from
      Finset.prod_mul_distrib, ← hA, ← hs, ← cor_pi_indicator_eq_prod]
    by_cases hx : x ∈ (s : Set ι).pi t <;> simp [hx]
  have hdν (i : ι) : F.withDensity (d i) = ν i := by
    by_cases hi : i ∈ A <;> simp [hν, d, hi, withDensity_one]
  have hfactor (i : ι) :
      (∫⁻ y, k i y ∂F) = if i ∈ s then ν i (t i) else 1 := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, ← hdν, withDensity_apply _ (ht i hi), ← lintegral_indicator (ht i hi)]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ t i <;> simp [k, hi, b, hy]
    · simp only [k, hi, ite_false, mul_one]
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hdν, measure_univ]
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  simp_rw [hsplit]
  rw [cor_lintegral_prod F _ k hk]
  simp_rw [hfactor]
  calc
    _ = ∏ i ∈ s, (if i ∈ s then ν i (t i) else 1) :=
      (Finset.prod_subset Finset.subset_union_right fun i _ hi => ite_eq_right hi).symm
    _ = _ := Finset.prod_congr rfl fun i hi => ite_eq_left hi

end FiniteCoordinates

/-- The configuration density is the finite product of the mixture densities. -/
theorem corThinLaw_eq_withDensity (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (A : Finset (Edge 1))
    (α : Icc (0 : ℝ≥0) 1) :
    corThinLaw F A α = P.withDensity (fun x => ∏ e ∈ A, corThinDensity F α (x e)) := by
  classical
  rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP]
  have hν : IsProbabilityMeasure (F.withDensity (corThinDensity F α)) := by
    rw [corThinDensity_withDensity]
    exact corThin_mix_mass F α
  let ν : Edge 1 → Measure ℝ≥0 := fun i =>
    if i ∈ A then F.withDensity (corThinDensity F α) else F
  let (i : Edge 1) : IsProbabilityMeasure (ν i) := by
    dsimp [ν]
    split
    · exact hν
    · infer_instance
  rw [cor_infinitePi_withDensity F A _ (measurable_corThinDensity F α) ν (fun _ => rfl)]
  simp only [corThinLaw, ν, corThinDensity_withDensity]

private theorem cor_setLIntegral_sq_le {W : Type*} [MeasurableSpace W] (P : Measure W)
    (D : W → ℝ≥0∞) (hD : Measurable D) (E : Set W) (hE : MeasurableSet E) :
    (∫⁻ x in E, D x ∂P) ^ 2 ≤ (∫⁻ x, D x ^ 2 ∂P) * P E := by
  let b : W → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hb : Measurable b := measurable_const.indicator hE
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    hD.aemeasurable hb.aemeasurable
  have hmul : D * b = E.indicator D := by
    funext x
    by_cases hx : x ∈ E <;> simp [b, hx]
  have hbsq : (fun x => b x ^ (2 : ℕ)) = b := by
    funext x
    by_cases hx : x ∈ E <;> simp [b, hx]
  rw [hmul, lintegral_indicator hE] at h
  have htwo (z : ℝ≥0∞) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast z 2
  simp_rw [htwo, hbsq] at h
  rw [show (∫⁻ x, b x ∂P) = P E by exact lintegral_indicator_fun_one hE] at h
  calc
    _ ≤ ((∫⁻ x, D x ^ 2 ∂P) ^ (1 / (2 : ℝ)) * (P E) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) :=
      pow_le_pow_left h 2
    _ = _ := by
      rw [mul_pow, ← htwo, ← htwo, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

theorem corThinLaw_measure_sq_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (A : Finset (Edge 1))
    (α : Icc (0 : ℝ≥0) 1) (E : Set (Config 1)) (hE : MeasurableSet E) :
    (corThinLaw F A α E) ^ 2 ≤
      ENNReal.ofReal (Real.exp (A.card * (α.val : ℝ) ^ 2)) * P E := by
  let D : Config 1 → ℝ≥0∞ := fun x => ∏ e ∈ A, corThinDensity F α (x e)
  have hD : Measurable D := A.measurable_prod fun e _ =>
    (measurable_corThinDensity F α).comp (measurable_pi_apply e)
  have hmoment : ∫⁻ x, D x ^ 2 ∂P ≤ ENNReal.ofReal (Real.exp (A.card * (α.val : ℝ) ^ 2)) := by
    rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP]
    simp only [D, ← Finset.prod_pow]
    rw [cor_lintegral_prod F A (fun _ x => corThinDensity F α x ^ (2 : ℕ))
      (fun _ => (measurable_corThinDensity F α).pow_const _)]
    calc
      _ ≤ ∏ _e ∈ A, ENNReal.ofReal (Real.exp ((α.val : ℝ) ^ 2)) := by
        refine Finset.prod_le_prod fun _ _ => (corThinDensity_sq_bound F α).trans ?_
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by simpa only [add_comm] using Real.add_one_le_exp ((α.val :
          ℝ) ^ 2))
      _ = _ := by
        rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
  rw [corThinLaw_eq_withDensity F P hP A α, withDensity_apply _ hE]
  exact (cor_setLIntegral_sq_le P D hD E hE).trans (by gcongr)

section Sampling

/-- A Bernoulli selector with success probability `α`. -/
noncomputable def corThinSelector (α : Icc (0 : ℝ≥0) 1) : Measure Bool :=
  (1 - (α.val : ℝ≥0∞)) • Measure.dirac false + (α.val : ℝ≥0∞) • Measure.dirac true

instance corThinSelector.instIsProbabilityMeasure (α : Icc (0 : ℝ≥0) 1) :
    IsProbabilityMeasure (corThinSelector α) := by
  constructor
  have ha : (α.val : ℝ≥0∞) ≤ 1 := by exact_mod_cast α.property.2
  simpa only [corThinSelector, add_apply, MeasurableSet.univ, smul_apply,
    smul_eq_mul, measure_univ, mul_one] using tsub_add_cancel_of_le ha

@[simp]
theorem corThinSelector_apply_true (α : Icc (0 : ℝ≥0) 1) :
    corThinSelector α {true} = (α.val : ℝ≥0∞) := by
  simp [corThinSelector, add_apply, smul_apply, Measure.dirac_apply']

/-- Use the minimum of the old and fresh weights at the selected edges of `A`. -/
noncomputable def corThinSample (A : Finset (Edge 1))
    (p : (Config 1 × Config 1) × (Edge 1 → Bool)) : Config 1 := by
  classical
  exact fun e => if e ∈ A ∧ p.2 e = true then min (p.1.1 e) (p.1.2 e) else p.1.1 e

private noncomputable def corThinSampleEdge (A : Finset (Edge 1)) (e : Edge 1)
    (u : (ℝ≥0 × ℝ≥0) × Bool) : ℝ≥0 := by
  classical
  exact if e ∈ A ∧ u.2 = true then min u.1.1 u.1.2 else u.1.1

private theorem measurable_corThinSampleEdge (A : Finset (Edge 1)) (e : Edge 1) :
    Measurable (corThinSampleEdge A e) := by
  classical
  exact Measurable.ite ((MeasurableSet.const _).inter
    ((measurableSet_singleton true).preimage measurable_snd))
    (measurable_cor_min.comp measurable_fst) (measurable_fst.comp measurable_fst)

theorem measurable_corThinSample (A : Finset (Edge 1)) : Measurable (corThinSample A) := by
  apply Measurable.of_eval
  intro e
  change Measurable (corThinSampleEdge A e ∘
    fun p : (Config 1 × Config 1) × (Edge 1 → Bool) => ((p.1.1 e, p.1.2 e), p.2 e))
  refine (measurable_corThinSampleEdge A e).comp ?_
  exact (((measurable_pi_apply e).comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_pi_apply e).comp (measurable_snd.comp measurable_fst))).prodMk
      ((measurable_pi_apply e).comp measurable_snd)

private theorem corThinSampleEdge_map (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (A : Finset (Edge 1)) (α : Icc (0 : ℝ≥0) 1) (e : Edge 1) :
    ((F.prod F).prod (corThinSelector α)).map (corThinSampleEdge A e) =
      if e ∈ A then (1 - (α.val : ℝ≥0∞)) • F + (α.val : ℝ≥0∞) • corMinLaw F else F := by
  classical
  have h := measurable_corThinSampleEdge A e
  have hfalse : corThinSampleEdge A e ∘ (fun u => (u, false)) = Prod.fst := by
    funext u
    simp [corThinSampleEdge]
  rw [corThinSelector, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
    Measure.map_add _ _ h, Measure.map_smul _ h.aemeasurable, Measure.map_smul _ h.aemeasurable,
    Measure.prod_dirac, Measure.prod_dirac, Measure.map_map h measurable_prodMk_right,
    Measure.map_map h measurable_prodMk_right, hfalse, Measure.map_fst_prod, measure_univ,
    one_smul]
  by_cases he : e ∈ A
  · have htrue : corThinSampleEdge A e ∘ (fun u => (u, true)) =
        fun u => min u.1 u.2 := by
      funext u
      simp [corThinSampleEdge, he]
    rw [ite_eq_left he, htrue, corMinLaw]
  · have htrue : corThinSampleEdge A e ∘ (fun u => (u, true)) = Prod.fst := by
      funext u
      simp [corThinSampleEdge, he]
    have ha : (α.val : ℝ≥0∞) ≤ 1 := by exact_mod_cast α.property.2
    rw [ite_eq_right he, htrue, Measure.map_fst_prod, measure_univ, one_smul,
      ← add_smul, tsub_add_cancel_of_le ha, one_smul]

private theorem cor_infinitePi_zip {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ι → Measure X) (ν : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
        (MeasurableEquiv.arrowProdEquivProdArrow X Y ι).symm =
      Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
  let zip := (MeasurableEquiv.arrowProdEquivProdArrow X Y ι).symm
  refine (Measure.isProjectiveLimit_infinitePi (fun i => (μ i).prod (ν i))).unique ?_ |>.symm
  intro s
  let zipS := (MeasurableEquiv.arrowProdEquivProdArrow X Y s).symm
  have hre : s.restrict ∘ zip = zipS ∘ Prod.map s.restrict s.restrict := rfl
  change (((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map zip).map s.restrict = _
  rw [Measure.map_map (s.measurable_restrict) zip.measurable, hre,
    ← Measure.map_map zipS.measurable ((s.measurable_restrict).prodMap (s.measurable_restrict)),
    ← Measure.map_prod_map _ _ (s.measurable_restrict) (s.measurable_restrict),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact ((measurePreserving_arrowProdEquivProdArrow X Y s
    (fun i => μ i) (fun i => ν i)).symm zipS.symm).map_eq

/-- The sampling map applied to independent old weights, fresh weights and Bernoulli selectors
has configuration law `corThinLaw F A α`. -/
theorem corThinSample_map_eq (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (A : Finset (Edge 1))
    (α : Icc (0 : ℝ≥0) 1) :
    ((P.prod P).prod (Measure.infinitePi (fun _ : Edge 1 => corThinSelector α))).map
      (corThinSample A) = corThinLaw F A α := by
  classical
  rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP]
  let zipW := (MeasurableEquiv.arrowProdEquivProdArrow ℝ≥0 ℝ≥0 (Edge 1)).symm
  let zipB := (MeasurableEquiv.arrowProdEquivProdArrow (ℝ≥0 × ℝ≥0) Bool (Edge 1)).symm
  let field := Measure.infinitePi (fun _ : Edge 1 => F)
  let selectors := Measure.infinitePi (fun _ : Edge 1 => corThinSelector α)
  let update := fun (u : Edge 1 → (ℝ≥0 × ℝ≥0) × Bool) e => corThinSampleEdge A e (u e)
  have hUpdate : Measurable update := Measurable.of_eval fun e =>
    (measurable_corThinSampleEdge A e).comp (measurable_pi_apply e)
  have hzipW := cor_infinitePi_zip (fun _ : Edge 1 => F) (fun _ => F)
  have hzipB := cor_infinitePi_zip (fun _ : Edge 1 => F.prod F) (fun _ => corThinSelector α)
  change ((field.prod field).prod selectors).map (corThinSample A) = _
  calc
    _ = ((((field.prod field).map zipW).prod selectors).map zipB).map update := by
      have hprod : ((field.prod field).map zipW).prod selectors =
          ((field.prod field).prod selectors).map (Prod.map zipW id) := by
        simpa only [Measure.map_id] using
          Measure.map_prod_map (field.prod field) selectors zipW.measurable measurable_id
      rw [hprod,
        Measure.map_map zipB.measurable (zipW.measurable.prodMap measurable_id),
        Measure.map_map hUpdate (zipB.measurable.comp (zipW.measurable.prodMap measurable_id))]
      rfl
    _ = corThinLaw F A α := by
      rw [hzipW, hzipB, Measure.infinitePi_map_pi _ (measurable_corThinSampleEdge A)]
      simp only [corThinSampleEdge_map, corThinLaw]

end Sampling

end FPPLattice
