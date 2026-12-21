/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Orthogonal isonormal series

The martingale step of the basis-series construction in BI-3.1.
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology ENNReal

/-- Orthogonal isonormal increments with uniformly bounded first moments
have almost surely convergent partial sums, as used in BI-3.1. -/
theorem IsIsonormalProcess.ae_exists_tendsto_orthogonal_sum
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (v : ℕ → H)
    (hv : Pairwise (fun i j => inner ℝ (v i) (v j) = 0))
    (R : NNReal)
    (hbdd : ∀ n, eLpNorm (fun ω => ∑ i ∈ Finset.range n, W (v i) ω) 1 P ≤ R) :
    ∀ᵐ ω ∂P, ∃ l : ℝ,
      Tendsto (fun n => ∑ i ∈ Finset.range n, W (v i) ω) atTop (𝓝 l) := by
  classical
  have := hW.2.1.isProbabilityMeasure
  let X (n : ℕ) := W (v n)
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    { seq := fun n => ⨆ j < n, MeasurableSpace.comap (X j) inferInstance
      mono' := by
        intro n m hnm
        exact iSup₂_le fun j hj =>
          le_iSup₂_of_le j (lt_of_lt_of_le hj hnm) le_rfl
      le' := fun n => iSup₂_le fun j _ => (hW.1 (v j)).comap_le }
  have hℱ (n : ℕ) : ℱ n =
      MeasurableSpace.comap (fun ω (j : {j : ℕ // j < n}) => X j ω) inferInstance := by
    simp only [MeasurableSpace.comap_process_pi, ℱ]
    exact iSup_subtype'
  let S (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, X j ω
  -- Every partial sum is measurable in its finite-coordinate sigma-algebra.
  have hadapt : StronglyAdapted ℱ S := by
    intro n
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_sum
    intro j hj
    exact measurable_iff_comap_le.mpr (le_iSup₂_of_le j (Finset.mem_range.mp hj) le_rfl)
  have hint (n : ℕ) : Integrable (S n) P :=
    integrable_finsetSum _ fun j _ => (hW.2.2.1 (v j)).1
  -- Gaussian orthogonality makes the next increment independent of the past.
  have hind (n : ℕ) : Indep (MeasurableSpace.comap (X n) inferInstance) (ℱ n) P := by
    let Y : Unit ⊕ {j : ℕ // j < n} → Ω → ℝ :=
      Sum.elim (fun _ => X n) (fun j => X j)
    have hG : IsGaussianProcess Y P := by
      convert hW.2.1.comp_right (Sum.elim (fun _ : Unit => v n) (fun j : {j : ℕ // j < n} => v j))
        using 1
      ext s ω
      cases s <;> rfl
    have hc (s : Unit) (j : {j : ℕ // j < n}) : covariance (X n) (X j) P = 0 := by
      rw [covariance_eq_sub (hW.2.1.hasGaussianLaw_eval (v n)).memLp_two
        (hW.2.1.hasGaussianLaw_eval (v j)).memLp_two]
      change (∫ ω, W (v n) ω * W (v j) ω ∂P) -
        (∫ ω, W (v n) ω ∂P) * (∫ ω, W (v j) ω ∂P) = 0
      rw [(hW.2.2.2.2 (v n) (v j)).2, (hW.2.2.1 (v n)).2,
        (hW.2.2.1 (v j)).2, hv (Ne.symm (Nat.ne_of_lt j.property))]
      simp only [mul_zero, sub_zero]
    have hi := hG.indepFun_of_covariance_eq_zero
      (fun _ => (hW.1 (v n)).aemeasurable)
      (fun j => (hW.1 (v j)).aemeasurable) hc
    have hi' := hi.comp (measurable_pi_apply ()) measurable_id
    rw [hℱ]
    exact hi'
  -- The centered independent increments give a martingale.
  have hm : Martingale S ℱ P := by
    apply martingale_of_condExp_sub_eq_zero_nat hadapt hint
    intro n
    have heq : S (n + 1) - S n = X n := by
      ext ω
      simp only [S, Pi.sub_apply, Finset.sum_range_succ, add_sub_cancel_left]
    rw [heq]
    have hx : StronglyMeasurable[MeasurableSpace.comap (X n) inferInstance] (X n) :=
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
    have hce := condExp_indep_eq (hW.1 (v n)).comap_le (ℱ.le n) hx (hind n)
    change P[X n | ℱ n] =ᵐ[P] fun _ => (0 : ℝ)
    simpa only [X, (hW.2.2.1 (v n)).2] using hce
  -- Apply the almost-sure convergence theorem to the bounded martingale.
  exact hm.submartingale.exists_ae_tendsto_of_bdd ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)

/-- Countably many strongly measurable sections have a jointly strongly
measurable evaluation map, used in the approximation argument of BI-5.2. -/
theorem stronglyMeasurable_countable_eval
    {J Ω F : Type*} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace Ω] [TopologicalSpace F] [PseudoMetrizableSpace F]
    (g : J → Ω → F) (hg : ∀ j, StronglyMeasurable (g j)) :
    StronglyMeasurable (fun z : J × Ω => g z.1 z.2) := by
  borelize F
  apply stronglyMeasurable_iff_measurable_separable.mpr
  refine ⟨measurable_from_prod_countable_right (fun j => (hg j).measurable), ?_⟩
  apply (TopologicalSpace.IsSeparable.iUnion (fun j => (hg j).isSeparable_range)).mono
  rintro _ ⟨⟨j, ω⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_range_self ω⟩

/-- A strongly measurable family in L² admits jointly strongly measurable
representatives at every parameter, by fast simple approximation (BI-5.2). -/
theorem exists_joint_l2_representative
    {A Ω F : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : Measure Ω) (f : A → Lp F 2 P) (hf : StronglyMeasurable f) :
    ∃ r : A × Ω → F, StronglyMeasurable r ∧
      ∀ a, (fun ω => r (a, ω)) =ᵐ[P] (f a : Ω → F) := by
  classical
  borelize (↥(Lp F 2 P))
  let δ (n : ℕ) : ℝ := (1 / 2) ^ n
  have hδ (n : ℕ) : 0 < δ n := pow_pos (by norm_num) n
  have hex (n : ℕ) (a : A) : ∃ j, dist (hf.approx j a) (f a) < δ n :=
    ((hf.tendsto_approx a).eventually (Metric.ball_mem_nhds _ (hδ n))).exists
  let u (n : ℕ) (a : A) : Lp F 2 P := hf.approx (Nat.find (hex n a)) a
  have hu (n : ℕ) : Measurable (u n) :=
    Measurable.find (fun j => (hf.approx j).measurable)
      (fun j => measurableSet_lt (((hf.approx j).stronglyMeasurable.dist hf).measurable)
        measurable_const)
      (hex n)
  have hudist (n : ℕ) (a : A) : dist (u n a) (f a) < δ n := Nat.find_spec (hex n a)
  let S : Set (Lp F 2 P) := ⋃ j, Set.range (hf.approx j)
  have hS : S.Countable := Set.countable_iUnion (fun j => (hf.approx j).finite_range.countable)
  have : Countable S := hS.to_subtype
  have huS (n : ℕ) (a : A) : u n a ∈ S :=
    Set.mem_iUnion.mpr ⟨Nat.find (hex n a), Set.mem_range_self a⟩
  let U (n : ℕ) (z : A × Ω) : F := (u n z.1 : Ω → F) z.2
  have hU (n : ℕ) : StronglyMeasurable (U n) := by
    have heval := stronglyMeasurable_countable_eval
      (fun q : S => (q.1 : Ω → F)) (fun q => Lp.stronglyMeasurable q.1)
    have hm : Measurable (fun z : A × Ω => ((⟨u n z.1, huS n z.1⟩ : S), z.2)) :=
      (((hu n).comp measurable_fst).subtype_mk).prodMk measurable_snd
    exact heval.comp_measurable hm
  let r (z : A × Ω) := limUnder atTop (fun n => U n z)
  have hr : StronglyMeasurable r := StronglyMeasurable.limUnder hU
  refine ⟨r, hr, fun a => ?_⟩
  -- Summable L² errors give pointwise convergence at each fixed parameter.
  have hbound (n : ℕ) : eLpNorm (fun ω => U n (a, ω) - (f a : Ω → F) ω) 2 P ≤
      ENNReal.ofReal (δ n) := by
    change eLpNorm ((u n a : Ω → F) - (f a : Ω → F)) 2 P ≤ _
    rw [← Lp.edist_def, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hudist n a).le
  have hgeom : ∑' n, ENNReal.ofReal (δ n) ≠ ∞ := by
    exact (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).tsum_ofReal_ne_top
  have hsum : ∑' n, eLpNorm (fun ω => U n (a, ω) - (f a : Ω → F) ω) 2 P ≠ ∞ :=
    ne_top_of_le_ne_top hgeom (tsum_le_tsum hbound)
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hsum]
    with ω hω
  have ht : Tendsto (fun n => U n (a, ω)) atTop (𝓝 ((f a : Ω → F) ω)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact hω.tendsto_atTop_zero
  exact ht.limUnder_eq

/-- The product L² norm of a jointly measurable representative is the
L² norm of its L²-valued family (BI-6.1). -/
theorem eLpNorm_joint_l2_representative
    {A Ω F : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure A) (P : Measure Ω) [SigmaFinite P]
    (f : A → Lp F 2 P) (hf : AEStronglyMeasurable f μ)
    (r : A × Ω → F) (hr : StronglyMeasurable r)
    (hsection : ∀ᵐ a ∂μ, (fun ω => r (a, ω)) =ᵐ[P] (f a : Ω → F)) :
    eLpNorm r 2 (μ.prod P) = eLpNorm f 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num) hr.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num) hf]
  congr 1
  rw [lintegral_prod _ (hr.eNorm.pow_const _).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hsection] with a ha
  calc
    _ = ∫⁻ ω, ‖(f a : Ω → F) ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P :=
      lintegral_congr_ae (ha.fun_comp (fun x => ‖x‖ₑ ^ (2 : ℝ≥0∞).toReal))
    _ = _ := by
      have heq := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
        (by norm_num) (Lp.aestronglyMeasurable (f a))
      simpa only [ENNReal.toReal_ofNat, NNReal.coe_ofNat, ENNReal.coe_ofNat, Lp.eNorm_def] using
        heq.symm

/-- On a probability space, the first absolute moment of an L² random
variable is bounded by its L² norm (BI-5.2). -/
theorem lp2_integrable_norm_bound
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Measure Ω) [IsProbabilityMeasure P] (x : Lp F 2 P) :
    Integrable (x : Ω → F) P ∧ (∫ ω, ‖x ω‖ ∂P) ≤ ‖x‖ := by
  have hi : Integrable (x : Ω → F) P := (Lp.memLp x).integrable (by norm_num)
  refine ⟨hi, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)).mp
  calc
    _ = eLpNorm (x : Ω → F) 1 P := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hi,
        eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
    _ ≤ eLpNorm (x : Ω → F) 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    _ = ENNReal.ofReal ‖x‖ := by rw [← Lp.eNorm_def, ofReal_norm]

/-- Integration over a noise event is a bounded linear map
on probability-space L², used to identify parameter integrals in BI-5.2. -/
theorem exists_setIntegral_l2_clm
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Set Ω) :
    ∃ L : Lp F 2 P →L[ℝ] F, ∀ (x : Lp F 2 P),
      IntegrableOn (x : Ω → F) s P ∧ L x = ∫ ω in s, x ω ∂P := by
  let L : Lp F 2 P →ₗ[ℝ] F :=
    { toFun := fun x => ∫ ω in s, x ω ∂P
      map_add' := by
        intro x y
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add x y))]
        exact integral_add (lp2_integrable_norm_bound P x).1.integrableOn
          (lp2_integrable_norm_bound P y).1.integrableOn
      map_smul' := by
        intro c x
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c x))]
        exact integral_smul c (fun ω => x ω) }
  have hbound (x : Lp F 2 P) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    calc
      _ ≤ ∫ ω in s, ‖x ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖x ω‖ ∂P := integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun ω => norm_nonneg (x ω))) (lp2_integrable_norm_bound P x).1.norm
      _ ≤ ‖x‖ := (lp2_integrable_norm_bound P x).2
  exact ⟨L.mkContinuous 1 hbound, fun x => ⟨(lp2_integrable_norm_bound P x).1.integrableOn, rfl⟩⟩

end GaussianAnalysis

end
