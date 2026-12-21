/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.GaussianLimit
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.L2Families
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Measure.IndicatorApproximation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # Density of interval step functions for [BI-2.1] -/

@[expose] public section

namespace GaussianAnalysis
open MeasureTheory Set ProbabilityTheory
open Filter Topology
open scoped ENNReal

private lemma indicatorConstLp_inter_interval_mem
    (V : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))) (hV : IsClosed (V : Set (Lp ℝ 2 (volume :
      Measure ℝ))))
    (hgen : ∀ a b : ℝ, indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
      (measure_Ioc_lt_top.ne) (1 : ℝ) ∈ V) (a b : ℝ) :
    ∀ (s : Set ℝ) (hs : MeasurableSet s) (h : volume (s ∩ Ioc a b) ≠ ∞),
      indicatorConstLp 2 (hs.inter measurableSet_Ioc) h (1 : ℝ) ∈ V := by
  have hRm : MeasurableSet (Ioc a b) := measurableSet_Ioc
  have hRf : volume (Ioc a b) ≠ ∞ := measure_Ioc_lt_top.ne
  have hRV := hgen a b
  have hfin : ∀ u : Set ℝ, volume (u ∩ Ioc a b) ≠ ∞ :=
    fun u => ne_top_of_le_ne_top hRf (measure_mono Set.inter_subset_right)
  refine MeasurableSpace.induction_on_inter
    (C := fun s hs => ∀ h : volume (s ∩ Ioc a b) ≠ ∞,
      indicatorConstLp 2 (hs.inter hRm) h (1 : ℝ) ∈ V)
    (borel_eq_generateFrom_Ioc ℝ) (isPiSystem_Ioc id id) ?_ ?_ ?_ ?_
  · intro h
    rw [indicatorConstLp_congr_set (Set.empty_inter _) _ MeasurableSet.empty h (by simp),
      indicatorConstLp_empty]
    exact V.zero_mem
  · rintro t ⟨l, u, _, rfl⟩ h
    rw [indicatorConstLp_congr_set ((Ioc_inter_Ioc : Ioc l u ∩ Ioc a b = Ioc (max l a) (min u b))) _
      measurableSet_Ioc h
      measure_Ioc_lt_top.ne]
    exact hgen _ _
  · -- complements
    intro t htm ht h
    have h1 := hfin t
    have hdisj : Disjoint (t ∩ Ioc a b) (tᶜ ∩ Ioc a b) :=
      (disjoint_compl_right : Disjoint t tᶜ).mono Set.inter_subset_left Set.inter_subset_left
    have hU := indicatorConstLp_disjoint_union (p := 2) (μ := (volume : Measure ℝ)) (htm.inter hRm)
      (htm.compl.inter hRm) h1 h hdisj (1 : ℝ)
    have hR' := indicatorConstLp_congr_set (ν := (volume : Measure ℝ))
      (show (t ∩ Ioc a b) ∪ (tᶜ ∩ Ioc a b) = Ioc a b by
        rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter])
      ((htm.inter hRm).union (htm.compl.inter hRm)) hRm
      (measure_union_ne_top h1 h) hRf (1 : ℝ)
    rw [hR'] at hU
    rw [eq_sub_of_add_eq' hU.symm]
    exact V.sub_mem hRV (ht h1)
  · -- countable disjoint unions
    intro f hfd hfm hf h
    have hgm : ∀ n, MeasurableSet (f n ∩ Ioc a b) := fun n => (hfm n).inter hRm
    have hgd : Pairwise (Function.onFun Disjoint fun n => f n ∩ Ioc a b) :=
      fun m n hmn => (hfd hmn).mono Set.inter_subset_left Set.inter_subset_left
    have hacc_sub : ∀ n, Set.accumulate (fun n => f n ∩ Ioc a b) n ⊆ Ioc a b :=
      fun n => Set.iUnion₂_subset fun m _ => Set.inter_subset_right
    have haccm : ∀ n, MeasurableSet (Set.accumulate (fun n => f n ∩ Ioc a b) n) :=
      fun n => by
        rw [Set.accumulate_def]
        exact MeasurableSet.biUnion (Set.to_countable _) fun m _ => hgm m
    have haccf : ∀ n, (volume : Measure ℝ) (Set.accumulate (fun n => f n ∩ Ioc a b) n) ≠ ∞ :=
      fun n => ne_top_of_le_ne_top hRf (measure_mono (hacc_sub n))
    have haccV : ∀ n, indicatorConstLp 2 (haccm n) (haccf n) (1 : ℝ) ∈ V := by
      intro n
      induction n with
      | zero =>
        rw [indicatorConstLp_congr_set (Set.accumulate_zero_nat _) _ (hgm 0) _
          (hfin (f 0))]
        exact hf 0 _
      | succ n ih =>
        have hgf : (volume : Measure ℝ) (f (n + 1) ∩ Ioc a b) ≠ ∞ := hfin (f (n + 1))
        have hU := indicatorConstLp_disjoint_union (p := 2) (μ := (volume : Measure ℝ)) (haccm n)
          (hgm (n + 1))
          (haccf n) hgf (Set.disjoint_accumulate hgd (Nat.lt_succ_self n)) (1 : ℝ)
        rw [indicatorConstLp_congr_set (Set.accumulate_succ _ n) _
          ((haccm n).union (hgm (n + 1))) _ (measure_union_ne_top (haccf n) hgf), hU]
        exact V.add_mem ih (hf (n + 1) hgf)
    exact indicatorConstLp_mem_of_monotone V hV _ haccm haccf
      Set.monotone_accumulate _ h
      (by rw [Set.iUnion_accumulate, Set.iUnion_inter]) haccV

/-- A closed subspace containing all bounded interval indicators is spatial L²;
this is the step-function density used in [BI-2.1]. -/
theorem eq_top_of_interval_indicator_mem
    (V : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))) (hV : IsClosed (V : Set (Lp ℝ 2 (volume :
      Measure ℝ))))
    (hgen : ∀ a b : ℝ, indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
      measure_Ioc_lt_top.ne (1 : ℝ) ∈ V) : V = ⊤ := by
  -- Exhaust each finite-measure set by its intersections with bounded intervals.
  have hind : ∀ (s : Set ℝ) (hs : MeasurableSet s) (hsf : volume s ≠ ∞),
      indicatorConstLp 2 hs hsf (1 : ℝ) ∈ V := by
    intro s hs hsf
    let t : ℕ → Set ℝ := fun n => s ∩ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1)
    have htm : ∀ n, MeasurableSet (t n) := fun n => hs.inter measurableSet_Ioc
    have htf : ∀ n, volume (t n) ≠ ∞ :=
      fun n => ne_top_of_le_ne_top hsf (measure_mono Set.inter_subset_left)
    have hmono : Monotone t := by
      intro m n hmn
      apply Set.inter_subset_inter_right
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      apply Ioc_subset_Ioc <;> linarith
    have hunion : ⋃ n, t n = s := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun n => Set.inter_subset_left
      · intro x hx
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        apply Set.mem_iUnion.mpr
        refine ⟨n, hx, ?_, ?_⟩
        · linarith [neg_abs_le x]
        · linarith [le_abs_self x]
    exact indicatorConstLp_mem_of_monotone V hV t htm htf hmono hs hsf hunion
      (fun n => indicatorConstLp_inter_interval_mem V hV hgen _ _ s hs (htf n))
  rw [eq_top_iff]
  rintro f -
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun f => f ∈ V) ?_ ?_ hV f
  · intro c s hs hsμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hc : indicatorConstLp 2 hs hsμ.ne c = c • indicatorConstLp 2 hs hsμ.ne (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hsμ.ne) (c := c),
        Lp.coeFn_smul c (indicatorConstLp 2 hs hsμ.ne (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hsμ.ne) (c := (1 : ℝ))]
        with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hc]
    exact V.smul_mem c (hind s hs hsμ.ne)
  · intro f g hf hg _ hfV hgV
    exact V.add_mem hfV hgV

/-- An inner-product preserving family on a dense linear span extends to an isometry;
this is the interval step-function extension in [BI-2.1]. -/
theorem exists_linearIsometry_of_inner_dense_span
    {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (j : ι → H) (v : ι → K)
    (hd : Dense (Submodule.span ℝ (Set.range j) : Set H))
    (hi : ∀ a b, inner ℝ (v a) (v b) = inner ℝ (j a) (j b)) :
    ∃ T : H →ₗᵢ[ℝ] K, ∀ a, T (j a) = v a := by
  classical
  -- Use the same finite coefficients on both families.
  let e := Finsupp.linearCombination ℝ j
  let f := Finsupp.linearCombination ℝ v
  have hinner (c d : ι →₀ ℝ) : inner ℝ (f c) (f d) = inner ℝ (e c) (e d) := by
    simp only [f, e, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, conj_trivial, hi]
  have hn (c : ι →₀ ℝ) : ‖f c‖ = ‖e c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using hinner c c
  have he : DenseRange e := by
    change Dense (Set.range e)
    rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact hd
  -- The norm equality makes the map well defined and gives its continuous extension.
  let T := f.extendOfIsometry he hn
  refine ⟨T, fun a => ?_⟩
  have heq := LinearMap.extendOfIsometry_eq f he hn (Finsupp.single a 1)
  simpa [T, e, f] using heq

/-- Completed measurability is preserved by L² limits, as used in [BI-2.1]. -/
theorem measurable_completed_of_tendsto_L2
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (m : MeasurableSpace Ω)
    (X : ℕ → Lp ℝ 2 P) (Y : Lp ℝ 2 P)
    (hm : ∀ n, Measurable[eventuallyMeasurableSpace m (ae P)] (X n : Ω → ℝ))
    (ht : Tendsto X atTop (𝓝 Y)) :
    Measurable[eventuallyMeasurableSpace m (ae P)] (Y : Ω → ℝ) := by
  let : MeasurableSpace Ω := mΩ
  -- A subsequence converges almost everywhere; its measurable limsup agrees with Y.
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hmeas := Measurable.limsup (fun n => hm (ns n))
  apply EventuallyMeasurable.congr (m := m) (l := ae P) hmeas
  filter_upwards [hns] with ω hω
  exact hω.limsup_eq.symm

/-- Centered Gaussian laws and completed measurability pass to L² limits; [BI-2.1]. -/
theorem gaussian_mean_measurable_of_tendsto_L2
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (m : MeasurableSpace Ω)
    (X : ℕ → Lp ℝ 2 P) (Y : Lp ℝ 2 P)
    (hg : ∀ n, HasGaussianLaw (X n : Ω → ℝ) P)
    (hz : ∀ n, Integrable (X n : Ω → ℝ) P ∧ (∫ ω, (X n : Ω → ℝ) ω ∂P) = 0)
    (hm : ∀ n, Measurable[eventuallyMeasurableSpace m (ae P)] (X n : Ω → ℝ))
    (ht : Tendsto X atTop (𝓝 Y)) :
    HasGaussianLaw (Y : Ω → ℝ) P ∧
      (Integrable (Y : Ω → ℝ) P ∧ (∫ ω, (Y : Ω → ℝ) ω ∂P) = 0) ∧
      Measurable[eventuallyMeasurableSpace m (ae P)] (Y : Ω → ℝ) := by
  let : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := (hg 0).isProbabilityMeasure
  refine ⟨hasGaussianLaw_of_tendsto_L2 P X Y hg ht,
    ⟨(Lp.memLp Y).integrable (by norm_num), ?_⟩,
    measurable_completed_of_tendsto_L2 P m X Y hm ht⟩
  -- Integration on a probability space is the continuous inner product with one.
  let one : Lp ℝ 2 P :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)
  have hi (Z : Lp ℝ 2 P) : (∫ ω, (Z : Ω → ℝ) ω ∂P) = inner ℝ one Z := by
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
  have hc : Continuous (fun Z : Lp ℝ 2 P => inner ℝ one Z) :=
    continuous_const.inner continuous_id
  rw [hi]
  apply tendsto_nhds_unique ((hc.tendsto Y).comp ht)
  have heq : (fun n => inner ℝ one (X n)) = fun _ => (0 : ℝ) := by
    funext n
    rw [← hi, (hz n).2]
  simpa only [Function.comp_def, heq] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end GaussianAnalysis
