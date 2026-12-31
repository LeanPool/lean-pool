/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A3JointRepresentative.BasisPartialSum
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A3JointRepresentative.BasisSeriesRepresentative

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.Defs
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.JointRepresentativeAux
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Joint representatives of Gaussian pairings and bounded operators

General measurable-version statements used in BI-3.1, BI-4.1, BI-4.3,
BI-5.2 and BI-6.1. The representative is defined by its ordered basis series.
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

section Series

variable {H Ω ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Encodable ι]





example (b : HilbertBasis ι ℝ H) (W : H → Ω → ℝ)
    (n : ℕ) (h : H) (ω : Ω) :
    basisPartialSum b W n h ω =
      ∑ m ∈ Finset.range n,
        match Encodable.decode₂ ι m with
        | none => 0
        | some i => inner ℝ (b i) h * W (b i) ω := by
  rfl

example (b : HilbertBasis ι ℝ H) (W : H → Ω → ℝ)
    (h : H) (ω : Ω) :
    basisSeriesRepresentative b W h ω =
      (by
        classical
        exact
          if hc : ∃ l : ℝ,
              Tendsto
                (fun n =>
                  ∑ m ∈ Finset.range n,
                    match Encodable.decode₂ ι m with
                    | none => 0
                    | some i => inner ℝ (b i) h * W (b i) ω)
                atTop (𝓝 l)
          then Classical.choose hc
          else 0) := by
  rfl

/-- A centered isonormal process determines a unique linear isometry into
`L²`, with the original random variables as representatives.
Used in BI-3.1 and BI-5.2. -/
theorem IsIsonormalProcess.exists_linearIsometry_provider
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) :
    ∃! T : H →ₗᵢ[ℝ] Lp ℝ 2 P,
      ∀ h, (T h : Ω → ℝ) =ᵐ[P] W h := by
  -- The second-moment identity puts each evaluation in L².
  have hmem (h : H) : MemLp (W h) 2 P := by
    apply (memLp_two_iff_integrable_sq (hW.1 h).aestronglyMeasurable).mpr
    simpa only [pow_two] using (hW.2.2.2.2 h h).1
  let L : H →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun h => (hmem h).toLp (W h)
      map_add' := by
        intro h g
        apply Lp.ext
        filter_upwards [(hmem (h + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem h).toLp (W h)) ((hmem g).toLp (W g)),
          (hmem h).coeFn_toLp, (hmem g).coeFn_toLp,
          hW.2.2.2.1 1 1 h g] with ω hsum hadd hh hg hlin
        simpa only [one_smul, one_mul, Pi.add_apply, hsum, hadd, hh, hg] using hlin
      map_smul' := by
        intro c h
        apply Lp.ext
        filter_upwards [(hmem (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem h).toLp (W h)), (hmem h).coeFn_toLp,
          hW.2.2.2.1 c 0 h h] with ω hsmul hcoe hh hlin
        simpa only [RingHom.id_apply, zero_smul, add_zero, zero_mul,
          Pi.smul_apply, smul_eq_mul, hsmul, hcoe, hh] using hlin }
  -- The covariance identity says that this linear map preserves inner products.
  have hinner (h g : H) : inner ℝ (L h) (L g) = inner ℝ h g := by
    rw [L2.inner_def]
    calc
      _ = ∫ ω, W h ω * W g ω ∂P := by
        apply integral_congr_ae
        filter_upwards [(hmem h).coeFn_toLp, (hmem g).coeFn_toLp] with ω hh hg
        change inner ℝ ((hmem h).toLp (W h) ω) ((hmem g).toLp (W g) ω) = _
        simp only [hh, hg, Real.inner_apply]
      _ = _ := (hW.2.2.2.2 h g).2
  let T := L.isometryOfInner hinner
  refine ⟨T, fun h => (hmem h).coeFn_toLp, ?_⟩
  -- Representatives determine their L² equivalence classes uniquely.
  intro S hS
  ext h
  exact (hS h).trans ((hmem h).coeFn_toLp).symm

/-- The basis-series representative is jointly measurable whenever its
basis coordinates are measurable. Used in BI-3.1. -/
theorem measurable_basisSeriesRepresentative_provider
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]
    (b : HilbertBasis ι ℝ H) (W : H → Ω → ℝ)
    (hW : ∀ i, Measurable (W (b i))) :
    Measurable
      (fun z : H × Ω => basisSeriesRepresentative b W z.1 z.2) := by
  classical
  -- Each finite basis sum is jointly measurable.
  have hpartial (n : ℕ) :
      Measurable (fun z : H × Ω => basisPartialSum b W n z.1 z.2) := by
    unfold basisPartialSum
    apply Finset.measurable_sum
    intro m _
    cases Encodable.decode₂ ι m with
    | none => exact measurable_const
    | some i =>
      exact ((continuous_const.inner continuous_id).measurable.comp measurable_fst).mul
        ((hW i).comp measurable_snd)
  -- Restrict to the measurable convergence set before taking the limit.
  let C := {z : H × Ω | ∃ l : ℝ,
    Tendsto (fun n => basisPartialSum b W n z.1 z.2) atTop (𝓝 l)}
  have hC : MeasurableSet C := measurableSet_exists_tendsto hpartial
  apply measurable_of_restrict_of_restrict_compl hC
  · apply measurable_of_tendsto_metrizable (fun n =>
      (hpartial n).comp measurable_subtypeVal)
    apply tendsto_pi_nhds.mpr
    intro z
    have hz : ∃ l : ℝ,
        Tendsto (fun n => basisPartialSum b W n z.val.1 z.val.2) atTop (𝓝 l) := z.property
    change Tendsto (fun n => basisPartialSum b W n z.val.1 z.val.2) atTop
      (𝓝 (basisSeriesRepresentative b W z.val.1 z.val.2))
    unfold basisSeriesRepresentative
    rw [dite_eq_left hz]
    exact Classical.choose_spec hz
  · have hzero : (fun z : {z // z ∉ C} => basisSeriesRepresentative b W z.val.1 z.val.2) =
        fun _ => (0 : ℝ) := by
      funext z
      exact dite_eq_right z.property
    change Measurable (fun z : {z // z ∉ C} =>
      basisSeriesRepresentative b W z.val.1 z.val.2)
    rw [hzero]
    exact measurable_const

/-- For each fixed Hilbert test, the ordered basis sums converge almost
surely and in `L²` to the isonormal evaluation.
Used in BI-3.1, BI-4.1, BI-4.3 and BI-5.2. -/
theorem basisSeriesRepresentative_spec_provider
    [MeasurableSpace Ω]
    (P : Measure Ω) (b : HilbertBasis ι ℝ H)
    (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W) (h : H) :
    (∀ᵐ ω ∂P,
      Tendsto (fun n => basisPartialSum b W n h ω)
        atTop (𝓝 (W h ω))) ∧
    Tendsto
      (fun n =>
        eLpNorm (fun ω => basisPartialSum b W n h ω - W h ω) 2 P)
      atTop (𝓝 0) ∧
    basisSeriesRepresentative b W h =ᵐ[P] W h := by
  classical
  have := hW.2.1.isProbabilityMeasure
  obtain ⟨T, hT, _⟩ := hW.exists_linearIsometry_provider P W
  -- Reindex the Hilbert expansion using the approved encoding.
  let v (m : ℕ) : H := match Encodable.decode₂ ι m with
    | none => 0
    | some i => inner ℝ (b i) h • b i
  have hvsum : HasSum v h := by
    apply ((@Encodable.encode_injective ι _).hasSum_iff (fun m hm => ?_)).mp
    · have heq : v ∘ Encodable.encode = fun i => b.repr h i • b i := by
        funext i
        simp only [Function.comp_apply, v, Encodable.decode₂_encode, b.repr_apply_apply]
      rw [heq]
      exact b.hasSum_repr h
    · have hd : Encodable.decode₂ ι m = none := by
        exact Option.eq_none_iff_forall_not_mem.mpr fun i hi =>
          hm ⟨i, Encodable.mem_decode₂.mp hi⟩
      simp only [v, hd]
  have hvorth : Pairwise (fun m n => inner ℝ (v m) (v n) = 0) := by
    intro m n hmn
    cases hm : Encodable.decode₂ ι m with
    | none => simp only [v, hm, inner_zero_left]
    | some i =>
      cases hn : Encodable.decode₂ ι n with
      | none => simp only [v, hn, inner_zero_right]
      | some j =>
        have hij : i ≠ j := by
          intro heq
          apply hmn
          exact (Encodable.decode₂_eq_some.mp hm).symm.trans
            (heq ▸ Encodable.decode₂_eq_some.mp hn)
        simp only [v, hm, hn, real_inner_smul_left, inner_smul_right,
          b.orthonormal.inner_eq_zero hij, mul_zero]
  -- The scalar partial sums represent the images of the finite Hilbert sums.
  have hterm (m : ℕ) : W (v m) =ᵐ[P] fun ω =>
      match Encodable.decode₂ ι m with
      | none => 0
      | some i => inner ℝ (b i) h * W (b i) ω := by
    cases hd : Encodable.decode₂ ι m with
    | none =>
      filter_upwards [hW.2.2.2.1 0 0 (0 : H) 0] with ω hω
      simpa only [v, hd, zero_smul, zero_add, zero_mul] using hω
    | some i =>
      filter_upwards [hW.2.2.2.1 (inner ℝ (b i) h) 0 (b i) 0] with ω hω
      simpa only [v, hd, zero_smul, add_zero, zero_mul] using hω
  have hpartial (n : ℕ) :
      (T (∑ m ∈ Finset.range n, v m) : Ω → ℝ) =ᵐ[P] basisPartialSum b W n h := by
    have hs := hW.sum_ae (Finset.range n) (fun _ => (1 : ℝ)) v
    simp only [one_smul, one_mul] at hs
    apply (hT _).trans
    apply hs.trans
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    exact Finset.sum_congr rfl (fun m _ => hω m)
  have hnorm (x : H) : eLpNorm (W x) 2 P = ENNReal.ofReal ‖x‖ := by
    rw [← eLpNorm_congr_ae (hT x), ← Lp.eNorm_def]
    change (‖T x‖₊ : ℝ≥0∞) = _
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, T.norm_map]
  have hdifference (n : ℕ) :
      (fun ω => basisPartialSum b W n h ω - W h ω) =ᵐ[P]
        W ((∑ m ∈ Finset.range n, v m) - h) := by
    have hs := hpartial n
    filter_upwards [hs, hT h, hT ((∑ m ∈ Finset.range n, v m) - h),
      Lp.coeFn_sub (T (∑ m ∈ Finset.range n, v m)) (T h)] with ω hn hh hd hsub
    rw [map_sub] at hd
    rw [← hn, ← hh, ← hd, hsub]
    rfl
  have hL2 : Tendsto
      (fun n => eLpNorm (fun ω => basisPartialSum b W n h ω - W h ω) 2 P)
      atTop (𝓝 0) := by
    have heq : (fun n => eLpNorm (fun ω => basisPartialSum b W n h ω - W h ω) 2 P) =
        fun n => ENNReal.ofReal ‖(∑ m ∈ Finset.range n, v m) - h‖ := by
      funext n
      rw [eLpNorm_congr_ae (hdifference n), hnorm]
    rw [heq]
    have ht := (tendsto_norm_sub_self h).comp hvsum.tendsto_sum_nat
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht
  -- The L² bound supplies the bounded-martingale hypothesis.
  obtain ⟨C, hC⟩ := (hvsum.tendsto_sum_nat.cauchySeq.isBounded_range).exists_norm_le
  have hbdd (n : ℕ) :
      eLpNorm (fun ω => ∑ m ∈ Finset.range n, W (v m) ω) 1 P ≤
        (Real.toNNReal C : ℝ≥0∞) := by
    have hs := hW.sum_ae (Finset.range n) (fun _ => (1 : ℝ)) v
    simp only [one_smul, one_mul] at hs
    calc
      _ ≤ eLpNorm (fun ω => ∑ m ∈ Finset.range n, W (v m) ω) 2 P :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ = ENNReal.ofReal ‖∑ m ∈ Finset.range n, v m‖ := by
        rw [← eLpNorm_congr_ae hs, hnorm]
      _ ≤ _ := by
        exact ENNReal.ofReal_le_ofReal (hC _ (Set.mem_range_self n))
  have hae := hW.ae_exists_tendsto_orthogonal_sum P W v hvorth (Real.toNNReal C) hbdd
  have hversions : ∀ᵐ ω ∂P, ∀ n,
      (∑ m ∈ Finset.range n, W (v m) ω) = basisPartialSum b W n h ω := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    exact Finset.sum_congr rfl (fun m _ => hω m)
  have hrep : ∀ᵐ ω ∂P,
      Tendsto (fun n => basisPartialSum b W n h ω)
        atTop (𝓝 (basisSeriesRepresentative b W h ω)) := by
    filter_upwards [hae, hversions] with ω hω hvω
    obtain ⟨l, hl⟩ := hω
    have hl' : Tendsto (fun n => basisPartialSum b W n h ω) atTop (𝓝 l) := by
      simpa only [hvω] using hl
    have hex : ∃ l : ℝ, Tendsto (fun n => basisPartialSum b W n h ω) atTop (𝓝 l) := ⟨l, hl'⟩
    unfold basisSeriesRepresentative
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  -- Uniqueness of the limit in measure identifies the martingale limit.
  have hmeas (n : ℕ) : AEStronglyMeasurable (basisPartialSum b W n h) P := by
    exact (Lp.aestronglyMeasurable _).congr (hpartial n)
  have heq : basisSeriesRepresentative b W h =ᵐ[P] W h :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae hmeas hrep)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL2)
  refine ⟨?_, hL2, heq⟩
  filter_upwards [hrep, heq] with ω hlim hω
  rwa [hω] at hlim

/-- The measurable basis-series representative remains isonormal, with the
same fixed-test random variables, as used in [BI-3.1] and [BI-4.3]. -/
theorem isIsonormalProcess_basisSeriesRepresentative {H Ω ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W)
    (b : HilbertBasis ι ℝ H) :
    IsIsonormalProcess P (basisSeriesRepresentative b W) := by
  have hm := measurable_basisSeriesRepresentative_provider b W (fun i => hW.1 (b i))
  -- Fixed-test agreement transfers the isonormal structure to the measurable series.
  apply IsIsonormalProcess.congr P W _ hW
  · intro f
    exact hm.of_uncurry_left
  · intro f
    exact (basisSeriesRepresentative_spec_provider P b W hW f).2.2

/-- Sectionwise agreement of jointly measurable versions gives agreement
on the parameter-noise product and for almost every parameter in almost
every environment. Used in BI-4.1, BI-4.3 and BI-5.2. -/
theorem basisSeriesRepresentative_comp_eq_ae_provider
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ]
    (P : Measure Ω) (b : HilbertBasis ι ℝ H)
    (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (k : A → H) (hk : Measurable k)
    (q : A × Ω → ℝ) (hq : Measurable q)
    (hsection : ∀ᵐ a ∂μ,
      (fun ω => q (a, ω)) =ᵐ[P] W (k a)) :
    (fun z : A × Ω =>
      basisSeriesRepresentative b W (k z.1) z.2) =ᵐ[μ.prod P] q ∧
    (∀ᵐ ω ∂P, ∀ᵐ a ∂μ,
      basisSeriesRepresentative b W (k a) ω = q (a, ω)) := by
  have := hW.2.1.isProbabilityMeasure
  -- Both versions are jointly measurable, so sectionwise agreement passes to the product.
  have hm := (measurable_basisSeriesRepresentative_provider b W (fun i => hW.1 (b i))).comp
    ((hk.comp measurable_fst).prodMk measurable_snd)
  have hset := measurableSet_eq_fun hm hq
  have hsections : ∀ᵐ a ∂μ,
      (fun ω => basisSeriesRepresentative b W (k a) ω) =ᵐ[P] fun ω => q (a, ω) := by
    filter_upwards [hsection] with a ha
    exact (basisSeriesRepresentative_spec_provider P b W hW (k a)).2.2.trans ha.symm
  exact ⟨(Measure.ae_prod_iff_ae_ae hset).mpr hsections, (Measure.ae_ae_comm hset).mp hsections⟩

/-- Finite linearity holds on the parameter-noise product and in the
environment-first order. Used for the swap in BI-4.1 and the Gaussian
decompositions in BI-4.3 and BI-5.2. -/
theorem basisSeriesRepresentative_sum_comp_ae_provider
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ]
    (P : Measure Ω) (b : HilbertBasis ι ℝ H)
    (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ) (c : A → Fin n → ℝ) (k : A → Fin n → H)
    (hc : ∀ i, Measurable (fun a => c a i))
    (hk : ∀ i, Measurable (fun a => k a i)) :
    (∀ᵐ z ∂μ.prod P,
      basisSeriesRepresentative b W
          (∑ i, c z.1 i • k z.1 i) z.2 =
        ∑ i, c z.1 i *
          basisSeriesRepresentative b W (k z.1 i) z.2) ∧
    (∀ᵐ ω ∂P, ∀ᵐ a ∂μ,
      basisSeriesRepresentative b W (∑ i, c a i • k a i) ω =
        ∑ i, c a i * basisSeriesRepresentative b W (k a i) ω) := by
  have := hW.2.1.isProbabilityMeasure
  have : SeparableSpace H := by
    apply isSeparable_univ_iff.mp
    have hs := ((Set.countable_range b).isSeparable.span (R := ℝ)).closure
    rwa [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] at hs
  have hrepmeas : Measurable (fun z : H × Ω => basisSeriesRepresentative b W z.1 z.2) :=
    measurable_basisSeriesRepresentative_provider b W (fun j => hW.1 (b j))
  -- The finite sum of jointly measurable representatives is another version of the sum.
  have hq : Measurable (fun z : A × Ω =>
      ∑ i, c z.1 i * basisSeriesRepresentative b W (k z.1 i) z.2) := by
    apply Finset.measurable_sum (f := fun (i : Fin n) (z : A × Ω) =>
      c z.1 i * basisSeriesRepresentative b W (k z.1 i) z.2) Finset.univ
    intro i _
    have hki : Measurable (fun z : A × Ω => (k z.1 i, z.2)) :=
      ((hk i).comp measurable_fst).prodMk measurable_snd
    have hri : Measurable (fun z : A × Ω => basisSeriesRepresentative b W (k z.1 i) z.2) :=
      by simpa only [Function.comp_def] using hrepmeas.comp hki
    have hci : Measurable (fun z : A × Ω => c z.1 i) := (hc i).comp measurable_fst
    exact hci.mul hri
  have hsum : Measurable (fun a => ∑ i, c a i • k a i) := by
    apply Finset.measurable_sum (f := fun (i : Fin n) a => c a i • k a i) Finset.univ
    intro i _
    exact (hc i).smul (hk i)
  apply basisSeriesRepresentative_comp_eq_ae_provider μ P b W hW _ hsum _ hq
  apply ae_of_all
  intro a
  have hlin := hW.sum_ae Finset.univ (c a) (k a)
  have hversions : ∀ᵐ ω ∂P, ∀ i,
      basisSeriesRepresentative b W (k a i) ω = W (k a i) ω :=
    ae_all_iff.mpr (fun i => (basisSeriesRepresentative_spec_provider P b W hW (k a i)).2.2)
  filter_upwards [hlin, hversions] with ω hω hvω
  rw [hω]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun x => c a i * x) (hvω i))

end Series

section Operators

variable {E F Ω : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [MeasurableSpace Ω]

/-- A bounded linear map from a separable normed space into `L²` has a
jointly strongly measurable representative, agreeing at every fixed input.
Used in BI-5.2 and BI-6.1. -/
theorem exists_jointly_measurable_representative_provider
    [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    [CompleteSpace F]
    (P : Measure Ω) (T : E →L[ℝ] Lp F 2 P) :
    ∃ r : E × Ω → F,
      StronglyMeasurable r ∧
      ∀ e, (fun ω => r (e, ω)) =ᵐ[P] (T e : Ω → F) := by
  -- Continuity on the separable parameter space gives strong measurability in L².
  exact exists_joint_l2_representative P T T.continuous.stronglyMeasurable

/-- Applying a bounded operator to an `L²` family gives a jointly
measurable product-space `L²` image with the operator norm bound.
Used for endpoint-indexed chaos terms in BI-6.1. -/
theorem exists_parameterized_l2_image_provider
    [CompleteSpace F]
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A)
    (P : Measure Ω) [SigmaFinite P]
    (T : E →L[ℝ] Lp F 2 P)
    (k : A → E) (hk : MemLp k 2 μ) :
    ∃ r : A × Ω → F,
      StronglyMeasurable r ∧
      MemLp r 2 (μ.prod P) ∧
      (∀ᵐ a ∂μ,
        (fun ω => r (a, ω)) =ᵐ[P] (T (k a) : Ω → F)) ∧
      eLpNorm r 2 (μ.prod P) ≤
        ENNReal.ofReal ‖T‖ * eLpNorm k 2 μ := by
  -- Choose a strongly measurable version of the L²-valued image family.
  have hmem : MemLp (T ∘ k) 2 μ := T.comp_memLp' hk
  let f := hmem.aestronglyMeasurable.mk (T ∘ k)
  have hf : StronglyMeasurable f := hmem.aestronglyMeasurable.stronglyMeasurable_mk
  obtain ⟨r, hr, hsections⟩ := exists_joint_l2_representative P f hf
  have hsection : ∀ᵐ a ∂μ,
      (fun ω => r (a, ω)) =ᵐ[P] (T (k a) : Ω → F) := by
    filter_upwards [hmem.aestronglyMeasurable.ae_eq_mk] with a ha
    simpa only [f, ← ha, Function.comp_apply] using hsections a
  have hn := eLpNorm_joint_l2_representative μ P (T ∘ k)
    hmem.aestronglyMeasurable r hr hsection
  -- Fubini identifies the product norm; the operator norm controls the image.
  refine ⟨r, hr, ?_, hsection, ?_⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    rw [hn]
    exact hmem.eLpNorm_lt_top
  · rw [hn]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmem.aestronglyMeasurable
      (ae_of_all _ (fun a => T.le_opNorm (k a))) 2

/-- A bounded operator into probability-space `L²` commutes with an
integrable parameter integral. All parameter and noise integrability
conclusions are included. Used in BI-5.2 and BI-6.1. -/
theorem integral_parameterized_image_ae_provider
    [CompleteSpace E] [CompleteSpace F]
    {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : E →L[ℝ] Lp F 2 P)
    (k : A → E) (hk : Integrable k μ)
    (r : A × Ω → F) (hr : StronglyMeasurable r)
    (hsection : ∀ᵐ a ∂μ,
      (fun ω => r (a, ω)) =ᵐ[P] (T (k a) : Ω → F)) :
    Integrable r (μ.prod P) ∧
    (∀ᵐ ω ∂P, Integrable (fun a => r (a, ω)) μ) ∧
    Integrable (fun ω => ∫ a, r (a, ω) ∂μ) P ∧
    MemLp (fun ω => ∫ a, r (a, ω) ∂μ) 2 P ∧
    (fun ω => ∫ a, r (a, ω) ∂μ) =ᵐ[P]
      (T (∫ a, k a ∂μ) : Ω → F) := by
  have hTk : Integrable (T ∘ k) μ := T.integrable_comp hk
  -- The probability-space L² bound controls the first absolute moments.
  have hsections : ∀ᵐ a ∂μ, Integrable (fun ω => r (a, ω)) P := by
    filter_upwards [hsection] with a ha
    exact (lp2_integrable_norm_bound P (T (k a))).1.congr ha.symm
  have houter : Integrable (fun a => ∫ ω, ‖r (a, ω)‖ ∂P) μ := by
    apply hTk.norm.mono' (hr.norm.integral_prod_right'.aestronglyMeasurable)
    filter_upwards [hsection] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun ω => norm_nonneg (r (a, ω))))]
    calc
      _ = ∫ ω, ‖(T (k a) : Ω → F) ω‖ ∂P := integral_congr_ae (ha.fun_comp norm)
      _ ≤ ‖T (k a)‖ := (lp2_integrable_norm_bound P (T (k a))).2
  have hrint : Integrable r (μ.prod P) :=
    (integrable_prod_iff hr.aestronglyMeasurable).mpr ⟨hsections, houter⟩
  have hg : Integrable (fun ω => ∫ a, r (a, ω) ∂μ) P := hrint.integral_prod_right
  -- Eventwise noise integration is continuous on L², so it commutes with T and the parameter
  -- integral.
  have heq : (fun ω => ∫ a, r (a, ω) ∂μ) =ᵐ[P]
      (T (∫ a, k a ∂μ) : Ω → F) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hg
      (lp2_integrable_norm_bound P (T (∫ a, k a ∂μ))).1
    intro s _ _
    obtain ⟨L, hL⟩ := exists_setIntegral_l2_clm (F := F) P s
    have hrs : Integrable r (μ.prod (P.restrict s)) :=
      hrint.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    calc
      _ = ∫ a, ∫ ω in s, r (a, ω) ∂P ∂μ :=
        (integral_integral_swap (f := fun a ω => r (a, ω))
          (μ := μ) (ν := P.restrict s) hrs).symm
      _ = ∫ a, L (T (k a)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hsection] with a ha
        rw [(hL (T (k a))).2]
        exact integral_congr_ae (ae_restrict_of_ae ha)
      _ = L (∫ a, T (k a) ∂μ) := L.integral_comp_comm hTk
      _ = L (T (∫ a, k a ∂μ)) := congrArg L (T.integral_comp_comm hk)
      _ = ∫ ω in s, (T (∫ a, k a ∂μ) : Ω → F) ω ∂P := (hL _).2
  -- The identified version inherits the L² membership of the operator image.
  exact ⟨hrint, hrint.prod_left_ae, hg, (Lp.memLp _).ae_eq heq.symm, heq⟩

end Operators

end GaussianAnalysis

end
