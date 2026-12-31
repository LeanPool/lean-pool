/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P12L2Integral.BrownianIntegralL2

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.L2Aux
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.L2Exists

/-! # L2 -/

@[expose] public section

/-!
# Brownian integrals by L² completion

The elementary map extends uniquely to the closed ordinary time-probability
L² domain. This construction and its covariance identities supply the
completion steps in [BI-3.4a] and [BI-4.5], including singular covariance.
-/

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

example
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T) :
    brownianIntegralL2 hB i u =
      Classical.choose (show ∃ I :
          (elementaryIntegralDomain ℱ T P) →L[ℝ] Lp ℝ 2 P,
          ∀ (H : PredictableElementary ℱ T P)
            (f : elementaryIntegralDomain ℱ T P),
            (∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) →
            (I f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u from
        (existsUnique_brownianIntegralL2 hB i u).exists) := rfl

/-- Full characterization and uniqueness of the `L²` Brownian integral:
a continuous linear operator is the integral exactly when it agrees with
every elementary sum. This identifies the extension on its entire domain
in [BI-3.4a] and [BI-4.5]. -/
theorem brownianIntegralL2_characterization_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (I : (elementaryIntegralDomain ℱ T P) →L[ℝ] Lp ℝ 2 P) :
    I = brownianIntegralL2 hB i u ↔
      ∀ (H : PredictableElementary ℱ T P)
        (f : elementaryIntegralDomain ℱ T P),
        (∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) →
        (I f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u := by
  have h := existsUnique_brownianIntegralL2_provider hB i u
  have hc : ∀ (H : PredictableElementary ℱ T P)
      (f : elementaryIntegralDomain ℱ T P),
      (∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) →
      (brownianIntegralL2 hB i u f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u :=
    Classical.choose_spec h.exists
  constructor
  · intro hI
    rw [hI]
    exact hc
  · intro hI
    exact h.unique hI hc

/-- On every elementary input the extended integral agrees almost surely
with the literal clipped Brownian sum. This is the step-approximation
identification in [BI-3.4a] and [BI-4.5]. -/
theorem brownianIntegralL2_elementary_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (H : PredictableElementary ℱ T P)
    (f : elementaryIntegralDomain ℱ T P)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) :
    (brownianIntegralL2 hB i u f : Ω → ℝ) =ᵐ[P]
      H.brownianSum B i u := by
  exact (brownianIntegralL2_characterization_provider hB i u
    (brownianIntegralL2 hB i u)).mp rfl H f hf

/-- The Brownian integral preserves real linear combinations as an equality
of `L²(P)` classes. This is the linearity used in [BI-3.4a] and when
integrating Brownian differences in [BI-4.5]. -/
theorem brownianIntegralL2_linear_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (c d : ℝ) (f g : elementaryIntegralDomain ℱ T P) :
    brownianIntegralL2 hB i u (c • f + d • g) =
      c • brownianIntegralL2 hB i u f +
        d • brownianIntegralL2 hB i u g := by
  exact map_add _ _ _ |>.trans (congrArg₂ (· + ·) (map_smul _ c f) (map_smul _ d g))

/-- The `L²` bound for the Brownian integral is uniform over deterministic
endpoints. The bound uses ordinary time-probability `L²`, even if the
coordinate variance is zero. It controls approximation errors in
[BI-3.4a] and [BI-4.5]. -/
theorem norm_brownianIntegralL2_le_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (f : elementaryIntegralDomain ℱ T P) :
    ‖brownianIntegralL2 hB i u f‖ ≤ Real.sqrt (a i i) * ‖f‖ := by
  have : IsProbabilityMeasure P := hB.probability
  have heq : brownianIntegralL2 hB i u = brownianIntegralExtension hB i u :=
    brownianIntegralExtension_unique hB i u _
      ((brownianIntegralL2_characterization_provider hB i u _).mp rfl)
  rw [heq]
  exact LinearMap.norm_extendOfNorm_apply_le denseRange_elementaryDomainInclusion
    (Real.sqrt (a i i)) (norm_elementaryIntegralLinear_le hB i u) f

/-- Time-probability `L²` approximation gives convergence of Brownian
integrals in `L²(P)` at every deterministic endpoint. This is the completion
passage used before taking continuous versions in [BI-3.4a] and before
integrating stopped integrands in [BI-4.5]. -/
theorem tendsto_brownianIntegralL2_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (f : ℕ → elementaryIntegralDomain ℱ T P)
    (g : elementaryIntegralDomain ℱ T P) (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => brownianIntegralL2 hB i u (f n)) atTop
      (𝓝 (brownianIntegralL2 hB i u g)) := by
  exact (brownianIntegralL2 hB i u).continuous.tendsto g |>.comp hf

private theorem brownianIntegralL2_inner_cross
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i j : ι)
    (s t : Set.Iic T) (f g : elementaryIntegralDomain ℱ T P) :
    letI := hB.probability
    inner ℝ (brownianIntegralL2 hB i s f) (brownianIntegralL2 hB j t g) =
      a i j * inner ℝ (restrictElementaryDomain (min s t) f)
        (restrictElementaryDomain (min s t) g) := by
  have : IsProbabilityMeasure P := hB.probability
  obtain ⟨H, v, hv, hvlim⟩ := (mem_elementaryIntegralDomain_iff_provider f.val).mp f.property
  obtain ⟨K, w, hw, hwlim⟩ := (mem_elementaryIntegralDomain_iff_provider g.val).mp g.property
  let F : ℕ → elementaryIntegralDomain ℱ T P := fun n =>
    elementaryDomainInclusion ⟨v n, H n, hv n⟩
  let G : ℕ → elementaryIntegralDomain ℱ T P := fun n =>
    elementaryDomainInclusion ⟨w n, K n, hw n⟩
  have hF : Tendsto F atTop (𝓝 f) := tendsto_subtype_rng.mpr hvlim
  have hG : Tendsto G atTop (𝓝 g) := tendsto_subtype_rng.mpr hwlim
  -- Both sides are continuous bilinear expressions on ordinary L² classes.
  have hleft := (tendsto_brownianIntegralL2_provider hB i s F f hF).inner (𝕜 := ℝ)
    (tendsto_brownianIntegralL2_provider hB j t G g hG)
  have hright := ((restrictElementaryDomain (min s t)).continuous.tendsto f |>.comp hF).inner (𝕜
    := ℝ)
    ((restrictElementaryDomain (min s t)).continuous.tendsto g |>.comp hG)
  have heq (n : ℕ) :
      inner ℝ (brownianIntegralL2 hB i s (F n)) (brownianIntegralL2 hB j t (G n)) =
        a i j * inner ℝ (restrictElementaryDomain (min s t) (F n))
          (restrictElementaryDomain (min s t) (G n)) := by
    rw [(real_L2_inner_eq_integral_mul _ _).2, (real_L2_inner_eq_integral_mul _ _).2]
    have hμ := timeProbabilityMeasure_mono (P := P) (min s t).property
    have htime : (∫ z, restrictElementaryDomain (min s t) (F n) z *
        restrictElementaryDomain (min s t) (G n) z ∂timeProbabilityMeasure (min s t).val P) =
        ∫ z, (H n).process z.1 z.2 * (K n).process z.1 z.2
          ∂timeProbabilityMeasure (min s t).val P := by
      apply integral_congr_ae
      filter_upwards [restrictElementaryDomain_ae (min s t) (F n),
        restrictElementaryDomain_ae (min s t) (G n), ae_mono hμ (hv n), ae_mono hμ (hw n)]
        with z hz h'z hvz hwz
      change restrictElementaryDomain (min s t) (F n) z = v n z at hz
      change restrictElementaryDomain (min s t) (G n) z = w n z at h'z
      rw [hz, h'z, hvz, hwz]
    rw [htime]
    calc
      _ = ∫ ω, (H n).brownianSum B i s ω * (K n).brownianSum B j t ω ∂P := by
        apply integral_congr_ae
        filter_upwards [brownianIntegralL2_elementary_provider hB i s (H n) (F n) (hv n),
          brownianIntegralL2_elementary_provider hB j t (K n) (G n) (hw n)] with ω hi hj
        rw [hi, hj]
      _ = _ := (integral_brownianSum_mul_endpoints hB i j (H n) (K n) s t).2.2
  exact tendsto_nhds_unique hleft ((tendsto_const_nhds.mul hright).congr' (Eventually.of_forall (fun
    n => (heq n).symm)))

/-- Cross-coordinate covariance of two Brownian integrals, including
different deterministic endpoints. Both integrands may depend on the entire
specified filtration. A zero covariance entry therefore gives orthogonality
without independence of the integrals, as required in [BI-4.5]; the general
covariance form is used in [BI-3.4a]. All products are integrable. -/
theorem brownianIntegralL2_cross_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i j : ι)
    (s t : Set.Iic T) (f g : elementaryIntegralDomain ℱ T P) :
    Integrable (fun ω =>
      brownianIntegralL2 hB i s f ω * brownianIntegralL2 hB j t g ω) P ∧
      Integrable (fun z => f.val z * g.val z)
        (timeProbabilityMeasure (min s t).val P) ∧
      (∫ ω, brownianIntegralL2 hB i s f ω *
        brownianIntegralL2 hB j t g ω ∂P) =
        a i j * ∫ z, f.val z * g.val z
          ∂timeProbabilityMeasure (min s t).val P := by
  have : IsProbabilityMeasure P := hB.probability
  have hμ := timeProbabilityMeasure_mono (P := P) (min s t).property
  refine ⟨(Lp.memLp _).integrable_mul (Lp.memLp _),
    ((Lp.memLp f.val).mono_measure hμ).integrable_mul ((Lp.memLp g.val).mono_measure hμ), ?_⟩
  rw [← (real_L2_inner_eq_integral_mul _ _).2, brownianIntegralL2_inner_cross hB i j s t f g,
    (real_L2_inner_eq_integral_mul _ _).2]
  congr 1
  apply integral_congr_ae
  filter_upwards [restrictElementaryDomain_ae (min s t) f,
    restrictElementaryDomain_ae (min s t) g] with z hf hg
  rw [hf, hg]

/-- The Brownian `L²` isometry at each endpoint, with the coordinate
variance rate as its coefficient. Both squared integrands are integrable.
The time integral uses the original `L²` representative under the smaller
time measure. This is the isometry in [BI-3.4a] and [BI-4.5]. -/
theorem brownianIntegralL2_isometry_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (f : elementaryIntegralDomain ℱ T P) :
    Integrable (fun ω => (brownianIntegralL2 hB i u f ω) ^ 2) P ∧
      Integrable (fun z => (f.val z) ^ 2) (timeProbabilityMeasure u.val P) ∧
      (∫ ω, (brownianIntegralL2 hB i u f ω) ^ 2 ∂P) =
        a i i * ∫ z, (f.val z) ^ 2 ∂timeProbabilityMeasure u.val P := by
  have : IsProbabilityMeasure P := hB.probability
  have hμ := timeProbabilityMeasure_mono (P := P) u.property
  obtain ⟨_, _, heq⟩ := brownianIntegralL2_cross_provider hB i i u u f f
  refine ⟨(Lp.memLp _).integrable_sq, ((Lp.memLp f.val).mono_measure hμ).integrable_sq, ?_⟩
  simpa only [min_self, sq] using heq

/-- Every Brownian `L²` integral is integrable and has mean zero.
This supplies the expectation step in the Itô and density calculations of
[BI-3.4a] and [BI-4.5]. -/
theorem integral_brownianIntegralL2_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (f : elementaryIntegralDomain ℱ T P) :
    Integrable (brownianIntegralL2 hB i u f : Ω → ℝ) P ∧
      (∫ ω, brownianIntegralL2 hB i u f ω ∂P) = 0 := by
  have : IsProbabilityMeasure P := hB.probability
  let one : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  have hone := (memLp_const (1 : ℝ) : MemLp (fun _ : Ω => (1 : ℝ)) 2 P).coeFn_toLp
  have hconvert (v : Lp ℝ 2 P) : inner ℝ v one = ∫ ω, v ω ∂P := by
    rw [(real_L2_inner_eq_integral_mul _ _).2]
    apply integral_congr_ae
    filter_upwards [hone] with ω hω
    change one ω = 1 at hω
    rw [hω, mul_one]
  have hz : ∀ g : elementaryIntegralDomain ℱ T P,
      inner ℝ (brownianIntegralL2 hB i u g) one = 0 := by
    intro g
    refine denseRange_elementaryDomainInclusion.induction_on
      (p := fun v : elementaryIntegralDomain ℱ T P =>
        inner ℝ (brownianIntegralL2 hB i u v) one = (0 : ℝ)) g ?_ ?_
    · exact isClosed_eq
        ((brownianIntegralL2 hB i u).continuous.inner (𝕜 := ℝ) continuous_const) continuous_const
    intro v
    rw [hconvert]
    calc
      _ = ∫ ω, (elementaryRepresentation v).brownianSum B i u ω ∂P :=
        integral_congr_ae (brownianIntegralL2_elementary_provider hB i u
          (elementaryRepresentation v) (elementaryDomainInclusion v) (elementaryRepresentation_ae
            v))
      _ = 0 := ((elementaryRepresentation v).integral_brownianSum_provider hB i u).2
  exact ⟨(Lp.memLp _).integrable one_le_two, (hconvert _).symm.trans (hz f)⟩

/-- Covariance of integrals against two Brownian coordinate differences.
For independent variance-one coordinates, equal pairs have coefficient two
and disjoint pairs have coefficient zero. The integrands can observe all
coordinates and can differ; P14 supplies the stopped-domain inputs for the
variance-two isometry and orthogonality in [BI-4.5]. The same identity handles
Brownian differences in [BI-3.4a]. All products are integrable. -/
theorem brownianIntegralL2_difference_cross_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i j k l : ι)
    (s t : Set.Iic T) (f g : elementaryIntegralDomain ℱ T P) :
    Integrable (fun ω =>
      (brownianIntegralL2 hB i s f ω - brownianIntegralL2 hB j s f ω) *
      (brownianIntegralL2 hB k t g ω - brownianIntegralL2 hB l t g ω)) P ∧
      Integrable (fun z => f.val z * g.val z)
        (timeProbabilityMeasure (min s t).val P) ∧
      (∫ ω,
        (brownianIntegralL2 hB i s f ω - brownianIntegralL2 hB j s f ω) *
        (brownianIntegralL2 hB k t g ω - brownianIntegralL2 hB l t g ω) ∂P) =
        (a i k - a i l - a j k + a j l) *
          ∫ z, f.val z * g.val z
            ∂timeProbabilityMeasure (min s t).val P := by
  obtain ⟨hik, htime, eik⟩ := brownianIntegralL2_cross_provider hB i k s t f g
  obtain ⟨hil, _, eil⟩ := brownianIntegralL2_cross_provider hB i l s t f g
  obtain ⟨hjk, _, ejk⟩ := brownianIntegralL2_cross_provider hB j k s t f g
  obtain ⟨hjl, _, ejl⟩ := brownianIntegralL2_cross_provider hB j l s t f g
  -- Expand the two differences into the four coordinate covariances.
  have hexpand : (fun ω =>
      (brownianIntegralL2 hB i s f ω - brownianIntegralL2 hB j s f ω) *
      (brownianIntegralL2 hB k t g ω - brownianIntegralL2 hB l t g ω)) =
      (fun ω => ((brownianIntegralL2 hB i s f ω * brownianIntegralL2 hB k t g ω -
        brownianIntegralL2 hB i s f ω * brownianIntegralL2 hB l t g ω) -
        brownianIntegralL2 hB j s f ω * brownianIntegralL2 hB k t g ω) +
        brownianIntegralL2 hB j s f ω * brownianIntegralL2 hB l t g ω) := by
    ext ω; ring
  rw [hexpand]
  refine ⟨((hik.sub hil).sub hjk).add hjl, htime, ?_⟩
  have hsub := hik.sub hil
  simp only [Pi.sub_def] at hsub
  have hsub2 := hsub.sub hjk
  simp only [Pi.sub_def] at hsub2
  rw [integral_add hsub2 hjl, integral_sub hsub hjk, integral_sub hik hil, eik, eil, ejk, ejl]
  ring

end PathLaws
end
