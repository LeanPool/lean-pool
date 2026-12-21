/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.TwoSided
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.LinearDriftPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.AffineBrownianPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.RescaleBrownianPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.GlueBrownianHalves
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.BrownianGrowthExponent
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.PolynomialBrownianEnvelope

/-! # Drifted laws aux -/

@[expose] public section

/-!
# Brownian law tools

General mathematics for H `thm:ocy`, `lem:int_Gamma`, `lem:pQscaling`,
Z `cor:Burke`, and R `B_poly`, `Mt_bdd`, `Beps_grow`.
The H A.1 reduction uses the independent sum and difference, followed by
finite-dimensional Gaussian deconvolution and continuous-path uniqueness.
Diffusivity `d` means variance per unit time: the source's Brownian amplitude
`c` corresponds to `d = c²`. All paths are pinned at zero.
No erratum applies. There are no open statement questions.
Providers for the approved Brownian law tools.
-/

open MeasureTheory ProbabilityTheory Set
open ENNReal NNReal

namespace PathLaws

universe u v

/-- Equality almost surely preserves the two-sided Brownian predicate;
the continuous-path adapter used in H `thm:ocy`. -/
theorem IsTwoSidedBrownianReal.congr_paths
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B B' : Ω → C(ℝ, ℝ)} (hB : IsTwoSidedBrownianReal B P)
    (h : B =ᵐ[P] B') : IsTwoSidedBrownianReal B' P := by
  have hp := hB.1.toIsPreBrownianReal.congr (fun t => h.mono fun ω hω => congrArg (fun w => w (t :
    ℝ)) hω)
  have hn := hB.2.1.toIsPreBrownianReal.congr (fun t => h.mono fun ω hω => congrArg (fun w => w (-(t
    : ℝ))) hω)
  refine ⟨⟨hp, Filter.Eventually.of_forall fun ω => (B' ω).continuous.comp NNReal.continuous_coe⟩,
    ⟨hn, Filter.Eventually.of_forall fun ω => (B' ω).continuous.comp NNReal.continuous_coe.neg⟩,
    hB.2.2.congr ?_ ?_⟩ <;> exact h.mono fun ω hω => by dsimp only; rw [hω]

/-- Changing the sign preserves standard Brownian motion, as used in
H `lem:int_Gamma`. -/
theorem IsTwoSidedBrownianReal.neg_paths
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ, ℝ)} (hB : IsTwoSidedBrownianReal B P) :
    IsTwoSidedBrownianReal (fun ω => -B ω) P := by
  exact ⟨hB.1.neg, hB.2.1.neg,
    hB.2.2.comp (φ := fun f : ℝ≥0 → ℝ => -f)
      (ψ := fun f : ℝ≥0 → ℝ => -f) (by fun_prop) (by fun_prop)⟩

/-- The variance-one zero-drift adapter reuses BI P2 without changing its
meaning; Z's Brownian environment supplies its left side. -/
theorem isTwoSidedBrownianReal_iff_drift_one_zero_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) :
    IsTwoSidedBrownianReal B P ↔
      is_two_sided_brownian_with_drift B P 1 0 := by
  have hz : linearDriftPath 0 = 0 := by ext x; simp [linearDriftPath]
  simp only [is_two_sided_brownian_with_drift, Real.sqrt_one, inv_one, hz,
    sub_zero, one_smul, zero_lt_one, true_and]

/-- Affine construction of a drifted Brownian path. H A.1/A.2 and the
Z-to-H reflection supply a standard path and a nonzero amplitude. -/
theorem is_two_sided_brownian_with_drift_affine_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (hB : IsTwoSidedBrownianReal B P) (σ m : ℝ) (hσ : σ ≠ 0) :
    is_two_sided_brownian_with_drift
      (fun ω => affineBrownianPath σ m (B ω)) P (σ ^ 2) m := by
  refine ⟨sq_pos_of_ne_zero hσ, ?_⟩
  simp only [affineBrownianPath, add_sub_cancel_right, Real.sqrt_sq_eq_abs, smul_smul]
  rcases lt_or_gt_of_ne hσ with hs | hs
  · have he : |σ|⁻¹ * σ = -1 := by rw [abs_of_neg hs]; field_simp
    simpa only [he, neg_one_smul] using hB.neg_paths
  · have he : |σ|⁻¹ * σ = 1 := by rw [abs_of_pos hs, inv_mul_cancel₀ hσ]
    simpa only [he, one_smul] using hB

/-- Undo standardization of the drifted path in H `thm:ocy`. -/
theorem brownian_drift_reconstruction
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m) (ω : Ω) :
    Real.sqrt d • ((Real.sqrt d)⁻¹ • (B ω - linearDriftPath m)) +
      linearDriftPath m = B ω := by
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hB.1).ne', one_smul,
    sub_add_cancel]

/-- Drifted Brownian paths are measurable random elements and pinned almost
surely. H A.1's queue input and Z `cor:Burke` supply the Brownian predicate. -/
theorem is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m) :
    AEMeasurable B P ∧ ∀ᵐ ω ∂P, B ω 0 = 0 := by
  obtain ⟨hm, hz⟩ := hB.2.aemeasurable_and_zero_provider
  have he := brownian_drift_reconstruction P B d m hB
  constructor
  · have hrec := (hm.const_smul (Real.sqrt d)).add_const (linearDriftPath m)
    change AEMeasurable (fun ω => Real.sqrt d • ((Real.sqrt d)⁻¹ •
      (B ω - linearDriftPath m)) + linearDriftPath m) P at hrec
    simpa only [he] using hrec
  · filter_upwards [hz] with ω hω
    have h := congrArg (fun w : C(ℝ, ℝ) => w 0) (he ω)
    change Real.sqrt d * (((Real.sqrt d)⁻¹ • (B ω - linearDriftPath m)) 0) + m * 0 = B ω 0 at h
    simpa only [hω, mul_zero, add_zero] using h.symm

/-- Identical diffusivity and drift determine the whole continuous-path law.
H A.1 uses this after recovering both Brownian outputs. -/
theorem identDistrib_two_sided_brownian_with_drift_provider
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (B : Ω → C(ℝ, ℝ))
    (B' : Ω' → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m)
    (hB' : is_two_sided_brownian_with_drift B' Q d m) :
    IdentDistrib B B' P Q := by
  have hi := hB.2.identDistrib_provider hB'.2
  have hc := hi.comp (u := fun w : C(ℝ, ℝ) => Real.sqrt d • w + linearDriftPath m)
    (by fun_prop)
  simpa only [Function.comp_def, brownian_drift_reconstruction P B d m hB,
    brownian_drift_reconstruction Q B' d m hB'] using hc

/-- Uniqueness half of H `thm:ocy`'s drifted Brownian input-law construction;
existence is supplied separately by a continuous Wiener-law construction. -/
theorem two_sided_brownian_with_drift_law_unique
    (d m : ℝ) (P Q : Measure C(ℝ, ℝ))
    (hP : is_two_sided_brownian_with_drift id P d m)
    (hQ : is_two_sided_brownian_with_drift id Q d m) : P = Q := by
  have h := identDistrib_two_sided_brownian_with_drift_provider P Q id id d m hP hQ
  simpa only [Measure.map_id] using h.map_eq

/-- Reanchoring preserves a drifted two-sided law. H `lem:pQscaling`'s law
adapters and Z `cor:Burke` use each deterministic corner separately. -/
theorem is_two_sided_brownian_with_drift_reanchor_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m) (a : ℝ) :
    is_two_sided_brownian_with_drift
      (fun ω => reanchorPath a (B ω)) P d m := by
  refine ⟨hB.1, ?_⟩
  have h := (hB.2.reanchor_provider a).1
  apply h.congr_paths
  apply Filter.Eventually.of_forall
  intro ω
  ext x
  change (Real.sqrt d)⁻¹ * (B ω (x + a) - m * (x + a)) -
      (Real.sqrt d)⁻¹ * (B ω a - m * a) =
    (Real.sqrt d)⁻¹ * (B ω (x + a) - B ω a - m * x)
  ring

/-- Translation preserves finite Gaussian laws; used in H A.1's drift adapter. -/
theorem has_gaussian_law_add_deterministic
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} {X : Ω → E}
    (hX : HasGaussianLaw X P) (c : E) :
    HasGaussianLaw (fun ω => X ω + c) P := by
  have := hX.isGaussian_map
  refine ⟨hX.aemeasurable.add_const c, ?_⟩
  change IsGaussian (P.map ((fun x : E => x + c) ∘ X))
  rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable]
  infer_instance

/-- Finite drifted Brownian evaluations are jointly Gaussian, with guarded
first and centered second moments. H A.1's deconvolution uses arbitrary
meshes, repeated points, and points on both sides of zero. -/
theorem is_two_sided_brownian_with_drift_finite_laws_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m)
    {ι : Type*} [Finite ι] (t : ι → ℝ) :
    HasGaussianLaw (fun ω i => B ω (t i)) P ∧
      (∀ i, Integrable (fun ω => B ω (t i)) P ∧
        (∫ ω, B ω (t i) ∂P) = m * t i) ∧
      ∀ i j,
        Integrable (fun ω =>
          (B ω (t i) - m * t i) * (B ω (t j) - m * t j)) P ∧
        (∫ ω, (B ω (t i) - m * t i) * (B ω (t j) - m * t j) ∂P) =
          d * twoSidedBrownianCovariance (t i) (t j) := by
  let : Fintype ι := Fintype.ofFinite ι
  let X := fun ω => (Real.sqrt d)⁻¹ • (B ω - linearDriftPath m)
  obtain ⟨hg, hm, hc⟩ := hB.2.finite_dimensional_laws_provider t
  have := hB.2.1.isGaussianProcess.isProbabilityMeasure
  have he (ω : Ω) (x : ℝ) : B ω x = Real.sqrt d * X ω x + m * x :=
    (congrArg (fun w : C(ℝ, ℝ) => w x)
      (brownian_drift_reconstruction P B d m hB ω)).symm
  have hcenter (ω : Ω) (x : ℝ) : B ω x - m * x = Real.sqrt d * X ω x := by
    rw [he]; ring
  have hvec := has_gaussian_law_add_deterministic (hg.fun_smul (Real.sqrt d)) (fun i => m * t i)
  have hgauss : HasGaussianLaw (fun ω i => B ω (t i)) P := by
    convert hvec using 1
    funext ω i
    exact he ω (t i)
  refine ⟨hgauss, fun i => ⟨(hgauss.eval i).integrable, ?_⟩, fun i j => ?_⟩
  · simp_rw [he]
    rw [integral_add ((hm i).1.const_mul _) (integrable_const _), integral_const_mul,
      (hm i).2, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
  · have hprod : (fun ω => (B ω (t i) - m * t i) * (B ω (t j) - m * t j)) =
        (fun ω => d * (X ω (t i) * X ω (t j))) := by
      funext ω
      rw [hcenter, hcenter]
      calc
        _ = (Real.sqrt d) ^ 2 * (X ω (t i) * X ω (t j)) := by ring
        _ = _ := by rw [Real.sq_sqrt hB.1.le]
    rw [hprod]
    exact ⟨(hc i j).1.const_mul d, by rw [integral_const_mul, (hc i j).2]⟩

/-- The drift/diffusivity adapter to BI P2's Gaussian characterization. Z
`cor:Burke` supplies Gaussian finite meshes by choosing a deterministic
corner to the left of the mesh; continuity is already part of the carrier.
This gives the full two-sided law needed in the H A.1 reduction. -/
theorem is_two_sided_brownian_with_drift_iff_gaussian_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ) (hd : 0 < d) :
    is_two_sided_brownian_with_drift B P d m ↔
      IsGaussianProcess (fun t ω => B ω t) P ∧
        (∀ t, Integrable (fun ω => B ω t) P ∧
          (∫ ω, B ω t ∂P) = m * t) ∧
        ∀ s t,
          Integrable (fun ω => (B ω s - m * s) * (B ω t - m * t)) P ∧
          (∫ ω, (B ω s - m * s) * (B ω t - m * t) ∂P) =
            d * twoSidedBrownianCovariance s t := by
  constructor
  · intro hB
    have hg : IsGaussianProcess (fun t ω => B ω t) P :=
      ⟨fun I => (is_two_sided_brownian_with_drift_finite_laws_provider P B d m hB
        (fun i : I => i.1)).1⟩
    refine ⟨hg, fun t => ?_, fun s t => ?_⟩
    · exact (is_two_sided_brownian_with_drift_finite_laws_provider P B d m hB
        (fun _ : Unit => t)).2.1 ()
    · exact (is_two_sided_brownian_with_drift_finite_laws_provider P B d m hB
        (fun i : Bool => if i then s else t)).2.2 true false
  · rintro ⟨hg, hm, hc⟩
    have := hg.isProbabilityMeasure
    let X := fun ω => (Real.sqrt d)⁻¹ • (B ω - linearDriftPath m)
    have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    have hsq : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ * d = 1 := by
      field_simp
      exact (Real.sq_sqrt hd.le).symm
    refine ⟨hd, isTwoSidedBrownianReal_iff_gaussian_provider.mpr ⟨?_, ?_, ?_⟩⟩
    · constructor
      intro I
      have ht := has_gaussian_law_add_deterministic (hg.hasGaussianLaw I) (fun i : I => -(m * i.1))
      convert ht.fun_smul (Real.sqrt d)⁻¹ using 1
      funext ω i
      change (Real.sqrt d)⁻¹ * (B ω i.1 - m * i.1) =
        (Real.sqrt d)⁻¹ * (B ω i.1 + -(m * i.1))
      rw [sub_eq_add_neg]
    · intro t
      change Integrable (fun ω => (Real.sqrt d)⁻¹ * (B ω t - m * t)) P ∧ _
      refine ⟨((hm t).1.sub (integrable_const _)).const_mul _, ?_⟩
      change (∫ ω, (Real.sqrt d)⁻¹ * (B ω t - m * t) ∂P) = 0
      rw [integral_const_mul, integral_sub (hm t).1 (integrable_const _),
        (hm t).2, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    · intro s t
      have he : (fun ω => X ω s * X ω t) =
          (fun ω => ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) *
            ((B ω s - m * s) * (B ω t - m * t))) := by
        funext ω; dsimp [X, linearDriftPath]; ring
      change Integrable (fun ω => X ω s * X ω t) P ∧ _
      rw [he]
      refine ⟨(hc s t).1.const_mul _, ?_⟩
      rw [integral_const_mul, (hc s t).2, ← mul_assoc, hsq, one_mul]

/-- Independent standard half-lines give a standard two-sided path. H `thm:ocy`'s
product input construction supplies independent one-sided Brownian paths. -/
theorem isTwoSidedBrownianReal_glue_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B N : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun t ω => B ω t) P)
    (hN : IsBrownianReal (fun t ω => N ω t) P)
    (hInd : IndepFun B N P) :
    IsTwoSidedBrownianReal (fun ω => glueBrownianHalves (B ω) (N ω)) P := by
  have hp : (fun ω (t : ℝ≥0) => glueBrownianHalves (B ω) (N ω) t) =ᵐ[P]
      (fun ω (t : ℝ≥0) => B ω t) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    funext t
    simp [glueBrownianHalves, Real.toNNReal_of_nonpos (neg_nonpos.mpr t.coe_nonneg), hω]
  have hn : (fun ω (t : ℝ≥0) => glueBrownianHalves (B ω) (N ω) (-t)) =ᵐ[P]
      (fun ω (t : ℝ≥0) => N ω t) := by
    filter_upwards [hN.eval_zero_ae_eq_zero] with ω hω
    funext t
    simp [glueBrownianHalves, Real.toNNReal_of_nonpos (neg_nonpos.mpr t.coe_nonneg), hω]
  have hi := hInd.comp
    (φ := fun w : C(ℝ≥0, ℝ) => fun t => w t)
    (ψ := fun w : C(ℝ≥0, ℝ) => fun t => w t)
    (Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
    (Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  refine ⟨⟨hB.toIsPreBrownianReal.congr (fun t => hp.symm.mono fun ω hω => congrFun hω t), ?_⟩,
    ⟨hN.toIsPreBrownianReal.congr (fun t => hn.symm.mono fun ω hω => congrFun hω t), ?_⟩,
    hi.congr hp.symm hn.symm⟩
  · exact Filter.Eventually.of_forall fun ω =>
      (glueBrownianHalves (B ω) (N ω)).continuous.comp NNReal.continuous_coe
  · exact Filter.Eventually.of_forall fun ω =>
      (glueBrownianHalves (B ω) (N ω)).continuous.comp NNReal.continuous_coe.neg

/-- The standard increment law obtained by deterministic reanchoring;
used for H A.1 and Z `cor:Burke`. -/
theorem IsTwoSidedBrownianReal.hasLaw_increment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ, ℝ)} (hB : IsTwoSidedBrownianReal B P) (s t : ℝ) :
    HasLaw (fun ω => B ω t - B ω s)
      (gaussianReal 0 ⟨|t - s|, abs_nonneg _⟩) P := by
  have hr := (hB.reanchor_provider s).1
  have hl : HasLaw (fun ω => reanchorPath s (B ω) (t - s))
      (gaussianReal 0 ⟨|t - s|, abs_nonneg _⟩) P := by
    rcases le_total 0 (t - s) with h | h
    · have hp := hr.1.hasLaw_eval ⟨t - s, h⟩
      change HasLaw (fun ω => reanchorPath s (B ω) (t - s)) (gaussianReal 0 ⟨t - s, h⟩) P at hp
      simpa only [abs_of_nonneg h] using hp
    · have hn := hr.2.1.hasLaw_eval ⟨-(t - s), neg_nonneg.mpr h⟩
      change HasLaw (fun ω => reanchorPath s (B ω) (- -(t - s))) (gaussianReal 0 ⟨-(t - s),
        _⟩) P at hn
      simpa only [neg_neg, abs_of_nonpos h] using hn
  change HasLaw (fun ω => B ω (t - s + s) - B ω s) _ P at hl
  simpa only [sub_add_cancel] using hl

/-- Every deterministic increment has the usual drift and variance, including
zero-length intervals. This is the marginal adapter used in Z `cor:Burke`
and H A.1/A.2; no event is asserted simultaneously over random endpoints. -/
theorem is_two_sided_brownian_with_drift_hasLaw_increment_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m) (s t : ℝ) :
    HasLaw (fun ω => B ω t - B ω s)
      (gaussianReal (m * (t - s))
        ⟨d * |t - s|, mul_nonneg hB.1.le (abs_nonneg _)⟩) P := by
  have hl := gaussianReal_add_const (gaussianReal_const_mul (hB.2.hasLaw_increment s t) (Real.sqrt
    d)) (m * (t - s))
  have he (ω : Ω) : B ω t - B ω s =
      Real.sqrt d * (((Real.sqrt d)⁻¹ • (B ω - linearDriftPath m)) t -
        ((Real.sqrt d)⁻¹ • (B ω - linearDriftPath m)) s) + m * (t - s) := by
    have ht := congrArg (fun w : C(ℝ, ℝ) => w t) (brownian_drift_reconstruction P B d m hB ω)
    have hs := congrArg (fun w : C(ℝ, ℝ) => w s) (brownian_drift_reconstruction P B d m hB ω)
    change Real.sqrt d * _ + m * t = B ω t at ht
    change Real.sqrt d * _ + m * s = B ω s at hs
    linarith only [ht, hs]
  simp only [mul_zero, zero_add] at hl
  convert hl.congr (Filter.Eventually.of_forall he) using 1
  congr 1
  apply NNReal.eq
  change d * |t - s| = Real.sqrt d ^ 2 * |t - s|
  rw [Real.sq_sqrt hB.1.le]

/-- Brownian scaling with the exact diffusivity and drift transport. H
`lem:pQscaling` and A.2 use nonzero time and amplitude factors. -/
theorem is_two_sided_brownian_with_drift_rescale_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m)
    (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    is_two_sided_brownian_with_drift
      (fun ω => rescaleBrownianPath a c (B ω)) P
      (c ^ 2 * |a| * d) (c * a * m) := by
  obtain ⟨hg, hm, hcov⟩ :=
    (is_two_sided_brownian_with_drift_iff_gaussian_provider P B d m hB.1).mp hB
  have := hg.isProbabilityMeasure
  have hd : 0 < c ^ 2 * |a| * d := mul_pos (mul_pos (sq_pos_of_ne_zero hc)
    (abs_pos.mpr ha)) hB.1
  apply (is_two_sided_brownian_with_drift_iff_gaussian_provider P _ _ _ hd).mpr
  refine ⟨(hg.comp_right (fun x => a * x)).smul (fun _ => c), ?_, ?_⟩
  · intro t
    change Integrable (fun ω => c * B ω (a * t)) P ∧ _
    refine ⟨(hm (a * t)).1.const_mul c, ?_⟩
    change (∫ ω, c * B ω (a * t) ∂P) = c * a * m * t
    rw [integral_const_mul, (hm (a * t)).2]; ring
  · intro s t
    have he (ω : Ω) (x : ℝ) : rescaleBrownianPath a c (B ω) x - c * a * m * x =
        c * (B ω (a * x) - m * (a * x)) := by
      change c * B ω (a * x) - c * a * m * x = _; ring
    have hprod : (fun ω => (rescaleBrownianPath a c (B ω) s - c * a * m * s) *
        (rescaleBrownianPath a c (B ω) t - c * a * m * t)) =
        (fun ω => c ^ 2 * ((B ω (a * s) - m * (a * s)) *
          (B ω (a * t) - m * (a * t)))) := by
      funext ω; rw [he, he]; ring
    rw [hprod]
    refine ⟨(hcov (a * s) (a * t)).1.const_mul _, ?_⟩
    rw [integral_const_mul, (hcov (a * s) (a * t)).2]
    have hscale : twoSidedBrownianCovariance (a * s) (a * t) =
        |a| * twoSidedBrownianCovariance s t := by
      simp only [twoSidedBrownianCovariance, ← mul_sub, abs_mul]; ring
    rw [hscale]; ring

/-- Time reflection reverses drift; the Z-to-H input change and H
`lem:int_Gamma` supply deterministic reflection of two-sided paths. -/
theorem is_two_sided_brownian_with_drift_reflect_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m) :
    is_two_sided_brownian_with_drift
      (fun ω => rescaleBrownianPath (-1) 1 (B ω)) P d (-m) := by
  simpa only [one_pow, abs_neg, abs_one, one_mul, mul_neg_one, neg_one_mul] using
    is_two_sided_brownian_with_drift_rescale_provider P B d m hB (-1) 1
      (by norm_num) one_ne_zero

/-- R `B_poly`: on the finite-envelope domain, `M_θ` is a genuine real bound
simultaneously for all coordinates and all real times. This deterministic
form also supplies the growth input to R `Beps_grow` and `int_uc`. -/
theorem polynomialBrownianEnvelope_bound_provider
    (θ : BrownianGrowthExponent) {n : ℕ}
    (w : Fin (n + 1) → C(ℝ, ℝ)) (hfin : polynomialBrownianEnvelope θ w ≠ ∞) :
    1 ≤ (polynomialBrownianEnvelope θ w).toReal ∧
      ∀ i t, |w i t| ≤
        (polynomialBrownianEnvelope θ w).toReal * (1 + |t| ^ (θ : ℝ)) := by
  have hge : (1 : ℝ≥0∞) ≤ polynomialBrownianEnvelope θ w := le_self_add
  refine ⟨by exact_mod_cast (ENNReal.toReal_mono hfin hge), ?_⟩
  intro i t
  have hden : 0 < 1 + |t| ^ (θ : ℝ) := by positivity
  have hi : ENNReal.ofReal (|w i t| / (1 + |t| ^ (θ : ℝ))) ≤
      polynomialBrownianEnvelope θ w := by
    exact (le_iSup_of_le i (le_iSup (fun t : ℝ =>
      ENNReal.ofReal (|w i t| / (1 + |t| ^ (θ : ℝ)))) t)).trans (le_add_self)
  have hr := ENNReal.toReal_mono hfin hi
  rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hden.le)] at hr
  exact (div_le_iff₀ hden).mp hr

/-- Independent Gaussian path families are jointly Gaussian; H A.1's
sum/difference reduction uses the two tagged copies of the time axis. -/
theorem is_gaussian_process_joint_of_independent_paths
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B Y : Ω → C(ℝ, ℝ)}
    (hB : IsGaussianProcess (fun t ω => B ω t) P)
    (hY : IsGaussianProcess (fun t ω => Y ω t) P) (hInd : IndepFun B Y P) :
    IsGaussianProcess (Sum.elim (fun t ω => B ω t) (fun t ω => Y ω t)) P := by
  classical
  constructor
  intro I
  let t : I → ℝ := fun i => Sum.elim id id i.1
  let e : C(ℝ, ℝ) → I → ℝ := fun w i => w (t i)
  have hm : Measurable e := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hj := (hInd.comp hm hm).hasGaussianLaw
    (has_gaussian_law_finite_family hB t) (has_gaussian_law_finite_family hY t)
  let L : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ) :=
    { toFun f i := match i.1 with | .inl _ => f.1 i | .inr _ => f.2 i
      map_add' f g := by ext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; cases i.1 <;>
        rfl
      map_smul' c f := by ext i; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        RingHom.id_apply]; cases i.1 <;> rfl
      cont := continuous_pi fun i => by cases i.1 <;> fun_prop }
  convert hj.map L using 1
  funext ω i
  dsimp [L, t]
  cases i.1 <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq]

/-- Linear combinations of a jointly Gaussian pair of path families remain
Gaussian; the linear algebra step of H A.1. -/
theorem is_gaussian_process_path_linear_combination
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B Y : Ω → C(ℝ, ℝ)}
    (h : IsGaussianProcess (Sum.elim (fun t ω => B ω t) (fun t ω => Y ω t)) P)
    (a b : ℝ) : IsGaussianProcess (fun t ω => a * B ω t + b * Y ω t) P := by
  classical
  exact h.of_isGaussianProcess fun t => ⟨{Sum.inl t, Sum.inr t},
    { toFun f := a * f ⟨Sum.inl t, by simp⟩ + b * f ⟨Sum.inr t, by simp⟩
      map_add' f g := by simp only [Pi.add_apply]; ring
      map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
    fun ω => rfl⟩

/-- Independence on rational evaluations implies independence on continuous
path space; the final measurable-space step in H A.1. -/
theorem independent_paths_of_evaluations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B Y : Ω → C(ℝ, ℝ)}
    (hi : IndepFun (fun ω (t : ℝ) => B ω t) (fun ω (t : ℝ) => Y ω t) P) :
    IndepFun B Y P := by
  let e : C(ℝ, ℝ) → ℚ → ℝ := fun w q => w q
  have he : MeasurableEmbedding e := by
    apply Continuous.measurableEmbedding
    · exact continuous_pi fun q => continuous_eval_const (q : ℝ)
    · intro w v h
      apply ContinuousMap.ext
      intro x
      exact congrFun (Rat.isDenseEmbedding_coe_real.dense.equalizer w.continuous v.continuous
        (by funext q; exact congrFun h q)) x
  have h := hi.comp
    (φ := fun f : ℝ → ℝ => fun q : ℚ => f q)
    (ψ := fun f : ℝ → ℝ => fun q : ℚ => f q) (by fun_prop) (by fun_prop)
  change IndepFun (e ∘ B) (e ∘ Y) P at h
  simpa only [IndepFun, Kernel.IndepFun, ← MeasurableSpace.comap_comp, he.comap_eq] using h

/-- Averaging increments with a nonnegative unit-mass kernel preserves a
polynomial path bound; the deterministic estimate in R `Beps_grow`.
The shift radius and the original envelope witness are kept explicit. -/
theorem mollified_increment_polynomial_bound
    (w : C(ℝ, ℝ)) (κ σ : ℝ → ℝ) (hσ : Continuous σ)
    (hκ : Integrable κ) (hκ0 : ∀ r, 0 ≤ κ r) (hκ1 : (∫ r, κ r) = 1)
    (A R : ℝ) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hw : ∀ t, |w t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hs : ∀ r, κ r ≠ 0 → |σ r| ≤ R) (t : ℝ) :
    Integrable (fun r => κ r * (w (t - σ r) - w (-σ r))) ∧
      |∫ r, κ r * (w (t - σ r) - w (-σ r))| ≤
        (2 + 2 * R ^ (3 / 4 : ℝ)) * A * (1 + |t| ^ (3 / 4 : ℝ)) := by
  let C := 2 + 2 * R ^ (3 / 4 : ℝ)
  let D := C * A * (1 + |t| ^ (3 / 4 : ℝ))
  -- On the kernel's support, subadditivity controls both shifted endpoints.
  have hpoint (r : ℝ) (hr : κ r ≠ 0) : |w (t - σ r) - w (-σ r)| ≤ D := by
    have hp := Real.rpow_le_rpow (abs_nonneg (σ r)) (hs r hr)
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have htp : |t - σ r| ^ (3 / 4 : ℝ) ≤ |t| ^ (3 / 4 : ℝ) + R ^ (3 / 4 : ℝ) :=
      (Real.rpow_le_rpow (abs_nonneg _) (abs_sub t (σ r)) (by norm_num)).trans
        ((Real.rpow_add_le_add_rpow (abs_nonneg t) (abs_nonneg (σ r))
          (by norm_num) (by norm_num)).trans (add_le_add le_rfl hp))
    have hpoly : (1 + |t - σ r| ^ (3 / 4 : ℝ)) + (1 + |σ r| ^ (3 / 4 : ℝ)) ≤
        C * (1 + |t| ^ (3 / 4 : ℝ)) := by
      dsimp only [C]
      nlinarith only [htp, hp, Real.rpow_nonneg (abs_nonneg t) (3 / 4 : ℝ),
        mul_nonneg (Real.rpow_nonneg hR (3 / 4 : ℝ))
          (Real.rpow_nonneg (abs_nonneg t) (3 / 4 : ℝ))]
    have hh := (abs_sub _ _).trans (add_le_add (hw (t - σ r)) (hw (-σ r)))
    rw [abs_neg] at hh
    exact hh.trans (by simpa only [D, mul_add, mul_assoc, mul_left_comm A] using
      mul_le_mul_of_nonneg_left hpoly hA)
  -- The same integrable majorant proves integrability and bounds the average.
  have hmajor (r : ℝ) : ‖κ r * (w (t - σ r) - w (-σ r))‖ ≤ κ r * D := by
    rw [Real.norm_eq_abs]
    by_cases hr : κ r = 0
    · rw [hr, zero_mul, abs_zero, zero_mul]
    · rw [abs_mul, abs_of_nonneg (hκ0 r)]
      exact mul_le_mul_of_nonneg_left (hpoint r hr) (hκ0 r)
  have hm : Integrable (fun r => κ r * D) := hκ.mul_const D
  have hi : Integrable (fun r => κ r * (w (t - σ r) - w (-σ r))) :=
    hm.mono' (hκ.aestronglyMeasurable.mul (by fun_prop))
      (Filter.Eventually.of_forall hmajor)
  have hb := norm_integral_le_of_norm_le hm (Filter.Eventually.of_forall hmajor)
  rw [Real.norm_eq_abs, integral_mul_const, hκ1, one_mul] at hb
  exact ⟨hi, hb⟩

/-- Bounds on the dyadic intervals control R `B_poly`'s whole-line envelope. -/
theorem polynomialBrownianEnvelope_le_of_dyadic
    (θ : BrownianGrowthExponent) {n : ℕ} (w : Fin (n + 1) → C(ℝ, ℝ))
    (v : ℝ) (hv : 0 ≤ v)
    (h : ∀ i (k : ℕ) t, |t| ≤ (2 : ℝ) ^ (k + 1) →
      |w i t| ≤ v * ((2 : ℝ) ^ k) ^ (θ : ℝ)) :
    polynomialBrownianEnvelope θ w ≤ ENNReal.ofReal (1 + v) := by
  have hpoint (i : Fin (n + 1)) (t : ℝ) : |w i t| / (1 + |t| ^ (θ : ℝ)) ≤ v := by
    have hden : 0 < 1 + |t| ^ (θ : ℝ) := by positivity
    rw [div_le_iff₀ hden]
    by_cases ht : |t| < 1
    · have hb := h i 0 t (by norm_num; linarith only [ht])
      simp only [pow_zero, Real.one_rpow, mul_one] at hb
      exact hb.trans (by nlinarith only [Real.rpow_nonneg (abs_nonneg t) (θ : ℝ), hv])
    · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (le_of_not_gt ht) (by norm_num : (1 : ℝ) < 2)
      have hb := h i k t hk'.le
      have hθ : 0 ≤ (θ : ℝ) := (by norm_num : (0 : ℝ) ≤ 1/2).trans θ.2.1.le
      have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2 ^ k) hk hθ
      exact hb.trans ((mul_le_mul_of_nonneg_left hp hv).trans
        (by nlinarith only [hv]))
  have hs : (⨆ i, ⨆ t : ℝ, ENNReal.ofReal (|w i t| / (1 + |t| ^ (θ : ℝ)))) ≤
      ENNReal.ofReal v := iSup_le fun i => iSup_le fun t => ENNReal.ofReal_le_ofReal (hpoint i t)
  calc
    polynomialBrownianEnvelope θ w ≤ 1 + ENNReal.ofReal v := add_le_add le_rfl hs
    _ = ENNReal.ofReal (1 + v) := by rw [ENNReal.ofReal_add (by norm_num) hv, ENNReal.ofReal_one]

/-- The drifted Brownian predicate depends only on the continuous-path law;
the law-transfer step of H A.1's deconvolution. -/
theorem brownian_drift_of_identDistrib
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {B : Ω → C(ℝ, ℝ)} {B' : Ω' → C(ℝ, ℝ)}
    {d m : ℝ} (hB : is_two_sided_brownian_with_drift B P d m)
    (hi : IdentDistrib B B' P Q) : is_two_sided_brownian_with_drift B' Q d m := by
  obtain ⟨hg, hm, hc⟩ := (is_two_sided_brownian_with_drift_iff_gaussian_provider P B d m hB.1).mp hB
  apply (is_two_sided_brownian_with_drift_iff_gaussian_provider Q B' d m hB.1).mpr
  refine ⟨⟨fun I => ?_⟩, fun t => ?_, fun s t => ?_⟩
  · have he := hi.comp (u := fun w : C(ℝ, ℝ) => fun i : I => w i.1)
      (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
    refine ⟨he.aemeasurable_snd, ?_⟩
    have hmap := he.map_eq
    change P.map (fun ω (i : I) => B ω i.1) = Q.map (fun ω (i : I) => B' ω i.1) at hmap
    change IsGaussian (Q.map (fun ω (i : I) => B' ω i.1))
    rw [← hmap]
    exact (hg.hasGaussianLaw I).isGaussian_map
  · have he := hi.comp (ContinuousMap.measurable_eval t)
    exact ⟨he.integrable_snd (hm t).1, he.integral_eq.symm.trans (hm t).2⟩
  · have he := hi.comp (u := fun w : C(ℝ, ℝ) => (w s - m * s) * (w t - m * t)) (by fun_prop)
    exact ⟨he.integrable_snd (hc s t).1, he.integral_eq.symm.trans (hc s t).2⟩

end PathLaws
