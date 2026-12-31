/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.VectorFiltration
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Fin.Tuple

/-!
# Deterministic-time conditioning for nonnegative Brownian tests

The independence argument used in the ordered-time induction of [BI-4.2].
The nonnegative conditional expectation permits unbounded tests.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OccupationExponentialAux

variable {Ω A E : Type*} {m mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ)
    {U : Ω → A} {Z : Ω → E}

include hm

/-- Freezing a measurable past argument and integrating an independent argument
preserves nonnegative weighted expectations. This is the conditioning step
behind [BI-4.2]. -/
theorem lintegral_freeze_independent
    (hU : Measurable[m] U) (hZ : Measurable Z)
    (hi : Indep (MeasurableSpace.comap Z inferInstance) m P)
    (f : A × E → ℝ≥0∞) (hf : Measurable f)
    (g : Ω → ℝ≥0∞) (hg : Measurable[m] g) :
    (∫⁻ ω, g ω * f (U ω, Z ω) ∂P) =
      ∫⁻ ω, g ω * (∫⁻ z, f (U ω, z) ∂P.map Z) ∂P := by
  -- Record the past argument and its weight together before using independence.
  let Y := fun ω => (U ω, g ω)
  have hYm : Measurable[m] Y := hU.prodMk hg
  have hY : Measurable Y := hYm.mono hm le_rfl
  have hYZ : IndepFun Y Z P :=
    (indep_of_indep_of_le_right hi hYm.comap_le).symm
  have hprod := hYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable
  -- Push to the product law, then apply Tonelli and push the past argument back.
  let F : (A × ℝ≥0∞) × E → ℝ≥0∞ := fun p => p.1.2 * f (p.1.1, p.2)
  have hF : Measurable F :=
    measurable_fst.snd.mul (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  calc
    _ = ∫⁻ p, F p ∂P.map (fun ω => (Y ω, Z ω)) :=
      (lintegral_map hF (hY.prodMk hZ)).symm
    _ = ∫⁻ p, F p ∂(P.map Y).prod (P.map Z) := by rw [hprod]
    _ = ∫⁻ y, ∫⁻ z, y.2 * f (y.1, z) ∂P.map Z ∂P.map Y :=
      lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ y, y.2 * (∫⁻ z, f (y.1, z) ∂P.map Z) ∂P.map Y := by
      congr 1
      funext y
      exact lintegral_const_mul _ (hf.comp (measurable_const.prodMk measurable_id))
    _ = _ := lintegral_map
      (measurable_snd.mul
        (Measurable.lintegral_prod_right (f := fun y : A × ℝ≥0∞ => fun z => f (y.1, z))
          (hf.comp (measurable_fst.fst.prodMk measurable_snd)))) hY

/-- Nonnegative conditional expectation integrates the independent argument
while leaving the measurable past argument fixed, as used in [BI-4.2]. -/
theorem condLExp_freeze_independent
    (hU : Measurable[m] U) (hZ : Measurable Z)
    (hi : Indep (MeasurableSpace.comap Z inferInstance) m P)
    (f : A × E → ℝ≥0∞) (hf : Measurable f) :
    P⁻[fun ω => f (U ω, Z ω) | m] =ᵐ[P]
      fun ω => ∫⁻ z, f (U ω, z) ∂P.map Z := by
  -- Characterize the conditional expectation by its integrals on past events.
  refine (ae_eq_condLExp hm P _
    ((Measurable.lintegral_prod_right (f := fun a z => f (a, z)) hf).comp hU) ?_).symm
  intro s hs
  have h := lintegral_freeze_independent hm hU hZ hi f hf
    (s.indicator (fun _ => 1)) (measurable_const.indicator hs)
  have hi (k : Ω → ℝ≥0∞) : (fun ω => s.indicator (fun _ => 1) ω * k ω) = s.indicator k := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [hi, hi, lintegral_indicator (hm s hs), lintegral_indicator (hm s hs)] at h
  exact h.symm

omit hm [IsProbabilityMeasure P]

/-- Continuous paths outside one null event admit a jointly measurable
version equal to the original whole path almost surely. This justifies
Tonelli for the Brownian occupation integrals in [BI-4.2]. -/
theorem exists_measurable_continuous_version
    {I : Type*} [TopologicalSpace I] [TopologicalSpace.MetrizableSpace I]
    [SecondCountableTopology I] [MeasurableSpace I] [OpensMeasurableSpace I]
    (X : I → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∃ Y : I → Ω → ℝ,
      Measurable (Function.uncurry Y) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  classical
  obtain ⟨s, has, hs, hsub⟩ := Filter.IsMeasurablyGenerated.exists_measurable_subset hc
  let Y := fun t => s.indicator (X t)
  have hYc : ∀ ω, Continuous (fun t => Y t ω) := by
    intro ω
    by_cases hω : ω ∈ s
    · have hh := hsub hω
      change Continuous (fun t => X t ω) at hh
      simpa only [Y, Set.indicator_of_mem hω] using hh
    · simpa only [Y, Set.indicator_of_notMem hω] using
        (continuous_const : Continuous (fun _ : I => (0 : ℝ)))
  refine ⟨Y, measurable_uncurry_of_continuous_of_measurable hYc
    (fun t => (hX t).indicator hs), hYc, ?_⟩
  filter_upwards [has] with ω hω
  exact fun _ => Set.indicator_of_mem hω _

/-- The mass-one heat convolution is bounded by the maximum Gaussian
density, uniformly in the starting point. This is the density step of
[BI-4.2]. -/
theorem gaussian_potential_le
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1)
    (q : ℝ≥0) (hq : q ≠ 0) (d : ℝ) :
    (∫⁻ y, (V (d + y) : ℝ≥0∞) ∂gaussianReal 0 q) ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * q))⁻¹) := by
  -- Replace the Gaussian law by its density and bound only the exponential factor.
  have hd (y : ℝ) : gaussianPDF 0 q y ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * q))⁻¹) := by
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [gaussianReal_of_var_ne_zero _ hq,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 q)
      (g := fun y : ℝ => (V (d + y) : ℝ≥0∞))
      ((hV.comp (measurable_const.add measurable_id)).coe_nnreal_ennreal)]
  calc
    _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * q))⁻¹) *
        (V (d + y) : ℝ≥0∞) := lintegral_mono fun y => mul_le_mul (hd y) le_rfl (by positivity) (by
          positivity)
    _ = _ := by
      rw [lintegral_const_mul _ (show Measurable (fun y : ℝ => (V (d + y) : ℝ≥0∞)) from
          (hV.comp (measurable_const.add measurable_id)).coe_nnreal_ennreal),
        show (∫⁻ y : ℝ, (V (d + y) : ℝ≥0∞)) = 1 from
          (lintegral_add_left_eq_self (fun y : ℝ => (V y : ℝ≥0∞)) d).trans hmass, mul_one]

/-- Integrating the variance-two heat-density maximum over a finite time
interval gives exactly the square-root bound in [BI-4.2]. -/
theorem lintegral_heat_normalizer (T : ℝ≥0) :
    (∫⁻ u in Icc 0 (T : ℝ),
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi * u))⁻¹)) =
      ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) := by
  let c := (2 * Real.sqrt Real.pi)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsqrt : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hform' (u : ℝ) (hu : 0 ≤ u) :
      (Real.sqrt (4 * Real.pi * u))⁻¹ = c * u ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi), hsqrt,
      Real.rpow_neg hu, ← Real.sqrt_eq_rpow, mul_inv_rev]
    exact mul_comm _ _
  have hir := intervalIntegral.intervalIntegrable_rpow'
    (a := (0 : ℝ)) (b := (T : ℝ)) (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hi : IntegrableOn (fun u : ℝ => c * u ^ (-(1 / 2 : ℝ))) (Icc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.val_nonneg).mp (hir.const_mul c)
  calc
    _ = ∫⁻ u in Icc 0 (T : ℝ), ENNReal.ofReal (c * u ^ (-(1 / 2 : ℝ))) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro u hu
      exact congrArg ENNReal.ofReal (hform' u hu.1)
    _ = ENNReal.ofReal (∫ u in Icc 0 (T : ℝ), c * u ^ (-(1 / 2 : ℝ))) := by
      exact (ofReal_integral_eq_lintegral_ofReal hi
        (ae_restrict_of_forall_mem measurableSet_Icc fun u hu =>
          mul_nonneg hc (Real.rpow_nonneg hu.1 _))).symm
    _ = _ := by
      congr 1
      calc
        _ = ∫ t : ℝ in (0 : ℝ)..(T : ℝ), c * t ^ (-(1 / 2 : ℝ)) :=
          integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le T.val_nonneg).symm
        _ = c * (((T : ℝ) ^ (-(1 / 2 : ℝ) + 1) - (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1)) /
            (-(1 / 2 : ℝ) + 1)) := by
          rw [intervalIntegral.integral_const_mul]
          exact congrArg (c * ·) (integral_rpow
            (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))))
        _ = _ := by
          norm_num only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
            Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
          rw [← Real.sqrt_eq_rpow]
          calc
            c * (Real.sqrt (T : ℝ) / (1 / 2 : ℝ)) = Real.sqrt (T : ℝ) / Real.sqrt Real.pi := by
              dsimp [c]
              field_simp
            _ = _ := (Real.sqrt_div T.val_nonneg Real.pi).symm

/-- After a deterministic time, integrating the translated heat-density
maximum over the remaining horizon obeys the same square-root bound.
This is the shorter-horizon step in [BI-4.2]. -/
theorem lintegral_heat_normalizer_shift (T : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ u in Icc 0 (T : ℝ) ∩ Ioi a,
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi * (u - a)))⁻¹)) ≤
        ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) := by
  let f := fun u : ℝ => ENNReal.ofReal ((Real.sqrt (4 * Real.pi * (u - a)))⁻¹)
  have hf : Measurable f := by dsimp [f]; fun_prop
  -- Enlarge the remaining interval to a translate of the full horizon.
  have hsub : Icc 0 (T : ℝ) ∩ Ioi a ⊆ Icc a (a + (T : ℝ)) := by
    rintro u ⟨hu, hau⟩
    exact ⟨hau.le, hu.2.trans (le_add_of_nonneg_left ha)⟩
  refine (lintegral_mono_set hsub).trans_eq ?_
  have he := (measurePreserving_add_left (volume : Measure ℝ) a).setLIntegral_comp_preimage
    (s := Icc a (a + (T : ℝ))) measurableSet_Icc hf
  have hpre : (fun u : ℝ => a + u) ⁻¹' Icc a (a + (T : ℝ)) = Icc 0 (T : ℝ) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro hu <;> constructor <;> linarith only [hu.1, hu.2]
  have hcomp : (fun u : ℝ => f (a + u)) =
      (fun u : ℝ => ENNReal.ofReal ((Real.sqrt (4 * Real.pi * u))⁻¹)) := by
    funext u
    dsimp [f]
    rw [add_sub_cancel_left]
  rw [hpre] at he
  calc
    _ = ∫⁻ u in Icc 0 (T : ℝ), f (a + u) := he.symm
    _ = _ := by rw [hcomp]; exact lintegral_heat_normalizer T

section OrderedTimes

variable {I : Type*} [LinearOrder I] [TopologicalSpace I] [OrderClosedTopology I]
    [MeasurableSpace I] [OpensMeasurableSpace I] [MeasurableEq I] [SecondCountableTopology I]
    (μ : Measure I) [SigmaFinite μ] [NullSingletonClass μ]

omit [LinearOrder I] [TopologicalSpace I] [OrderClosedTopology I] [OpensMeasurableSpace I]
    [SecondCountableTopology I] in
private theorem ae_injective_times (n : ℕ) :
    ∀ᵐ u : Fin n → I ∂Measure.pi (fun _ => μ), Function.Injective u := by
  cases n with
  | zero => exact Filter.Eventually.of_forall Function.injective_of_subsingleton
  | succ n =>
    have hne (i j : Fin (n + 1)) (hij : i ≠ j) :
        ∀ᵐ u : Fin (n + 1) → I ∂Measure.pi (fun _ => μ), u i ≠ u j := by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
      have hp : ∀ᵐ p : I × (Fin n → I) ∂μ.prod (Measure.pi fun _ => μ), p.1 ≠ p.2 k := by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst
          ((measurable_pi_apply k).comp measurable_snd)).compl).2
        exact Filter.Eventually.of_forall fun r =>
          (Measure.ae_eval_ne (fun _ : Fin n => μ) k r).mono (fun _ h => h.symm)
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ)
        i).quasiMeasurePreserving.ae hp
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      Filter.eventually_all.2 fun hij : i ≠ j => hne i j hij] with u hu
    exact fun i j h => by_contra fun hij => hu i j hij h

omit [MeasurableEq I] in
private theorem measurableSet_time_chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {u : Fin n → I | StrictMono (u ∘ σ)} := by
  simp only [StrictMono, Function.comp_apply, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

/-- Permutations partition the time cube into factorially many equal
ordered chambers. This is the ordered-time expansion in [BI-4.2]. -/
theorem lintegral_ordered_chamber {n : ℕ}
    (f : (Fin n → I) → ℝ≥0∞)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) u, f (fun i => u (σ i)) = f u) :
    (∫⁻ u, f u ∂Measure.pi (fun _ => μ)) =
      (n.factorial : ℝ≥0∞) *
        ∫⁻ u in {u : Fin n → I | StrictMono u}, f u ∂Measure.pi (fun _ => μ) := by
  classical
  let W := fun σ : Equiv.Perm (Fin n) => {u : Fin n → I | StrictMono (u ∘ σ)}
  -- Ties have measure zero, and sorting gives the unique ordering elsewhere.
  have hcover : ∀ᵐ u : Fin n → I ∂Measure.pi (fun _ => μ), u ∈ ⋃ σ, W σ := by
    filter_upwards [ae_injective_times μ n] with u hu
    exact Set.mem_iUnion.2 ⟨Tuple.sort u,
      (Tuple.monotone_sort u).strictMono_of_injective (hu.comp (Tuple.sort u).injective)⟩
  have hdisj : Pairwise (Function.onFun Disjoint W) := by
    intro σ τ hστ
    apply Set.disjoint_left.2
    intro u hσ hτ
    have hu : Function.Injective u := hσ.injective.of_comp_right σ.surjective
    exact hστ (Equiv.ext fun i => hu (congrFun (Tuple.unique_monotone hσ.monotone hτ.monotone) i))
  -- Reindexing the product measure preserves every symmetric integrand.
  have hequal (σ : Equiv.Perm (Fin n)) :
      (∫⁻ u in W σ, f u ∂Measure.pi (fun _ => μ)) =
        ∫⁻ u in {u : Fin n → I | StrictMono u}, f u ∂Measure.pi (fun _ => μ) := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => I) σ.symm
    have he : MeasurePreserving e (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
      measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm
    have he_apply (u : Fin n → I) : e u = fun i => u (σ i) := by
      funext i
      simpa only [Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => I) σ.symm u (σ i))
    simpa only [he_apply, hperm, W, Set.preimage_ofPred_eq, Function.comp_def] using
      he.setLIntegral_comp_preimage_emb e.measurableEmbedding f {u : Fin n → I | StrictMono u}
  calc
    _ = ∫⁻ u in ⋃ σ, W σ, f u ∂Measure.pi (fun _ => μ) := by
      rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = ∑' σ, ∫⁻ u in W σ, f u ∂Measure.pi (fun _ => μ) :=
      lintegral_iUnion measurableSet_time_chamber hdisj f
    _ = _ := by
      simp only [hequal, tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

omit [LinearOrder I] [TopologicalSpace I] [OrderClosedTopology I] [OpensMeasurableSpace I]
    [MeasurableEq I] [SecondCountableTopology I] [NullSingletonClass μ] in
/-- Tonelli factors the nonnegative integral of a product of identical
one-time tests. Together with ordering, this expands the powers in [BI-4.2]. -/
theorem lintegral_fin_product (f : I → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    (∫⁻ u : Fin n → I, ∏ i, f (u i) ∂Measure.pi (fun _ => μ)) =
      (∫⁻ t, f t ∂μ) ^ n := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const,
      Measure.pi_empty_univ, one_mul, pow_zero]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => I) 0
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    calc
      _ = ∫⁻ p : I × (Fin n → I), f p.1 * ∏ i, f (p.2 i)
          ∂μ.prod (Measure.pi fun _ => μ) := by
        rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk,
          cast_eq, Fin.cons_zero, Fin.cons_succ]
      _ = _ := by
        have hp : AEMeasurable (fun u : Fin n → I => ∏ i, f (u i))
            (Measure.pi fun _ : Fin n => μ) := by
          exact (Finset.univ.measurable_prod fun (i : Fin n) _ =>
            hf.comp (measurable_pi_apply i)).aemeasurable
        exact (lintegral_prod_mul hf.aemeasurable hp).trans
          (by rw [ih, pow_succ, mul_comm])

/-- A power of a nonnegative time integral is the factorial multiple of
the ordered-time product integral. This is the expansion in [BI-4.2]. -/
theorem pow_lintegral_eq_factorial_ordered (f : I → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    (∫⁻ t, f t ∂μ) ^ n = (n.factorial : ℝ≥0∞) *
      ∫⁻ u in {u : Fin n → I | StrictMono u}, ∏ i, f (u i) ∂Measure.pi (fun _ => μ) := by
  rw [← lintegral_fin_product μ f hf n]
  exact lintegral_ordered_chamber μ _ fun σ u => Equiv.prod_comp σ (fun i => f (u i))

omit [MeasurableEq I] [NullSingletonClass μ] in
/-- Splitting off the first ordered time gives the recursive integral
used for the factorial-moment induction in [BI-4.2]. -/
theorem lintegral_ordered_after_succ
    (f : I → ℝ≥0∞) (hf : Measurable f) (s : I) (n : ℕ) :
    (∫⁻ u in {u : Fin (n + 1) → I | StrictMono u ∧ ∀ i, s < u i},
      ∏ i, f (u i) ∂Measure.pi (fun _ => μ)) =
      ∫⁻ t in Ioi s, f t *
        (∫⁻ u in {u : Fin n → I | StrictMono u ∧ ∀ i, t < u i},
          ∏ i, f (u i) ∂Measure.pi (fun _ => μ)) ∂μ := by
  classical
  have hset (k : ℕ) (a : I) :
      MeasurableSet {u : Fin k → I | StrictMono u ∧ ∀ i, a < u i} := by
    have hmono := measurableSet_time_chamber (I := I) (Equiv.refl (Fin k))
    simp only [Equiv.coe_refl, Function.comp_id] at hmono
    have hrest : MeasurableSet {u : Fin k → I | ∀ i, a < u i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (measurable_pi_apply i)
    exact hmono.inter hrest
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => I) 0
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have he_apply (p : I × (Fin n → I)) : e.symm p = Fin.cons (α := fun _ => I) p.1 p.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
  have hsplit (t : I) (u : Fin n → I) :
      (StrictMono (Fin.cons (α := fun _ => I) t u) ∧ ∀ i : Fin (n + 1), s < Fin.cons (α := fun _
        => I) t u i) ↔
        s < t ∧ StrictMono u ∧ ∀ i, t < u i := by
    rw [Fin.strictMono_cons, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨⟨htu, hmono⟩, hst, _⟩
      exact ⟨hst, hmono, htu⟩
    · rintro ⟨hst, hmono, htu⟩
      exact ⟨⟨htu, hmono⟩, hst, fun i => hst.trans (htu i)⟩
  -- Tonelli separates the first time from the remaining simplex.
  rw [← lintegral_indicator (hset (n + 1) s),
    ← he.lintegral_comp_emb e.symm.measurableEmbedding]
  have hp : Measurable (fun p : I × (Fin n → I) =>
      ({u : Fin (n + 1) → I | StrictMono u ∧ ∀ i, s < u i}.indicator
        (fun u => ∏ i, f (u i))) (e.symm p)) :=
    ((Finset.univ.measurable_prod fun i _ => hf.comp (measurable_pi_apply i)).indicator
      (hset (n + 1) s)).comp e.symm.measurable
  rw [lintegral_prod _ hp.aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro t
  by_cases hst : s < t
  · have ht : t ∈ Ioi s := hst
    have hprod : Measurable (fun u : Fin n → I => ∏ i, f (u i)) :=
      Finset.univ.measurable_prod fun i _ => hf.comp (measurable_pi_apply i)
    rw [Set.indicator_of_mem ht, ← lintegral_indicator (hset n t),
      ← lintegral_const_mul _ (hprod.indicator (hset n t))]
    apply lintegral_congr
    intro u
    rw [he_apply]
    by_cases hu : u ∈ {u : Fin n → I | StrictMono u ∧ ∀ i, t < u i}
    · have hl : Fin.cons (α := fun _ => I) t u ∈
          {u : Fin (n + 1) → I | StrictMono u ∧ ∀ i, s < u i} := (hsplit t u).mpr ⟨hst, hu⟩
      rw [Set.indicator_of_mem hl, Set.indicator_of_mem hu, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    · have hl : Fin.cons (α := fun _ => I) t u ∉
          {u : Fin (n + 1) → I | StrictMono u ∧ ∀ i, s < u i} :=
        fun h => hu ((hsplit t u).mp h).2
      rw [Set.indicator_of_notMem hl, Set.indicator_of_notMem hu, mul_zero]
  · have ht : t ∉ Ioi s := hst
    rw [Set.indicator_of_notMem ht]
    have hz : (fun u : Fin n → I =>
        {u : Fin (n + 1) → I | StrictMono u ∧ ∀ i, s < u i}.indicator
          (fun u => ∏ i, f (u i)) (e.symm (t, u))) =ᵐ[Measure.pi fun _ => μ] fun _ => 0 := by
      exact Filter.Eventually.of_forall fun u => by
        dsimp only
        rw [he_apply]
        have hnot : Fin.cons (α := fun _ => I) t u ∉
            {u : Fin (n + 1) → I | StrictMono u ∧ ∀ i, s < u i} :=
          fun hu => hst ((hsplit t u).mp hu).1
        exact Set.indicator_of_notMem hnot (fun u : Fin (n + 1) → I => ∏ i, f (u i))
    exact (lintegral_congr_ae hz).trans (lintegral_zero)

end OrderedTimes

section Brownian

variable {T : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}

/-- A variance-two vector Brownian increment has the scalar Gaussian law.
This is the heat-transition input to [BI-4.2]. -/
theorem scalar_increment_hasLaw
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (s t : Iic T) (hst : s ≤ t) :
    HasLaw (fun ω => B t ω 0 - B s ω 0)
      (gaussianReal 0 (2 * (t.val - s.val))) P := by
  have hpos := hB.posSemidef.smul
    (sub_nonneg.mpr (show (s.val : ℝ) ≤ t.val from hst))
  have h := (measurePreserving_eval_multivariateGaussian hpos (i := (0 : Fin 1))).hasLaw.comp
    (hB.hasLaw_sub s t hst)
  have hv : ((((t.val : ℝ) - (s.val : ℝ)) •
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 0).toNNReal =
        2 * (t.val - s.val) := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [mul_comm, Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← NNReal.coe_sub hst, Real.toNNReal_coe]
    norm_num
  simpa only [hv, PiLp.zero_apply, Function.comp_def, PiLp.sub_apply] using h

/-- At a deterministic time, a nonnegative Brownian test is integrated
against the variance-two Gaussian transition while the current position is
held fixed. This is the Markov conditioning used in [BI-4.2]. -/
theorem brownian_condLExp_transition
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (s t : Iic T) (hst : s ≤ t) (d : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    P⁻[fun ω => f (d + B t ω 0) | ℱ s.val] =ᵐ[P]
      fun ω => ∫⁻ y, f (d + B s ω 0 + y)
        ∂gaussianReal 0 (2 * (t.val - s.val)) := by
  let := hB.probability
  have hU : Measurable[ℱ s.val] (fun ω => d + B s ω 0) :=
    measurable_const.add ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0).comp
      (hB.adapted s))
  have hZ : Measurable (fun ω => B t ω 0 - B s ω 0) := by
    exact ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0).comp
      ((hB.adapted t).mono (ℱ.le _) le_rfl)).sub
      ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0).comp
        ((hB.adapted s).mono (ℱ.le _) le_rfl))
  have hi : Indep (MeasurableSpace.comap (fun ω => B t ω 0 - B s ω 0) inferInstance)
      (ℱ s.val) P := by
    have hc := (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0).comap_le
    have hle := MeasurableSpace.comap_mono (g := fun ω => B t ω - B s ω) hc
    rw [MeasurableSpace.comap_comp] at hle
    exact indep_of_indep_of_le_left (hB.indep_past s t hst) hle
  have h := condLExp_freeze_independent (ℱ.le _) hU hZ hi
    (fun p : ℝ × ℝ => f (p.1 + p.2)) (hf.comp measurable_add)
  rw [(scalar_increment_hasLaw hB s t hst).map_eq] at h
  have heq : (fun ω => f ((d + B s ω 0) + (B t ω 0 - B s ω 0))) =
      (fun ω => f (d + B t ω 0)) := by
    funext ω
    congr 1
    ring
  exact heq ▸ h

/-- A measurable past weight can be carried through the Brownian Gaussian
transition integral. This is the weighted form of conditioning in [BI-4.2]. -/
theorem brownian_weighted_transition
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (s t : Iic T) (hst : s ≤ t) (d : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (g : Ω → ℝ≥0∞) (hg : Measurable[ℱ s.val] g) :
    (∫⁻ ω, g ω * f (d + B t ω 0) ∂P) =
      ∫⁻ ω, g ω * (∫⁻ y, f (d + B s ω 0 + y)
        ∂gaussianReal 0 (2 * (t.val - s.val))) ∂P := by
  let := hB.probability
  have hU : Measurable[ℱ s.val] (fun ω => d + B s ω 0) :=
    measurable_const.add ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0).comp
      (hB.adapted s))
  have hZ : Measurable (fun ω => B t ω 0 - B s ω 0) := by
    exact ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0).comp
      ((hB.adapted t).mono (ℱ.le _) le_rfl)).sub
      ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0).comp
        ((hB.adapted s).mono (ℱ.le _) le_rfl))
  have hi : Indep (MeasurableSpace.comap (fun ω => B t ω 0 - B s ω 0) inferInstance)
      (ℱ s.val) P := by
    have hc := (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0).comap_le
    have hle := MeasurableSpace.comap_mono (g := fun ω => B t ω - B s ω) hc
    rw [MeasurableSpace.comap_comp] at hle
    exact indep_of_indep_of_le_left (hB.indep_past s t hst) hle
  have h := lintegral_freeze_independent (ℱ.le _) hU hZ hi
    (fun p : ℝ × ℝ => f (p.1 + p.2)) (hf.comp measurable_add) g hg
  rw [(scalar_increment_hasLaw hB s t hst).map_eq] at h
  have heq : (fun ω => f ((d + B s ω 0) + (B t ω 0 - B s ω 0))) =
      (fun ω => f (d + B t ω 0)) := by
    funext ω
    congr 1
    ring
  calc
    _ = ∫⁻ ω, g ω * f ((d + B s ω 0) + (B t ω 0 - B s ω 0)) ∂P :=
      lintegral_congr_ae (Filter.Eventually.of_forall fun ω =>
        congrArg (g ω * ·) (congrFun heq ω).symm)
    _ = _ := h


/-- The heat-density bound remains uniform under every nonnegative
measurable past weight, as required by the induction in [BI-4.2]. -/
theorem brownian_weighted_heat_le
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1)
    (s t : Iic T) (hst : s < t) (d : ℝ)
    (g : Ω → ℝ≥0∞) (hg : Measurable[ℱ s.val] g) :
    (∫⁻ ω, g ω * (V (d + B t ω 0) : ℝ≥0∞) ∂P) ≤
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi * ((t.val : ℝ) - (s.val : ℝ))))⁻¹) *
        ∫⁻ ω, g ω ∂P := by
  rw [brownian_weighted_transition hB s t hst.le d _ hV.coe_nnreal_ennreal g hg]
  have hq : 2 * (t.val - s.val) ≠ 0 := mul_ne_zero (by norm_num) (tsub_pos_iff_lt.mpr (show s.val <
      t.val
    from hst)).ne'
  have hbound (ω : Ω) := gaussian_potential_le V hV hmass (2 * (t.val - s.val)) hq
    (d + B s ω 0)
  have hvar : (2 * Real.pi * ((2 * (t.val - s.val) : ℝ≥0) : ℝ)) =
      4 * Real.pi * ((t.val : ℝ) - (s.val : ℝ)) := by
    rw [NNReal.coe_mul, NNReal.coe_sub hst.le]
    norm_num
    ring
  simp only [hvar] at hbound
  calc
    _ ≤ ∫⁻ ω, g ω * ENNReal.ofReal
        ((Real.sqrt (4 * Real.pi * ((t.val : ℝ) - (s.val : ℝ))))⁻¹) ∂P :=
      lintegral_mono fun ω => mul_le_mul le_rfl (hbound ω) (by positivity) (by positivity)
    _ = _ := by
      rw [lintegral_mul_const _ (hg.mono (ℱ.le _) le_rfl), mul_comm]

end Brownian

end OccupationExponentialAux
end PathLaws
