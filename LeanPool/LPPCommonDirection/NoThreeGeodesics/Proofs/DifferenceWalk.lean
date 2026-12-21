/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.BoundaryBlockPaths
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.FiniteEnvironmentLaw
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageIntegrable
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import Mathlib.Probability.ConditionalExpectation

/-!
# The centered walk of paired weight differences

Differences of independent weight pairs form a centered random walk. For a nonconstant weight
law, its expected absolute displacement increases to infinity, giving the block estimate near an
axis. This supports Lemma A.1 of *Geodesics with a common direction in the planar corner growth
model*.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LPPDifferentiability
open scoped BigOperators Topology ENNReal

namespace LPP.NoThreeGeodesics

/-- Disjoint finite blocks of independent, identically distributed sites are independent, as
used in Lemma A.1. -/
theorem iIndepFun_injective_site_blocks {I : Type*} [Finite I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (sites : ℕ × I → Lattice)
    (hinj : Function.Injective sites) :
    iIndepFun (fun n (ω : WeightEnvironment) (i : I) => ω (sites (n, i)))
      (environmentLaw μ) := by
  classical
  let := Fintype.ofFinite I
  -- Check each finite collection by its actual joint product law.
  apply iIndepFun_iff_finset.mpr
  intro s
  let ν : Measure (I → ℝ) := Measure.pi (fun _ : I => μ)
  have hsingle (j : s) : HasLaw
      (fun ω : WeightEnvironment => fun i : I => ω (sites (j, i))) ν
      (environmentLaw μ) := by
    refine ⟨(measurable_finite_environment_coordinates _).aemeasurable, ?_⟩
    exact environmentLaw_map_finite_coordinates μ _ (fun a b h =>
      congrArg Prod.snd (hinj h))
  apply (iIndepFun_iff_hasLaw_pi_pi hsingle).mpr
  refine ⟨(measurable_pi_iff.mpr fun _ =>
    measurable_finite_environment_coordinates _).aemeasurable, ?_⟩
  apply environmentLaw_map_finite_blocks μ
    (fun p : Σ _ : s, I => sites (p.1, p.2))
  intro ⟨j, i⟩ ⟨k, l⟩ h
  have heq := hinj h
  have hj : j = k := Subtype.ext (congrArg Prod.fst heq)
  have hi : i = l := congrArg Prod.snd heq
  subst k
  subst l
  rfl

/-- Finite blocks of distinct independent, identically distributed sites have the same law, as
used in Lemma A.1. -/
theorem identDistrib_injective_site_blocks {I : Type*} [Finite I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (sites : ℕ × I → Lattice)
    (hinj : Function.Injective sites) (i j : ℕ) :
    IdentDistrib (fun ω : WeightEnvironment => fun a => ω (sites (i, a)))
      (fun ω : WeightEnvironment => fun a => ω (sites (j, a)))
      (environmentLaw μ) (environmentLaw μ) := by
  classical
  let := Fintype.ofFinite I
  -- Both finite coordinate vectors have the same product law.
  refine ⟨(measurable_finite_environment_coordinates _).aemeasurable,
    (measurable_finite_environment_coordinates _).aemeasurable, ?_⟩
  rw [environmentLaw_map_finite_coordinates μ _ (fun a b h =>
    congrArg Prod.snd (hinj h)),
    environmentLaw_map_finite_coordinates μ _ (fun a b h =>
    congrArg Prod.snd (hinj h))]

/-- One paired weight difference, in the walk of Lemma A.1. -/
noncomputable def differenceStep (ω : WeightEnvironment) (i : ℕ) : ℝ :=
  ω ((i + 1 : ℕ), (0 : ℤ)) - ω ((i : ℤ), (1 : ℤ))

/-- The position after `m` paired centered steps, in Lemma A.1. -/
noncomputable def differenceWalk (ω : WeightEnvironment) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, differenceStep ω i

/-- The empty walk starts at zero, in Lemma A.1. -/
@[simp] theorem differenceWalk_zero (ω : WeightEnvironment) : differenceWalk ω 0 = 0 :=
  Finset.sum_range_zero _

/-- Adding a paired difference gives the next position, in Lemma A.1. -/
theorem differenceWalk_succ (ω : WeightEnvironment) (m : ℕ) :
    differenceWalk ω (m + 1) = differenceWalk ω m + differenceStep ω m :=
  Finset.sum_range_succ _ _

/-- The difference of the two row sums is the walk position, in Lemma A.1. -/
theorem blockWeight_sub_blockWeightPrime (ω : WeightEnvironment) (m : ℕ) :
    blockWeight ω m 0 - blockWeightPrime ω m 0 = differenceWalk ω m := by
  -- Pair the lower and upper row sums before taking their difference.
  simp only [blockWeight, blockWeightPrime, Nat.zero_mul, Nat.zero_add]
  rw [← Finset.sum_sub_distrib, differenceWalk, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The paired step is measurable, in Lemma A.1. -/
theorem measurable_differenceStep (i : ℕ) : Measurable (fun ω => differenceStep ω i) :=
  (measurable_environment_eval _).sub (measurable_environment_eval _)

/-- Each finite walk position is integrable, in Lemma A.1. -/
theorem integrable_differenceWalk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (m : ℕ) :
    Integrable (fun ω => differenceWalk ω m) (environmentLaw μ) := by
  apply integrable_finsetSum
  intro i _
  exact (integrable_environment_eval μ hμ _).sub (integrable_environment_eval μ hμ _)

/-- The independent, identically distributed paired steps have mean zero, in Lemma A.1. -/
theorem integral_differenceStep (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (i : ℕ) :
    (∫ ω, differenceStep ω i ∂environmentLaw μ) = 0 := by
  unfold differenceStep
  rw [integral_sub (integrable_environment_eval μ hμ _)
    (integrable_environment_eval μ hμ _), integral_environment_eval μ hμ,
    integral_environment_eval μ hμ, sub_self]

private def pairedSite (p : ℕ × Bool) : Lattice :=
  if p.2 then ((p.1 : ℤ), 1) else ((p.1 + 1 : ℕ), 0)

private theorem pairedSite_injective : Function.Injective pairedSite := by
  intro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c <;> simp [pairedSite] at h ⊢ <;> omega

/-- The paired differences are mutually independent, in Lemma A.1. -/
theorem iIndepFun_differenceStep (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun i ω => differenceStep ω i) (environmentLaw μ) := by
  exact (iIndepFun_injective_site_blocks μ pairedSite pairedSite_injective).comp
    (fun _ (x : Bool → ℝ) => x false - x true)
    (fun _ => (measurable_pi_apply false).sub (measurable_pi_apply true))

/-- Every step has the same paired difference law, in Lemma A.1. -/
theorem identDistrib_differenceStep (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : ℕ) :
    IdentDistrib (fun ω => differenceStep ω i) (fun ω => differenceStep ω j)
      (environmentLaw μ) (environmentLaw μ) := by
  exact (identDistrib_injective_site_blocks μ pairedSite pairedSite_injective i j).comp
    ((measurable_pi_apply false).sub (measurable_pi_apply true))

private theorem martingale_differenceWalk_succ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Martingale (fun n ω => differenceWalk ω (n + 1))
      (Filtration.natural (fun n ω => differenceStep ω n)
        (fun n => (measurable_differenceStep n).stronglyMeasurable)) (environmentLaw μ) := by
  let ℱ := Filtration.natural (fun n ω => differenceStep ω n)
    (fun n => (measurable_differenceStep n).stronglyMeasurable)
  have hadapt : StronglyAdapted ℱ (fun n ω => differenceWalk ω (n + 1)) := by
    intro n
    have hnat := Filtration.stronglyAdapted_natural
      (fun i => (measurable_differenceStep i).stronglyMeasurable)
    have hsum := (Finset.range (n + 1)).stronglyMeasurable_fun_sum (fun i hi =>
      hnat.stronglyMeasurable_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    simpa only [differenceWalk, Finset.sum_apply] using hsum
  apply martingale_of_condExp_sub_eq_zero_nat hadapt
    (fun n => integrable_differenceWalk μ hμ (n + 1))
  intro n
  have hinc : ((fun ω => differenceWalk ω (n + 1 + 1)) -
      (fun ω => differenceWalk ω (n + 1))) =
      (fun ω => differenceStep ω (n + 1)) := by
    funext ω
    change differenceWalk ω (n + 1 + 1) - differenceWalk ω (n + 1) = _
    rw [differenceWalk_succ, add_sub_cancel_left]
  rw [hinc]
  exact ((iIndepFun_differenceStep μ).condExp_natural_ae_eq_of_lt
    (fun i => (measurable_differenceStep i).stronglyMeasurable) (Nat.lt_succ_self n)).trans
    (by rw [integral_differenceStep μ hμ]; rfl)

/-- Nonconstant weights give a nonzero paired step, in Lemma A.1. -/
theorem differenceStep_not_ae_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, x = c) :
    ¬ ∀ᵐ ω ∂environmentLaw μ, differenceStep ω 0 = 0 := by
  intro hzero
  -- Independent equal coordinates would each equal the marginal mean.
  let z : Lattice := (1, 0)
  let w : Lattice := (0, 1)
  have heq : (fun ω : Environment => ω w) =ᵐ[environmentLaw μ] (fun ω => ω z) := by
    filter_upwards [hzero] with ω hω
    exact (sub_eq_zero.mp hω).symm
  have hind := (iIndepFun_environment_eval μ).indepFun (show w ≠ z by decide)
  have hcond := condExp_indep_eq (measurable_environment_eval w).comap_le
    (measurable_environment_eval z).comap_le
    (comap_measurable (fun ω : Environment => ω w)).stronglyMeasurable hind
  have hself := condExp_of_stronglyMeasurable (measurable_environment_eval z).comap_le
    (comap_measurable (fun ω : Environment => ω z)).stronglyMeasurable
    (integrable_environment_eval μ hμ z)
  have hconst : (fun ω : Environment => ω z) =ᵐ[environmentLaw μ]
      (fun _ => ∫ x, x ∂μ) := by
    have h := (condExp_congr_ae (m := MeasurableSpace.comap
      (fun ω : Environment => ω z) inferInstance) heq).symm.trans hcond
    rw [hself, integral_environment_eval μ hμ] at h
    exact h
  apply hnonconstant
  refine ⟨∫ x, x ∂μ, ?_⟩
  have hmap := (ae_map_iff (measurable_environment_eval z).aemeasurable
    (measurableSet_eq_fun measurable_id measurable_const)).mpr hconst
  rwa [environmentLaw_map_eval] at hmap

/-- Expected absolute displacement is nondecreasing, in Lemma A.1. -/
theorem monotone_integral_abs_differenceWalk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Monotone (fun m => ∫ ω, |differenceWalk ω m| ∂environmentLaw μ) := by
  apply monotone_nat_of_le_succ
  intro m
  cases m with
  | zero => simp only [differenceWalk_zero, abs_zero, integral_zero]; positivity
  | succ n =>
    -- Conditional expectation and its norm contraction give the convexity step.
    have hmart := martingale_differenceWalk_succ μ hμ
    have heq := (hmart.condExp_ae_eq n (n + 1) (Nat.le_succ n)).symm
    have hnorm := integral_norm_condExp_le (μ := environmentLaw μ)
      (m := Filtration.natural (fun n ω => differenceStep ω n)
        (fun n => (measurable_differenceStep n).stronglyMeasurable) n)
      (fun ω => differenceWalk ω (n + 1 + 1))
    rw [← integral_congr_ae (heq.mono fun ω h => congrArg norm h)] at hnorm
    simpa only [Real.norm_eq_abs] using hnorm

/-- Expected absolute displacement is unbounded, in Lemma A.1. -/
theorem not_bddAbove_integral_abs_differenceWalk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, x = c) :
    ¬ BddAbove (Set.range (fun m => ∫ ω, |differenceWalk ω m| ∂environmentLaw μ)) := by
  rintro ⟨C, hC⟩
  -- An L¹ bound would force the martingale to converge almost everywhere.
  have hmart := martingale_differenceWalk_succ μ hμ
  have hbdd (n : ℕ) : eLpNorm (fun ω => differenceWalk ω (n + 1)) 1
      (environmentLaw μ) ≤ ENNReal.ofReal C := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (integrable_differenceWalk μ hμ (n + 1)).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_differenceWalk μ hμ (n + 1))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs] using hC ⟨n + 1, rfl⟩
  have hconv := hmart.submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le hbdd).trans_lt ENNReal.ofReal_lt_top)
  have hstep : ∀ᵐ ω ∂environmentLaw μ,
      Tendsto (fun n => differenceStep ω (n + 1)) atTop (𝓝 0) := by
    filter_upwards [hconv] with ω hω
    obtain ⟨c, hc⟩ := hω
    have h := (hc.comp (tendsto_add_atTop_nat 1)).sub hc
    simpa only [Function.comp_apply, differenceWalk_succ, add_sub_cancel_left, sub_self] using h
  -- Equal step laws and bounded convergence would then make a step zero.
  let F : ℝ → ℝ := fun x => min |x| 1
  have hF : Measurable F := (show Continuous F from continuous_abs.min continuous_const).measurable
  have hbound (n : ℕ) : ∀ᵐ ω ∂environmentLaw μ, ‖F (differenceStep ω n)‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun ω => by
      change |min |differenceStep ω n| 1| ≤ 1
      rw [abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _
  have hFi : Integrable (fun ω => F (differenceStep ω 0)) (environmentLaw μ) :=
    (integrable_const (1 : ℝ)).mono'
      (hF.comp (measurable_differenceStep 0)).aestronglyMeasurable (hbound 0)
  have hlim : Tendsto (fun n => ∫ ω, F (differenceStep ω (n + 1)) ∂environmentLaw μ)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (f := fun _ : Environment => (0 : ℝ))
      (fun _ : Environment => (1 : ℝ))
      (fun n => (hF.comp (measurable_differenceStep (n + 1))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => hbound (n + 1))
      (hstep.mono fun ω hω => by
        simpa [F, Function.comp_def] using hω.abs.min (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [Function.comp_apply, integral_zero] using h
  have hzero : (∫ ω, F (differenceStep ω 0) ∂environmentLaw μ) = 0 := by
    have heq (n : ℕ) := ((identDistrib_differenceStep μ (n + 1) 0).comp hF).integral_eq
    have hconst := hlim.congr heq
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun ω => le_min (abs_nonneg _) zero_le_one) hFi).mp hzero
  apply differenceStep_not_ae_zero μ hμ hnonconstant
  filter_upwards [hae] with ω hω
  change min |differenceStep ω 0| 1 = 0 at hω
  rcases (min_eq_iff.mp hω) with h | h
  · exact abs_eq_zero.mp h.1
  · norm_num at h

/-- Expected absolute displacement tends to infinity, in Lemma A.1. -/
theorem tendsto_integral_abs_differenceWalk_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, x = c) :
    Tendsto (fun m => ∫ ω, |differenceWalk ω m| ∂environmentLaw μ) atTop atTop := by
  apply (monotone_integral_abs_differenceWalk μ hμ).tendsto_atTop_atTop
  intro b
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp
    (not_bddAbove_integral_abs_differenceWalk μ hμ hnonconstant) b
  exact ⟨n, hn.le⟩

end LPP.NoThreeGeodesics
