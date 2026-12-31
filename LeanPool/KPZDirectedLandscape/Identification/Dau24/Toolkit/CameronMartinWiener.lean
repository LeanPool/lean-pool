/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import Mathlib.MeasureTheory.Measure.WithDensity
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.GaussianTilt
import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Dau24 toolkit: Cameron–Martin for finite linear functionals of the Wiener path

The Cameron–Martin formula on the DOV package's path type `C(ℝ≥0, ℝ)`, under the package's
standard Wiener law `standardWienerPathLaw`, for shifts that are Cameron–Martin duals of finite
linear functionals. For finitely many times `τ i` and coefficients `α i`, put

* `L(w) = ∑ i, α i * w (τ i)` (`dau24CMFunctional`),
* `h(t) = ∑ i, α i * min t (τ i)` (`dau24CMShift`, the covariance of `w t` with `L`),
* `E = ∑ i, ∑ j, α i * α j * min (τ i) (τ j)` (`dau24CMEnergy`, the variance of `L`).

Then the law of `w + h` is the Wiener law with density `exp (L(w) - E / 2)`. Every continuous
path that is piecewise linear on `[0, ∞)` with finitely many kinks, starts at `0` and is
eventually constant is such an `h` (e.g. the tent of Dau24 Lemma 3.3, see
`CameronMartinBridge`).

This replaces, on the package carrier and for the package's one-sided Wiener law, the host's
two-sided `KPZDirectedLandscape.Brownian.map_addClippedDrifts_eq_withDensity` (host carrier
`C(ℝ, ℝ)`, two-sided variance-2 Wiener law); the proof is independent of the host.

Proof: finite-dimensional laws determine the measure (`eq_of_finset_eval_map_eq_on_dense`). On
a finite family of evaluations `Y`, regress `Y` on `L`: `Y = R + L • β` with `R` independent of
`L` (jointly Gaussian and uncorrelated), and `L ~ N(0, E)`; then the one-dimensional tilt
`dau24_lintegral_tilt_indep` shifts `Y` by `E • β = h`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Toolkit

open PathLaws PathLaws.DL

variable {ι : Type*} [Fintype ι]

/-- The Cameron–Martin shift `t ↦ ∑ i, α i * min t (τ i)` of the functional
`w ↦ ∑ i, α i * w (τ i)`. -/
@[expose] noncomputable def dau24CMShift (τ : ι → ℝ≥0) (α : ι → ℝ) : C(ℝ≥0, ℝ) :=
  ⟨fun t => ∑ i, α i * min (t : ℝ) (τ i), by fun_prop⟩

/-- The finite linear functional `w ↦ ∑ i, α i * w (τ i)`. -/
@[expose] noncomputable def dau24CMFunctional (τ : ι → ℝ≥0) (α : ι → ℝ) (w : C(ℝ≥0, ℝ)) : ℝ :=
  ∑ i, α i * w (τ i)

/-- The Wiener variance `∑ i, ∑ j, α i * α j * min (τ i) (τ j)` of the functional. -/
@[expose] noncomputable def dau24CMEnergy (τ : ι → ℝ≥0) (α : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, α i * α j * min (τ i : ℝ) (τ j)

theorem dau24CMShift_apply (τ : ι → ℝ≥0) (α : ι → ℝ) (t : ℝ≥0) :
    dau24CMShift τ α t = ∑ i, α i * min (t : ℝ) (τ i) := rfl

theorem dau24_measurable_cmFunctional (τ : ι → ℝ≥0) (α : ι → ℝ) :
    Measurable (dau24CMFunctional τ α) :=
  Finset.measurable_sum _ fun i _ => (ContinuousMap.measurable_eval (τ i)).const_mul (α i)

private theorem memLp_eval (t : ℝ≥0) :
    MemLp (fun w : C(ℝ≥0, ℝ) => w t) 2 (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
  (standardWienerPathLaw_isBrownian.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

private theorem memLp_functional (τ : ι → ℝ≥0) (α : ι → ℝ) :
    MemLp (dau24CMFunctional τ α) 2 (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
  unfold dau24CMFunctional
  exact memLp_finsetSum _ fun i _ => (memLp_eval (τ i)).const_mul (α i)

private theorem cov_eval_functional (τ : ι → ℝ≥0) (α : ι → ℝ) (t : ℝ≥0) :
    cov[fun w : C(ℝ≥0, ℝ) => w t, dau24CMFunctional τ α;
      (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] = dau24CMShift τ α t := by
  unfold dau24CMFunctional
  rw [covariance_fun_sum_right (fun i => (memLp_eval (τ i)).const_mul (α i)) (memLp_eval t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariance_const_mul_right, standardWienerPathLaw_isBrownian.covariance_fun_eval,
    NNReal.coe_min]

private theorem variance_functional (τ : ι → ℝ≥0) (α : ι → ℝ) :
    Var[dau24CMFunctional τ α; (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] =
      dau24CMEnergy τ α := by
  rw [← covariance_self (memLp_functional τ α).aemeasurable]
  conv_lhs => enter [1]; unfold dau24CMFunctional
  rw [covariance_fun_sum_left (fun i => (memLp_eval (τ i)).const_mul (α i))
    (memLp_functional τ α)]
  unfold dau24CMEnergy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariance_const_mul_left, cov_eval_functional, dau24CMShift_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem integral_functional (τ : ι → ℝ≥0) (α : ι → ℝ) :
    (∫ w, dau24CMFunctional τ α w ∂(standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) = 0 := by
  unfold dau24CMFunctional
  rw [integral_finsetSum _ fun i _ => ((memLp_eval (τ i)).const_mul (α i)).integrable
    one_le_two]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul]
  have := standardWienerPathLaw_isBrownian.integral_eval (τ i)
  rw [this, mul_zero]

/-- The finite-dimensional Cameron–Martin identity: for evaluations at finitely many times
`σ s`, tilting by `exp (L - E / 2)` equals shifting by `h`. -/
theorem dau24_lintegral_eval_tilt (τ : ι → ℝ≥0) (α : ι → ℝ)
    {S : Type*} [Finite S] (σ : S → ℝ≥0) (g : (S → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w, g (fun s => w (σ s)) *
        ENNReal.ofReal (Real.exp (dau24CMFunctional τ α w - dau24CMEnergy τ α / 2))
        ∂(standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) =
      ∫⁻ w, g (fun s => w (σ s) + dau24CMShift τ α (σ s))
        ∂(standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
  classical
  set P := (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))
  set L := dau24CMFunctional τ α
  set E := dau24CMEnergy τ α
  let : Fintype S := Fintype.ofFinite S
  have hE : 0 ≤ E := by
    have := variance_nonneg (dau24CMFunctional τ α) P
    rwa [variance_functional] at this
  let β : S → ℝ := fun s => dau24CMShift τ α (σ s) / E
  -- The regression coefficient recovers the shift, also when `E = 0`.
  have hβ (s : S) : E * β s = dau24CMShift τ α (σ s) := by
    by_cases h0 : E = 0
    · rw [← cov_eval_functional]
      rw [dau24_covariance_eq_zero_of_variance_eq_zero (memLp_eval (σ s))
        (memLp_functional τ α) ((variance_functional τ α).trans h0), h0, zero_mul]
    · exact mul_div_cancel₀ _ h0
  let R : C(ℝ≥0, ℝ) → S → ℝ := fun w s => w (σ s) - β s * L w
  have mL : Measurable L := dau24_measurable_cmFunctional τ α
  have mR : Measurable R := Measurable.of_eval fun s =>
    (ContinuousMap.measurable_eval (σ s)).sub (mL.const_mul (β s))
  -- `R` and `L` are jointly Gaussian and uncorrelated, hence independent.
  let I₀ : Finset ℝ≥0 := Finset.univ.image τ
  have hτ (i : ι) (I : Finset ℝ≥0) (hI : I₀ ⊆ I) : τ i ∈ I :=
    hI (Finset.mem_image_of_mem τ (Finset.mem_univ i))
  let comb (I : Finset ℝ≥0) (hI : I₀ ⊆ I) : (I → ℝ) →L[ℝ] ℝ :=
    ∑ i, α i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨τ i, hτ i I hI⟩
  have hcomb (I : Finset ℝ≥0) (hI : I₀ ⊆ I) (w : C(ℝ≥0, ℝ)) :
      comb I hI (I.restrict (fun t => w t)) = L w := by
    simp [comb, L, dau24CMFunctional, Finset.restrict_def]
  have hG : IsGaussianProcess (Sum.elim (fun s w => R w s) (fun (_ : Unit) w => L w)) P := by
    apply standardWienerPathLaw_isBrownian.isGaussianProcess.of_isGaussianProcess
    rintro (s | u)
    · refine ⟨insert (σ s) I₀, ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : (insert (σ s) I₀ : Finset ℝ≥0) => ℝ) ⟨σ s, Finset.mem_insert_self _ _⟩ -
          β s • comb _ (Finset.subset_insert _ _), fun w => ?_⟩
      simp only [Sum.elim_inl, FunLike.coe_sub, FunLike.coe_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcomb]
      rfl
    · exact ⟨I₀, comb I₀ subset_rfl, fun w => (hcomb I₀ subset_rfl w).symm⟩
  have hcov (s : S) (u : Unit) :
      cov[(fun s w => R w s) s, (fun (_ : Unit) w => L w) u; P] = 0 := by
    change cov[fun w => w (σ s) - β s * L w, L; P] = 0
    rw [covariance_fun_sub_left (memLp_eval (σ s)) ((memLp_functional τ α).const_mul _)
      (memLp_functional τ α), covariance_const_mul_left,
      covariance_self (memLp_functional τ α).aemeasurable, cov_eval_functional,
      variance_functional, mul_comm, hβ, sub_self]
  have hind0 := hG.indepFun_of_covariance_eq_zero
    (fun s => ((measurable_pi_apply s).comp mR).aemeasurable)
    (fun _ => mL.aemeasurable) hcov
  have hind : IndepFun R L P := hind0.comp measurable_id (measurable_pi_apply ())
  -- The functional is centered Gaussian with variance `E`.
  have hlaw : P.map L = gaussianReal 0 E.toNNReal := by
    have hL := (hG.hasGaussianLaw_eval (Sum.inr ())).map_eq_gaussianReal
    simp only [Sum.elim_inr] at hL
    rw [hL, integral_functional, variance_functional]
  have hv : ((E.toNNReal : ℝ≥0) : ℝ) = E := Real.coe_toNNReal _ hE
  have key := dau24_lintegral_tilt_indep mR mL hind E.toNNReal hlaw β g hg
  rw [hv] at key
  have e1 (w : C(ℝ≥0, ℝ)) : R w + L w • β = fun s => w (σ s) := by
    funext s
    simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 (w : C(ℝ≥0, ℝ)) :
      R w + (L w + E) • β = fun s => w (σ s) + dau24CMShift τ α (σ s) := by
    funext s
    simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hβ s]
    ring
  simp only [e1, e2] at key
  exact key

/-- **Cameron–Martin on the package path type.** The standard Wiener law shifted by
`dau24CMShift τ α` has density `exp (L - E / 2)` with respect to the Wiener law. -/
theorem dau24_map_add_cmShift (τ : ι → ℝ≥0) (α : ι → ℝ) :
    (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map (fun w => w + dau24CMShift τ α) =
      (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).withDensity (fun w =>
        ENNReal.ofReal (Real.exp (dau24CMFunctional τ α w - dau24CMEnergy τ α / 2))) := by
  set P := (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))
  set ρ := fun w => ENNReal.ofReal (Real.exp (dau24CMFunctional τ α w - dau24CMEnergy τ α / 2))
  have mρ : Measurable ρ :=
    (Real.measurable_exp.comp ((dau24_measurable_cmFunctional τ α).sub_const _)).ennreal_ofReal
  have mshift : Measurable (fun w : C(ℝ≥0, ℝ) => w + dau24CMShift τ α) :=
    (continuous_id.add continuous_const).measurable
  -- Total mass one: the empty family of evaluations.
  have hmass : (∫⁻ w, ρ w ∂P) = 1 := by
    have h := dau24_lintegral_eval_tilt τ α (S := Empty) (fun e => e.elim) (fun _ => 1)
      measurable_const
    simp only [one_mul, lintegral_const, measure_univ, mul_one] at h
    exact h
  have : IsFiniteMeasure (P.withDensity ρ) := isFiniteMeasure_withDensity (by rw [hmass]; simp)
  have : IsProbabilityMeasure (P.map (fun w => w + dau24CMShift τ α)) :=
    (Measure.isProbabilityMeasure_map_iff mshift.aemeasurable).2 inferInstance
  apply eq_of_finset_eval_map_eq_on_dense _ _ Set.univ dense_univ
  intro F
  have mE : Measurable (fun f : C(ℝ≥0, ℝ) => fun u : F => f u.val.val) :=
    Measurable.of_eval fun u => ContinuousMap.measurable_eval _
  ext B hB
  rw [Measure.map_apply mE hB, Measure.map_apply mE hB, Measure.map_apply mshift (mE hB),
    withDensity_apply _ (mE hB)]
  have h := dau24_lintegral_eval_tilt τ α (fun u : F => u.val.val) (B.indicator 1)
    (measurable_one.indicator hB)
  rw [← lintegral_indicator_one (mshift (mE hB)), ← lintegral_indicator (mE hB)]
  convert h.symm using 2
  · funext w
    simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
    rfl
  · funext w
    simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
    split_ifs with h1 h2 h2
    · simp [ρ]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp

end KPZIdentification.Dau24.Toolkit
