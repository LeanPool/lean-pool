/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Relative entropy along an increasing sequence of observations

Let `Yₙ : Ω → Sₙ` be measurable maps whose σ-algebras `σ(Yₙ)` increase and generate the
σ-algebra of `Ω`. For finite measures `μ` and `ν` on `Ω`, the relative entropy of the laws of
`Yₙ` converges to the relative entropy of `μ` and `ν`:
`klDiv (μ ∘ Yₙ⁻¹) (ν ∘ Yₙ⁻¹) → klDiv μ ν` in `[0, ∞]`, the value `∞` included.

The upper bound is the data processing inequality `InformationTheory.klDiv_map_le`. For the
lower bound, take a bounded measurable `f` in the variational formula
`klDiv μ ν = sup_f (∫ f dμ - ∫ (exp f - 1) dν)` (Tau Ceti's
`TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one`). By Lévy's upward theorem
(`MeasureTheory.Integrable.tendsto_ae_condExp`) the conditional expectations of `f` given
`σ(Yₙ)` under `μ + ν` converge to `f` almost everywhere; truncated to the bounds of `f`, they
are bounded functions of `Yₙ` (Doob–Dynkin, `StronglyMeasurable.exists_eq_measurable_comp`),
so each of them gives a lower bound for the relative entropy of the laws of `Yₙ`, and these
lower bounds converge to the value at `f` by dominated convergence.

## Main results

* `tendsto_klDiv_map_of_iSup_comap_eq`: `klDiv (μ.map (Y n)) (ν.map (Y n)) → klDiv μ ν`.
* `klDiv_eq_iSup_klDiv_map_of_iSup_comap_eq`: `klDiv μ ν = ⨆ n, klDiv (μ.map (Y n)) (ν.map (Y n))`.
-/

@[expose] public section

open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
  {Y : ∀ n, Ω → S n}

/-- A function bounded in absolute value by `D` and a.e. strongly measurable is integrable for
a finite measure. -/
theorem integrable_of_abs_le {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g μ) {D : ℝ} (hD : ∀ x, |g x| ≤ D) : Integrable g μ :=
  Integrable.of_bound hg D (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hD x))

/-- **Relative entropy along increasing observations.** If the σ-algebras `σ(Yₙ)` increase and
generate the σ-algebra of `Ω`, then for finite measures `μ` and `ν`,
`klDiv (μ ∘ Yₙ⁻¹) (ν ∘ Yₙ⁻¹) → klDiv μ ν` in `[0, ∞]`. -/
theorem tendsto_klDiv_map_of_iSup_comap_eq (hY : ∀ n, Measurable (Y n))
    (hmono : Monotone fun n => MeasurableSpace.comap (Y n) inferInstance)
    (hgen : ⨆ n, MeasurableSpace.comap (Y n) inferInstance = mΩ)
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto (fun n => klDiv (μ.map (Y n)) (ν.map (Y n))) atTop (𝓝 (klDiv μ ν)) := by
  let ℱ : Filtration ℕ mΩ := ⟨fun n => MeasurableSpace.comap (Y n) inferInstance, hmono,
    fun n => (hY n).comap_le⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_
    (limsup_le_of_le (h := Eventually.of_forall fun n => klDiv_map_le μ ν (hY n)))
  rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf => iSup_le fun ⟨C, hC⟩ => ?_
  set ρ : Measure Ω := μ + ν with hρ
  set D : ℝ := |C|
  have hfD : ∀ x, |f x| ≤ D := fun x => (hC x).trans (le_abs_self C)
  let cl : ℝ → ℝ := fun x => max (-D) (min D x)
  have hcl : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclD : ∀ x, |cl x| ≤ D := fun x => by
    have hD0 : 0 ≤ D := abs_nonneg C
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclf : ∀ x, cl (f x) = f x := fun x => by
    have := abs_le.1 (hfD x)
    simp only [cl, min_eq_right this.2, max_eq_right this.1]
  have hfint : Integrable f ρ := integrable_of_abs_le hf.aestronglyMeasurable hfD
  have hfsm : StronglyMeasurable[⨆ n, ℱ n] f := by
    have h : (⨆ n, ℱ n) = mΩ := hgen
    rw [h]
    exact hf.stronglyMeasurable
  have hlim := hfint.tendsto_ae_condExp hfsm
  set c : ℕ → Ω → ℝ := fun n => ρ[f | ℱ n] with hc
  have hcm : ∀ n, StronglyMeasurable (c n) := fun n =>
    stronglyMeasurable_condExp.mono (ℱ.le n)
  obtain ⟨h, hhm, hh⟩ : ∃ h : ∀ n, S n → ℝ, (∀ n, StronglyMeasurable (h n)) ∧
      ∀ n, c n = h n ∘ Y n := by
    have := fun n => (stronglyMeasurable_condExp (m := ℱ n) (μ := ρ) (f := f)
      ).exists_eq_measurable_comp
    choose h hhm hh using this
    exact ⟨h, hhm, hh⟩
  -- the lower bound given by the truncated conditional expectation
  have hJ : ∀ n, ENNReal.ofReal (∫ x, cl (c n x) ∂μ - ∫ x, (Real.exp (cl (c n x)) - 1) ∂ν) ≤
      klDiv (μ.map (Y n)) (ν.map (Y n)) := by
    intro n
    have hk : Measurable fun s => cl (h n s) := hcl.measurable.comp (hhm n).measurable
    have hk1 : Integrable (fun s => cl (h n s)) (μ.map (Y n)) :=
      integrable_of_abs_le hk.aestronglyMeasurable fun s => hclD _
    have hk3 : Integrable (fun s => Real.exp (cl (h n s))) (ν.map (Y n)) :=
      integrable_of_abs_le (Real.continuous_exp.measurable.comp hk).aestronglyMeasurable
        fun s => by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans (hclD _))
    have := TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hk1 hk3
    rw [integral_map (hY n).aemeasurable hk.aestronglyMeasurable,
      integral_map (f := fun s => Real.exp (cl (h n s)) - 1) (hY n).aemeasurable
        ((Real.continuous_exp.measurable.comp hk).sub_const 1).aestronglyMeasurable] at this
    simpa only [hh n, Function.comp_apply] using this
  -- convergence of the lower bounds
  have hae : ∀ᵐ x ∂ρ, Tendsto (fun n => cl (c n x)) atTop (𝓝 (f x)) := by
    filter_upwards [hlim] with x hx
    have := (hcl.tendsto (f x)).comp hx
    rw [hclf] at this
    exact this
  have hμ : Tendsto (fun n => ∫ x, cl (c n x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => D)
      (fun n => (hcl.comp_stronglyMeasurable (hcm n)).aestronglyMeasurable)
      (integrable_const D) (fun n => ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hclD _))
      (ae_add_measure_iff.1 hae).1
  have hν : Tendsto (fun n => ∫ x, (Real.exp (cl (c n x)) - 1) ∂ν) atTop
      (𝓝 (∫ x, (Real.exp (f x) - 1) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp D + 1)
      (fun n => ((Real.continuous_exp.comp hcl).comp_stronglyMeasurable (hcm n)
        ).aestronglyMeasurable.sub aestronglyMeasurable_const)
      (integrable_const _) (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (Real.exp_pos _), abs_one]
      gcongr
      exact (le_abs_self _).trans (hclD _)
    · filter_upwards [(ae_add_measure_iff.1 hae).2] with x hx
      exact ((Real.continuous_exp.tendsto _).comp hx).sub_const 1
  have hlimJ := (ENNReal.continuous_ofReal.tendsto _).comp (hμ.sub hν)
  calc ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (Real.exp (f x) - 1) ∂ν)
      = liminf (fun n => ENNReal.ofReal
          (∫ x, cl (c n x) ∂μ - ∫ x, (Real.exp (cl (c n x)) - 1) ∂ν)) atTop :=
        hlimJ.liminf_eq.symm
    _ ≤ liminf (fun n => klDiv (μ.map (Y n)) (ν.map (Y n))) atTop :=
        liminf_le_liminf (Eventually.of_forall hJ)

/-- **Relative entropy as a supremum over increasing observations.** If the σ-algebras `σ(Yₙ)`
increase and generate the σ-algebra of `Ω`, then for finite measures `μ` and `ν`,
`klDiv μ ν = ⨆ n, klDiv (μ ∘ Yₙ⁻¹) (ν ∘ Yₙ⁻¹)`. -/
theorem klDiv_eq_iSup_klDiv_map_of_iSup_comap_eq (hY : ∀ n, Measurable (Y n))
    (hmono : Monotone fun n => MeasurableSpace.comap (Y n) inferInstance)
    (hgen : ⨆ n, MeasurableSpace.comap (Y n) inferInstance = mΩ)
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν = ⨆ n, klDiv (μ.map (Y n)) (ν.map (Y n)) := by
  refine le_antisymm ?_ (iSup_le fun n => klDiv_map_le μ ν (hY n))
  exact le_of_tendsto' (tendsto_klDiv_map_of_iSup_comap_eq hY hmono hgen μ ν)
    fun n => le_iSup (fun n => klDiv (μ.map (Y n)) (ν.map (Y n))) n

end ProbabilityTheory.MarkedPointProcess
