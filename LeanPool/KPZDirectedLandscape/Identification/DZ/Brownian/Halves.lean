/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw

import LeanPool.KPZDirectedLandscape.Brownian.Bridge.Halves

/-! # Standardized half-line readouts of two-sided drifted Brownian paths

For a two-sided path `f` with diffusion `v` and drift `a` (host law `brownianLaw v a`), the
positive and negative standardized halves are `t ↦ (√v)⁻¹ (f t - a t)` and
`t ↦ (√v)⁻¹ (f (-t) + a t)` on `ℝ≥0`. Under `brownianLaw v a` each half has the standard one-sided
Wiener law `PathLaws.DL.standardWienerPathLaw` of the DOV package, and the two halves are
independent. These readouts connect the host's two-sided laws with the package's Karlin–McGregor
chamber formulas. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

open KPZDirectedLandscape.Brownian

/-- The positive standardized half `t ↦ (√v)⁻¹ (f t - a t)` of a two-sided path. -/
@[expose] noncomputable def posHalf (v : ℝ≥0) (a : ℝ) (f : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => (Real.sqrt (v : ℝ))⁻¹ * (f (t : ℝ) - a * (t : ℝ)), by fun_prop⟩

/-- The negative standardized half `t ↦ (√v)⁻¹ (f (-t) + a t)` of a two-sided path. -/
@[expose] noncomputable def negHalf (v : ℝ≥0) (a : ℝ) (f : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => (Real.sqrt (v : ℝ))⁻¹ * (f (-(t : ℝ)) - a * (-(t : ℝ))), by fun_prop⟩

theorem posHalf_apply (v : ℝ≥0) (a : ℝ) (f : C(ℝ, ℝ)) (t : ℝ≥0) :
    posHalf v a f t = (Real.sqrt (v : ℝ))⁻¹ * (f (t : ℝ) - a * (t : ℝ)) := rfl

theorem negHalf_apply (v : ℝ≥0) (a : ℝ) (f : C(ℝ, ℝ)) (t : ℝ≥0) :
    negHalf v a f t = (Real.sqrt (v : ℝ))⁻¹ * (f (-(t : ℝ)) - a * (-(t : ℝ))) := rfl

/-- Positive-time values recovered from the standardized half. -/
theorem eq_posHalf {v : ℝ≥0} (hv : 0 < v) (a : ℝ) (f : C(ℝ, ℝ)) (t : ℝ≥0) :
    f (t : ℝ) = a * (t : ℝ) + Real.sqrt (v : ℝ) * posHalf v a f t := by
  have hs : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hv)).ne'
  rw [posHalf_apply]
  field_simp
  ring

/-- Negative-time values recovered from the standardized half. -/
theorem eq_negHalf {v : ℝ≥0} (hv : 0 < v) (a : ℝ) (f : C(ℝ, ℝ)) (t : ℝ≥0) :
    f (-(t : ℝ)) = -(a * (t : ℝ)) + Real.sqrt (v : ℝ) * negHalf v a f t := by
  have hs : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hv)).ne'
  rw [negHalf_apply]
  field_simp
  ring

theorem measurable_posHalf (v : ℝ≥0) (a : ℝ) : Measurable (posHalf v a) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (((continuous_eval_const (t : ℝ)).measurable).sub_const _).const_mul _

theorem measurable_negHalf (v : ℝ≥0) (a : ℝ) : Measurable (negHalf v a) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (((continuous_eval_const (-(t : ℝ))).measurable).sub_const _).const_mul _

/-- A process whose paths are read from a measurable continuous-path map is Brownian under the
pushforward law. -/
theorem isBrownianReal_eval_map {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (Φ : S → C(ℝ≥0, ℝ)) (hΦ : Measurable Φ) (h : IsBrownianReal (fun t s => Φ s t) μ) :
    IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) (μ.map Φ) where
  hasLaw I := by
    have hR : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) :=
      measurable_pi_iff.2 fun t => continuous_eval_const (t : ℝ≥0) |>.measurable
    refine ⟨hR.aemeasurable, ?_⟩
    rw [Measure.map_map hR hΦ]
    exact (h.hasLaw I).map_eq
  cont := ae_of_all _ fun w => w.continuous

/-- Uniqueness of the one-sided Wiener law, in pushforward form. -/
theorem map_eq_standardWienerPathLaw {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] (Φ : S → C(ℝ≥0, ℝ)) (hΦ : Measurable Φ)
    (h : IsBrownianReal (fun t s => Φ s t) μ) :
    μ.map Φ = (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
  have hP : IsProbabilityMeasure (μ.map Φ) := inferInstance
  have hu := (Classical.choose_spec PathLaws.existsUnique_isBrownianReal_eval).2
    ⟨μ.map Φ, hP⟩ (isBrownianReal_eval_map Φ hΦ h)
  exact congrArg (fun W : ProbabilityMeasure C(ℝ≥0, ℝ) => (W : Measure C(ℝ≥0, ℝ))) hu

private theorem halves_spec {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    IsBrownianReal (fun t f => posHalf v a f t) (brownianLaw v a : Measure C(ℝ, ℝ)) ∧
      IsBrownianReal (fun t f => negHalf v a f t) (brownianLaw v a : Measure C(ℝ, ℝ)) ∧
      IndepFun (fun f t => posHalf v a f t) (fun f t => negHalf v a f t)
        (brownianLaw v a : Measure C(ℝ, ℝ)) :=
  (is_two_sided_brownian_iff_standardized_halves v hv a (brownianLaw v a)).1
    (is_two_sided_brownian_brownianLaw v a)

/-- The positive standardized half of `brownianLaw v a` is the standard Wiener law. -/
theorem map_posHalf_brownianLaw {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    (brownianLaw v a : Measure C(ℝ, ℝ)).map (posHalf v a) =
      (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
  map_eq_standardWienerPathLaw _ (measurable_posHalf v a) (halves_spec hv a).1

/-- The negative standardized half of `brownianLaw v a` is the standard Wiener law. -/
theorem map_negHalf_brownianLaw {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    (brownianLaw v a : Measure C(ℝ, ℝ)).map (negHalf v a) =
      (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
  map_eq_standardWienerPathLaw _ (measurable_negHalf v a) (halves_spec hv a).2.1

private theorem comap_eq_comap_pi (Φ : C(ℝ, ℝ) → C(ℝ≥0, ℝ)) :
    MeasurableSpace.comap Φ inferInstance =
      MeasurableSpace.comap (fun f t => Φ f t) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  rfl

/-- The two standardized halves of `brownianLaw v a` are independent. -/
theorem indepFun_posHalf_negHalf {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    IndepFun (posHalf v a) (negHalf v a) (brownianLaw v a : Measure C(ℝ, ℝ)) := by
  have h := (halves_spec hv a).2.2
  rw [IndepFun_iff_Indep] at h ⊢
  rw [comap_eq_comap_pi, comap_eq_comap_pi]
  exact h

/-- Splitting each member of an independent family into two independent readouts gives an
independent family indexed by `ι × Bool`. -/
theorem iIndepFun_split {Ω ι S T : Type*} [MeasurableSpace Ω] [Finite ι] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → S) (hX : iIndepFun X P) (h : ι → Bool → S → T)
    (hh : ∀ i b, Measurable (h i b))
    (hpair : ∀ i, IndepFun (h i true ∘ X i) (h i false ∘ X i) P) :
    iIndepFun (fun p : ι × Bool => h p.1 p.2 ∘ X p.1) P := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro F A hA
  let A' : ι × Bool → Set T := fun p => if p ∈ F then A p else univ
  have hA' (p : ι × Bool) : MeasurableSet (A' p) := by
    by_cases hp : p ∈ F
    · simp only [A', hp, ite_true]
      exact hA p hp
    · simp only [A', hp, ite_false, MeasurableSet.univ]
  have hinter : (⋂ p ∈ F, (h p.1 p.2 ∘ X p.1) ⁻¹' A p) =
      ⋂ p, (h p.1 p.2 ∘ X p.1) ⁻¹' A' p := by
    ext ω
    simp only [mem_iInter, mem_preimage, Function.comp_apply, A']
    constructor
    · intro hω p
      by_cases hp : p ∈ F
      · simpa only [hp, ite_true] using hω p hp
      · simp only [hp, ite_false, mem_univ]
    · intro hω p hp
      simpa only [hp, ite_true] using hω p
  have hprod : (∏ p ∈ F, P ((h p.1 p.2 ∘ X p.1) ⁻¹' A p)) =
      ∏ p, P ((h p.1 p.2 ∘ X p.1) ⁻¹' A' p) := by
    rw [← Finset.prod_subset (Finset.subset_univ F)]
    · apply Finset.prod_congr rfl
      intro p hp
      simp only [A', hp, ite_true]
    · intro p _ hp
      simp only [A', hp, ite_false, preimage_univ, measure_univ]
  rw [hinter, hprod]
  let B : ι → Set S := fun i => h i true ⁻¹' A' (i, true) ∩ h i false ⁻¹' A' (i, false)
  have hB (i : ι) : MeasurableSet (B i) :=
    ((hh i true) (hA' _)).inter ((hh i false) (hA' _))
  have hinter2 : (⋂ p, (h p.1 p.2 ∘ X p.1) ⁻¹' A' p) = ⋂ i, X i ⁻¹' B i := by
    ext ω
    simp only [mem_iInter, mem_preimage, Function.comp_apply, B, mem_inter_iff]
    constructor
    · intro hω i
      exact ⟨hω (i, true), hω (i, false)⟩
    · intro hω p
      rcases p with ⟨i, b⟩
      cases b
      · exact (hω i).2
      · exact (hω i).1
  rw [hinter2]
  have hX' := hX.measure_inter_preimage_eq_mul Finset.univ (sets := B) (fun i _ => hB i)
  simp only [Finset.mem_univ, iInter_true] at hX'
  rw [hX', Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have hpi := (hpair i).measure_inter_preimage_eq_mul (A' (i, true)) (A' (i, false))
    (hA' _) (hA' _)
  rw [Fintype.prod_bool]
  exact hpi

end KPZIdentification.DZ.Brownian
