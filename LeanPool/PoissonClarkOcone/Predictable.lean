/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/PointProcess/ClarkOcone/Basic.lean
-/

public import LeanPool.PoissonClarkOcone.DifferenceOperator
public import LeanPool.PoissonClarkOcone.History

/-!
# Strict-past σ-algebras and predictable integrands

## Main declarations

* `MeasureTheory.productLeftHistory`: the σ-algebra of the configuration strictly before time `u`,
  the supremum of `productHistoryFiltration Y r` over `r < u`.
* `MeasureTheory.IsPredictableConfigIntegrand`: jointly measurable integrands whose value at
  `(t, y)` depends only on the strict past of `t`.
* `MeasureTheory.eq_of_measurable_productLeftHistory`,
  `MeasureTheory.eq_of_measurable_productLeftHistory_add_dirac`: a function of the strict past does
  not see the present and the future.
* `MeasureTheory.poissonKabanovInt_of_predictable`: for a predictable integrand, the shift by a
  Dirac mass in the compensator disappears.
-/

public section
noncomputable section

open MeasureTheory Set

namespace MeasureTheory

/-! ### Left-Limit Product History `σ`-Algebra and Predictable Integrands -/

section ProductLeftHistory

variable (Y : Type*) [MeasurableSpace Y]

/-- The **left-limit history `σ`-algebra** `ℋ_{u-} := ⨆ r < u, ℋ_r` on configuration space
`Measure (ℝ × Y)` at time `u : ℝ`. -/
@[instance_reducible]
def productLeftHistory (u : ℝ) : MeasurableSpace (Measure (ℝ × Y)) :=
  ⨆ r < u, productHistoryFiltration Y r

/-- Definitional expansion of `productLeftHistory`. -/
lemma productLeftHistory_def (u : ℝ) :
    productLeftHistory Y u = ⨆ r < u, productHistoryFiltration Y r := (rfl)

variable {Y}

/-- A configuration integrand `U : (ℝ × Y) × Measure (ℝ × Y) → ℝ` is **predictable** if it is
jointly measurable and for every `p = (p₁, p₂) ∈ ℝ × Y`, the section `μ ↦ U (p, μ)` is
`productLeftHistory Y p.1`-measurable. -/
def IsPredictableConfigIntegrand (U : (ℝ × Y) × Measure (ℝ × Y) → ℝ) : Prop :=
  Measurable U ∧ ∀ p : ℝ × Y, Measurable[productLeftHistory Y p.1] (fun μ ↦ U (p, μ))

/-- Characterization of `IsPredictableConfigIntegrand`. -/
@[simp, grind =] theorem isPredictableConfigIntegrand_iff
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} :
    IsPredictableConfigIntegrand U ↔
      Measurable U ∧ ∀ p : ℝ × Y, Measurable[productLeftHistory Y p.1] (fun μ ↦ U (p, μ)) :=
  Iff.rfl

/-- Constructor for `IsPredictableConfigIntegrand`. -/
theorem IsPredictableConfigIntegrand.mk {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hUm : Measurable U)
    (hUp : ∀ p : ℝ × Y, Measurable[productLeftHistory Y p.1] (fun μ ↦ U (p, μ))) :
    IsPredictableConfigIntegrand U :=
  isPredictableConfigIntegrand_iff.mpr ⟨hUm, hUp⟩

/-- Joint measurability of a predictable configuration integrand. -/
@[fun_prop] theorem IsPredictableConfigIntegrand.measurable
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U) :
    Measurable U :=
  (isPredictableConfigIntegrand_iff.mp hU).1

/-- Section measurability `μ ↦ U (p, μ)` with respect to `productLeftHistory Y p.1`. -/
theorem IsPredictableConfigIntegrand.measurable_apply
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U) (p : ℝ × Y) :
    Measurable[productLeftHistory Y p.1] (fun μ ↦ U (p, μ)) :=
  (isPredictableConfigIntegrand_iff.mp hU).2 p

/-- Subtraction preserves predictability. -/
theorem IsPredictableConfigIntegrand.sub {U V : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hU : IsPredictableConfigIntegrand U) (hV : IsPredictableConfigIntegrand V) :
    IsPredictableConfigIntegrand (fun q ↦ U q - V q) :=
  .mk (hU.measurable.sub hV.measurable) fun p ↦
    (hU.measurable_apply p).sub (hV.measurable_apply p)

/-- Monotonicity of `productLeftHistory Y` in time: `ℋ_{u₁-} ≤ ℋ_{u₂-}` for `u₁ ≤ u₂`. -/
theorem productLeftHistory_mono {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    productLeftHistory Y u₁ ≤ productLeftHistory Y u₂ :=
  iSup₂_le fun r hr ↦ le_iSup₂_of_le r (hr.trans_le hu) le_rfl

/-- Strict-past inclusion `productHistoryFiltration Y t ≤ productLeftHistory Y u` for `t < u`. -/
theorem productHistoryFiltration_le_productLeftHistory {t u : ℝ} (htu : t < u) :
    productHistoryFiltration Y t ≤ productLeftHistory Y u :=
  le_iSup₂_of_le t htu le_rfl

/-- Left-limit history is bounded by the present history:
`productLeftHistory Y u ≤ productHistoryFiltration Y u`. -/
theorem productLeftHistory_le_productHistoryFiltration (u : ℝ) :
    productLeftHistory Y u ≤ productHistoryFiltration Y u :=
  iSup₂_le fun _ hr ↦ (productHistoryFiltration Y).mono hr.le

/-- Left-limit history is a sub-`σ`-algebra of the ambient Giry `σ`-algebra on
`Measure (ℝ × Y)`. -/
theorem productLeftHistory_le (u : ℝ) :
    productLeftHistory Y u ≤ (inferInstance : MeasurableSpace (Measure (ℝ × Y))) :=
  (productLeftHistory_le_productHistoryFiltration u).trans
    ((productHistoryFiltration Y).le u)

/-- **Strict-past determination:** any `productLeftHistory Y u`-measurable map into a space with
measurable singletons depends on `μ` only through the family of restrictions
`(μ.restrict (Iic r ×ˢ univ))_{r < u}`. -/
theorem eq_of_measurable_productLeftHistory {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {u : ℝ} {F : Measure (ℝ × Y) → α}
    (hF : Measurable[productLeftHistory Y u] F) {μ₁ μ₂ : Measure (ℝ × Y)}
    (hμ : ∀ r < u, μ₁.restrict (Iic r ×ˢ univ) = μ₂.restrict (Iic r ×ˢ univ)) :
    F μ₁ = F μ₂ := by
  let ρ : Measure (ℝ × Y) → ∀ r : Iio u, Measure (ℝ × Y) :=
    fun μ r ↦ μ.restrict (Iic (r : ℝ) ×ˢ univ)
  have hle_comap : productLeftHistory Y u ≤ MeasurableSpace.comap ρ inferInstance := by
    refine iSup₂_le fun r hr ↦ ?_
    rw [productHistoryFiltration_apply]
    have hcomp : (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iic r ×ˢ univ)) =
        (fun f : (∀ s : Iio u, Measure (ℝ × Y)) ↦ f ⟨r, hr⟩) ∘ ρ := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_apply (a := (⟨r, hr⟩ : Iio u))).comap_le
  obtain ⟨S, _, hS⟩ := MeasurableSpace.measurableSet_comap.mp
    ((hF.mono hle_comap le_rfl) (measurableSet_singleton (F μ₁)))
  have h1 : ρ μ₁ ∈ S := by
    change μ₁ ∈ ρ ⁻¹' S
    rw [hS]; exact mem_singleton (F μ₁)
  have h2 : μ₂ ∈ F ⁻¹' {F μ₁} := by
    rw [← hS]; change ρ μ₂ ∈ S
    have hρ : ρ μ₁ = ρ μ₂ := funext fun ⟨r, hr⟩ ↦ hμ r hr
    rwa [← hρ]
  exact (mem_singleton_iff.mp h2).symm

/-- **Present-and-future Dirac-addition invariance:** any `productLeftHistory Y u`-measurable
functional is invariant under adding `Measure.dirac (v, θ)` whenever `u ≤ v` (including
`v = u`). -/
theorem eq_of_measurable_productLeftHistory_add_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {u v : ℝ} (huv : u ≤ v) (θ : Y) {F : Measure (ℝ × Y) → α}
    (hF : Measurable[productLeftHistory Y u] F) (μ : Measure (ℝ × Y)) :
    F (μ + Measure.dirac (v, θ)) = F μ := by
  refine eq_of_measurable_productLeftHistory hF fun r hr ↦ ?_
  have hnot : (v, θ) ∉ Iic r ×ˢ (univ : Set Y) :=
    fun hmem ↦ (hr.trans_le huv).not_ge (mem_Iic.mp hmem.1)
  have hdir : (Measure.dirac (v, θ)).restrict (Iic r ×ˢ (univ : Set Y)) = 0 :=
    Measure.restrict_eq_zero.mpr
      (by rw [Measure.dirac_apply' _ (measurableSet_Iic.prod MeasurableSet.univ)]; simp [hnot])
  rw [Measure.restrict_add, hdir, add_zero]

/-- **Unshifted divergence for predictable integrands:** if `U` is predictable, then
`U (p, μ + Measure.dirac p) = U (p, μ)` for all `p` and `μ`, so `poissonKabanovInt Λ U μ`
reduces pointwise to `(∫ p, U (p, μ) ∂μ) - ∫ p, U (p, μ) ∂Λ`. -/
theorem poissonKabanovInt_of_predictable {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hU : IsPredictableConfigIntegrand U) (Λ : Measure (ℝ × Y)) (μ : Measure (ℝ × Y)) :
    poissonKabanovInt Λ U μ = (∫ p, U (p, μ) ∂μ) - ∫ p, U (p, μ) ∂Λ := by
  rw [poissonKabanovInt_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  exact eq_of_measurable_productLeftHistory_add_dirac le_rfl p.2 (hU.measurable_apply p) μ

end ProductLeftHistory

end MeasureTheory
