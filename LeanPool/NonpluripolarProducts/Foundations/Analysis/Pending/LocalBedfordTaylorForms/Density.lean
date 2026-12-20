/-
Copyright (c) 2026 Mingchen Xia, Jian Wang, and Siqi He. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mingchen Xia, Jian Wang, Siqi He
-/

-- Modified for Lean Pool.

module

public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.ConstantFormProducts
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.LocalBedfordTaylorSmooth
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.LocalCurrentLebesgue

/-! # Independence of the representing measure for weighted currents -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions ContDiff

namespace SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorForms

open FirstPass FirstPass.MongeAmpere StronglyPositiveForms LocalProductCurrents
  CoordinateWedgeAssoc ClosedProductCurrents LocalBedfordTaylorProducts LocalBedfordTaylorSmooth
  LocalBedfordTaylorLocality LocalCurrentLebesgue ConstantFormProducts

attribute [local instance] LocalCurrentLebesgue.addCommGroupFormSpan

variable {n : ℕ}

local notation "E" => ComplexModel n

variable {U : Opens (ComplexModel n)}

/-! ### `u T` does not depend on the representing measure -/

section MulBorel

/-- A bounded measurable function vanishing off a set of finite measure is integrable. -/
theorem integrable_of_bounded_of_vanishing {ρ : Measure E} {K : Set E} (hρK : ρ K < ⊤)
    {w : E → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) (hsupp : ∀ x ∉ K, w x = 0) :
    Integrable w ρ := by
  have hon : IntegrableOn w K ρ := Measure.integrableOn_of_bounded hρK.ne hw.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp hon
  by_contra h
  exact hx (hsupp x h)

/-- The positive part of a real density, as a density of measures. -/
def posDensity (d : E → ℝ) (x : E) : ENNReal := ((d x).toNNReal : ENNReal)

theorem integral_withDensity_posDensity (ρ : Measure E) {d : E → ℝ} (hd : Measurable d)
    (w : E → ℝ) : ∫ x, w x ∂(ρ.withDensity (posDensity d)) = ∫ x, max (d x) 0 * w x ∂ρ := by
  change ∫ x, w x ∂(ρ.withDensity fun x => ((d x).toNNReal : ENNReal)) = _
  rw [integral_withDensity_eq_integral_smul hd.real_toNNReal w]
  simp only [NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul]

theorem withDensity_posDensity_lt_top (ρ : Measure E) {K : Set E} (hK : MeasurableSet K)
    (hρK : ρ K < ⊤) {d : E → ℝ} {M : ℝ} (hdM : ∀ x ∈ K, |d x| ≤ M) :
    ρ.withDensity (posDensity d) K < ⊤ := by
  rw [withDensity_apply _ hK]
  calc ∫⁻ x in K, posDensity d x ∂ρ ≤ ∫⁻ _ in K, ((M.toNNReal : NNReal) : ENNReal) ∂ρ :=
        setLIntegral_mono measurable_const fun x hx => by
          simp only [posDensity, ENNReal.coe_le_coe]
          exact Real.toNNReal_le_toNNReal ((le_abs_self _).trans (hdM x hx))
    _ = (M.toNNReal : ENNReal) * ρ K := setLIntegral_const K _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hρK

/-- A positive measure carried by `U`, finite on the compact subsets of `U`, with a measurable
density bounded on the compact subsets of `U`. -/
structure IsLocalDensity (ρ : Measure E) (d : E → ℝ) : Prop where
  compl : ρ ((U : Set E)ᶜ) = 0
  lt_top : ∀ K : Set E, IsCompact K → K ⊆ U → ρ K < ⊤
  measurable : Measurable d
  bounded : IsLocallyBoundedOn d U

/-- A measurable bounded function vanishing off a compact subset of `U`. -/
structure IsTestWeight (w : E → ℝ) : Prop where
  measurable : Measurable w
  bounded : ∃ M, ∀ x, |w x| ≤ M
  support : ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, w x = 0

theorem IsLocalDensity.neg {ρ : Measure E} {d : E → ℝ} (h : IsLocalDensity (U := U) ρ d) :
    IsLocalDensity (U := U) ρ (fun x => -d x) where
  compl := h.compl
  lt_top := h.lt_top
  measurable := h.measurable.neg
  bounded K hK hKU := by
    obtain ⟨M, hM⟩ := h.bounded K hK hKU
    exact ⟨M, fun x hx => by rw [abs_neg]; exact hM x hx⟩

theorem IsLocalDensity.pos {ρ : Measure E} {d : E → ℝ} (h : IsLocalDensity (U := U) ρ d) :
    IsLocalDensity (U := U) ρ (fun x => max (d x) 0) where
  compl := h.compl
  lt_top := h.lt_top
  measurable := h.measurable.max measurable_const
  bounded K hK hKU := by
    obtain ⟨M, hM⟩ := h.bounded K hK hKU
    refine ⟨M, fun x hx => ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hM x hx)) ((abs_nonneg _).trans (hM x hx))

/-- A test function times a function bounded on the compact subsets of `U` is a test weight. -/
theorem isTestWeight_mul (ψ : 𝓓(U, ℝ)) {c : E → ℝ} (hc : Measurable c)
    (hcb : IsLocallyBoundedOn c U) : IsTestWeight (U := U) (fun x => ψ x * c x) := by
  obtain ⟨C, hC⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨M, hM⟩ := hcb _ ψ.hasCompactSupport ψ.tsupport_subset
  refine ⟨ψ.continuous.measurable.mul hc, ⟨|C| * |M|, fun x => ?_⟩, tsupport ψ,
    ψ.hasCompactSupport, ψ.tsupport_subset, fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]⟩
  by_cases hx : x ∈ tsupport ψ
  · rw [abs_mul]
    have h1 : |ψ x| ≤ |C| := by simpa [Real.norm_eq_abs] using (hC x).trans (le_abs_self C)
    exact mul_le_mul h1 ((hM x hx).trans (le_abs_self M)) (abs_nonneg _) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, abs_zero]
    positivity

theorem isTestWeight_testFunction (ψ : 𝓓(U, ℝ)) : IsTestWeight (U := U) (fun x => ψ x) := by
  have h := isTestWeight_mul ψ (c := fun _ => (1 : ℝ)) measurable_const
    (fun _ _ _ => ⟨1, fun _ _ => by simp⟩)
  simpa only [mul_one] using h

theorem IsLocalDensity.integrable {ρ : Measure E} {d : E → ℝ} (h : IsLocalDensity (U := U) ρ d)
    {w : E → ℝ} (hw : IsTestWeight (U := U) w) : Integrable (fun x => d x * w x) ρ := by
  obtain ⟨Mw, hMw⟩ := hw.bounded
  obtain ⟨K, hK, hKU, hwK⟩ := hw.support
  obtain ⟨Md, hMd⟩ := h.bounded K hK hKU
  refine integrable_of_bounded_of_vanishing (h.lt_top K hK hKU) (h.measurable.mul hw.measurable)
    (M := |Md| * |Mw|) (fun x => ?_) (fun x hx => by simp [hwK x hx])
  by_cases hx : x ∈ K
  · rw [abs_mul]
    exact mul_le_mul ((hMd x hx).trans (le_abs_self _)) ((hMw x).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  · rw [hwK x hx, mul_zero, abs_zero]
    positivity

theorem IsLocalDensity.integrable_withDensity {ρ : Measure E} {d : E → ℝ}
    (h : IsLocalDensity (U := U) ρ d) {w : E → ℝ} (hw : IsTestWeight (U := U) w) :
    Integrable w (ρ.withDensity (posDensity d)) := by
  obtain ⟨Mw, hMw⟩ := hw.bounded
  obtain ⟨K, hK, hKU, hwK⟩ := hw.support
  obtain ⟨Md, hMd⟩ := h.bounded K hK hKU
  exact integrable_of_bounded_of_vanishing
    (withDensity_posDensity_lt_top ρ hK.measurableSet (h.lt_top K hK hKU) hMd) hw.measurable hMw
      hwK

theorem IsLocalDensity.integral_sub_pos_neg {ρ : Measure E} {d : E → ℝ}
    (h : IsLocalDensity (U := U) ρ d) {w : E → ℝ} (hw : IsTestWeight (U := U) w) :
    ∫ x, max (d x) 0 * w x ∂ρ - ∫ x, max (-d x) 0 * w x ∂ρ = ∫ x, d x * w x ∂ρ := by
  rw [← integral_sub (h.pos.integrable hw) (h.neg.pos.integrable hw)]
  congr 1
  funext x
  rw [← sub_mul, max_zero_sub_eq_self]

/-- **Uniqueness of signed Radon measures on `U`**: two locally bounded densities against positive
Radon measures on `U` with the same integrals of all test functions have the same integrals of all
bounded measurable functions vanishing off a compact subset of `U`. -/
theorem integral_eq_of_forall_testFunction {σ ν : Measure E} {f g : E → ℝ}
    (hf : IsLocalDensity (U := U) σ f) (hg : IsLocalDensity (U := U) ν g)
    (h : ∀ ψ : 𝓓(U, ℝ), ∫ x, f x * ψ x ∂σ = ∫ x, g x * ψ x ∂ν) {w : E → ℝ}
    (hw : IsTestWeight (U := U) w) : ∫ x, f x * w x ∂σ = ∫ x, g x * w x ∂ν := by
  set μ₁ := σ.withDensity (posDensity f) + ν.withDensity (posDensity (fun x => -g x))
  set μ₂ := σ.withDensity (posDensity (fun x => -f x)) + ν.withDensity (posDensity g)
  have hexp : ∀ {v : E → ℝ}, IsTestWeight (U := U) v →
      ∫ x, v x ∂μ₁ - ∫ x, v x ∂μ₂ = ∫ x, f x * v x ∂σ - ∫ x, g x * v x ∂ν := by
    intro v hv
    rw [integral_add_measure (hf.integrable_withDensity hv) (hg.neg.integrable_withDensity hv),
      integral_add_measure (hf.neg.integrable_withDensity hv) (hg.integrable_withDensity hv),
      integral_withDensity_posDensity _ hf.measurable,
      integral_withDensity_posDensity _ hg.neg.measurable,
      integral_withDensity_posDensity _ hf.neg.measurable,
      integral_withDensity_posDensity _ hg.measurable,
      ← hf.integral_sub_pos_neg hv, ← hg.integral_sub_pos_neg hv]
    ring
  have hcompl : ∀ (ρ : Measure E) (d : E → ℝ), ρ ((U : Set E)ᶜ) = 0 →
      ρ.withDensity (posDensity d) ((U : Set E)ᶜ) = 0 := fun ρ d hρ =>
    withDensity_absolutelyContinuous ρ _ hρ
  have hfin : ∀ (ρ : Measure E) (d : E → ℝ), IsLocalDensity (U := U) ρ d → ∀ K : Set E,
      IsCompact K → K ⊆ U → ρ.withDensity (posDensity d) K < ⊤ := fun ρ d hd K hK hKU => by
    obtain ⟨M, hM⟩ := hd.bounded K hK hKU
    exact withDensity_posDensity_lt_top ρ hK.measurableSet (hd.lt_top K hK hKU) hM
  have hμ : μ₁ = μ₂ := by
    apply eq_of_forall_testFunction_integral_eq (U := U)
    · rw [add_apply, hcompl σ _ hf.compl, hcompl ν _ hg.compl, add_zero]
    · rw [add_apply, hcompl σ _ hf.compl, hcompl ν _ hg.compl, add_zero]
    · intro K hK hKU
      rw [add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hfin σ f hf K hK hKU, hfin ν _ hg.neg K hK hKU⟩
    · intro K hK hKU
      rw [add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hfin σ _ hf.neg K hK hKU, hfin ν g hg K hK hKU⟩
    · intro ψ
      have := hexp (isTestWeight_testFunction ψ)
      rw [h ψ, sub_self] at this
      exact sub_eq_zero.mp this
  have := hexp hw
  rw [hμ, sub_self] at this
  exact (sub_eq_zero.mp this.symm)

/-- **`u T` does not depend on the representing measure**: if the coefficient `T(γ)` is the
signed measure `g ν` (`ν` a positive Radon measure on `U`, `g` locally bounded), then
`(u T)(γ) = u g ν`. -/
theorem mulBorel_apply_of_integral_eq {q : ℕ} {T : LocalProductCurrent n U q} (hT : IsPositive T)
    (γ : formSpan n q) {ν : Measure E} {g : E → ℝ} (hg : IsLocalDensity (U := U) ν g)
    (hrep : ∀ ψ : 𝓓(U, ℝ), T γ ψ = ∫ x, ψ x * g x ∂ν) {u : E → ℝ} (hu : Measurable u)
    (hub : IsLocallyBoundedOn u U) (φ : 𝓓(U, ℝ)) :
    mulBorel T u γ φ = ∫ x, φ x * (u x * g x) ∂ν := by
  have hf : IsLocalDensity (U := U) hT.traceMeasure (hT.density γ) :=
    ⟨hT.traceMeasure_compl, fun K hK hKU => hT.traceMeasure_lt_top hK hKU,
      hT.measurable_density γ, fun K _ _ => by
        obtain ⟨C, -, hC⟩ := hT.exists_abs_density_le γ
        exact ⟨C, fun x _ => hC x⟩⟩
  have key := integral_eq_of_forall_testFunction hf hg (fun ψ => by
      have e1 := hT.apply_eq_integral_density γ ψ
      rw [hrep ψ] at e1
      rw [show (fun x => hT.density γ x * ψ x) = fun x => ψ x * hT.density γ x from
          funext fun x => mul_comm _ _,
        show (fun x => g x * ψ x) = fun x => ψ x * g x from funext fun x => mul_comm _ _]
      exact e1.symm) (isTestWeight_mul φ hu hub)
  rw [mulBorel_apply hT hu hub]
  calc ∫ x, φ x * (u x * hT.density γ x) ∂hT.traceMeasure =
        ∫ x, hT.density γ x * (φ x * u x) ∂hT.traceMeasure :=
        integral_congr_ae (ae_of_all _ fun _ => (mul_rotate' _ _ _).symm)
    _ = ∫ x, g x * (φ x * u x) ∂ν := key
    _ = _ := integral_congr_ae (ae_of_all _ fun _ => mul_rotate' _ _ _)

end MulBorel

end SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorForms
