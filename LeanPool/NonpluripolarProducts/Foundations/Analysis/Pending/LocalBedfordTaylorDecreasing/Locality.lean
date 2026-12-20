/-
Copyright (c) 2026 Mingchen Xia, Jian Wang, and Siqi He. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mingchen Xia, Jian Wang, Siqi He
-/

-- Modified for Lean Pool.

module

public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.LocalBedfordTaylorCollar
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.LocalBedfordTaylorContinuity
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.FirstPass.UscLipschitzMajorants
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.LocalPshDiscControl

/-! # Locality of weak convergence and restrictions of local currents -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions ContDiff Manifold

namespace SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorDecreasing

open FirstPass FirstPass.MongeAmpere StronglyPositiveForms LocalProductCurrents
  CoordinateWedgeAssoc ClosedProductCurrents LocalBedfordTaylorProducts LocalBedfordTaylorSmooth
  LocalBedfordTaylorLocality LocalCurrentLebesgue ConstantFormProducts LocalBedfordTaylorForms
  LocalBedfordTaylorContinuity LocalBedfordTaylorCollar LocalBedfordTaylorMass

attribute [local instance] LocalCurrentLebesgue.addCommGroupFormSpan

variable {n : ℕ}

local notation "E" => ComplexModel n

variable {U : Opens (ComplexModel n)}

/-! ### Weak convergence is local -/

section Local

variable {q : ℕ}

/-- **Splitting a test function along an open cover** (smooth partition of unity). -/
theorem exists_sum_extTest {ι : Type*} (V : ι → Opens (ComplexModel n)) (hVU : ∀ i, V i ≤ U)
    (hcover : ∀ x ∈ (U : Set E), ∃ i, x ∈ V i) (φ : 𝓓(U, ℝ)) :
    ∃ (s : Finset ι) (ψ : ∀ i, 𝓓(V i, ℝ)), φ = ∑ i ∈ s, extTest (hVU i) (ψ i) := by
  have hcover_support : tsupport φ ⊆ ⋃ i, (V i : Set E) := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x (φ.tsupport_subset hx)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨s, _, ψ, _, _, hsum⟩ :=
    exists_weighted_test_partition V hVU φ.hasCompactSupport hcover_support
      (fun _ : Unit ↦ φ) (fun _ ↦ subset_rfl)
  exact ⟨s, fun i ↦ ψ i (), hsum ()⟩

/-- **Weak convergence is local**: if every point of `U` has an open neighbourhood `V ≤ U` on
whose test functions `R_k → R`, then `R_k → R` weakly on `U`. -/
theorem weakTendsto_of_local {R : ℕ → LocalProductCurrent n U q} {R₀ : LocalProductCurrent n U q}
    (hloc : ∀ x ∈ (U : Set E), ∃ (V : Opens (ComplexModel n)) (hVU : V ≤ U), x ∈ V ∧
      ∀ γ (ψ : 𝓓(V, ℝ)), Tendsto (fun k => R k γ (extTest hVU ψ)) atTop
        (𝓝 (R₀ γ (extTest hVU ψ)))) :
    WeakTendsto R R₀ := by
  classical
  choose! V hVU hxV hV using hloc
  intro γ φ
  let ι := (U : Set E)
  obtain ⟨s, ψ, hφ⟩ := exists_sum_extTest (fun i : ι => V i) (fun i => hVU i i.2)
    (fun x hx => ⟨⟨x, hx⟩, hxV x hx⟩) φ
  rw [hφ]
  simp only [map_sum]
  exact tendsto_finsetSum _ fun i _ => hV i i.2 γ (ψ i)

end Local

/-- A locally bounded PSH function is upper semicontinuous on its domain. -/
theorem upperSemicontinuousOn_of_isLocallyBoundedPshOn {u : E → ℝ}
    (hu : IsLocallyBoundedPshOn U u) : UpperSemicontinuousOn u U := by
  intro x hx c hc
  have h := hu.1.upperSemicontinuousOn x hx (c : EReal) (EReal.coe_lt_coe_iff.mpr hc)
  filter_upwards [h] with y hy
  exact EReal.coe_lt_coe_iff.mp hy

theorem ae_mem_of_compl_eq_zero {μ : Measure E} {K : Set E} (h : μ Kᶜ = 0) : ∀ᵐ x ∂μ, x ∈ K := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx
  simpa using hx

/-- **Locality of the multiplication**: if `S = S'` on an open `W ≤ U` and `f = f' + c` on `W`,
then `(f S)(γ)(ψ) = (f' S')(γ)(ψ) + c S'(γ)(ψ)` for every test function `ψ` supported in `W`. -/
theorem mulBorel_extTest_eq {m : ℕ} {W : Opens (ComplexModel n)} (hWU : W ≤ U)
    {S S' : LocalProductCurrent n U m} (hS : IsPositive S) (hS' : IsPositive S')
    (hSS' : restrict hWU S = restrict hWU S') {f f' : E → ℝ} (hf : Measurable f)
    (hfb : IsLocallyBoundedOn f U) (hf' : Measurable f') (hf'b : IsLocallyBoundedOn f' U) {c : ℝ}
    (hc : ∀ x ∈ (W : Set E), f x = f' x + c) (γ : formSpan n m) (ψ : 𝓓(W, ℝ)) :
    mulBorel S f γ (extTest hWU ψ) =
      mulBorel S' f' γ (extTest hWU ψ) + c * S' γ (extTest hWU ψ) := by
  have hSW := isPositive_restrict hS' hWU
  have hcm : Measurable (fun _ : E => c) := measurable_const
  have hcb : IsLocallyBoundedOn (fun _ : E => c) W := fun _ _ _ => ⟨|c|, fun _ _ => le_rfl⟩
  have e1 : mulBorel S f γ (extTest hWU ψ) = mulBorel (restrict hWU S) f γ ψ := by
    rw [mulBorel_restrict hS hWU hf hfb]
    rfl
  have e2 : mulBorel (restrict hWU S') f =
      mulBorel (restrict hWU S') f' + c • restrict hWU S' := by
    rw [mulBorel_congr hSW hf (isLocallyBoundedOn_mono hfb hWU) (hf'.add hcm)
      (fun K hK hKW => by
        obtain ⟨M, hM⟩ := isLocallyBoundedOn_mono hf'b hWU K hK hKW
        exact ⟨M + |c|, fun x hx => (abs_add_le _ _).trans (add_le_add (hM x hx) le_rfl)⟩) hc]
    rw [mulBorel_add hSW hf' (isLocallyBoundedOn_mono hf'b hWU) hcm hcb, mulBorel_const hSW]
  rw [e1, hSS', e2, LinearMap.add_apply, _root_.add_apply, mulBorel_restrict hS' hWU hf' hf'b,
    LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]
  rfl

/-- The trace measures of two positive currents agreeing on an open `W ≤ U` agree on `W`. -/
theorem setIntegral_eq_of_restrict_eq {m : ℕ} {W : Opens (ComplexModel n)} (hWU : W ≤ U)
    {S S' : LocalProductCurrent n U m} (hS : IsPositive S) (hS' : IsPositive S')
    (h : restrict hWU S = restrict hWU S') (F : E → ℝ) :
    ∫ x in (W : Set E), F x ∂hS.traceMeasure = ∫ x in (W : Set E), F x ∂hS'.traceMeasure := by
  rw [← traceMeasure_restrict hS hWU, ← traceMeasure_restrict hS' hWU,
    IsPositive.traceMeasure_congr _ (isPositive_restrict hS' hWU) h]

/-- Upper semicontinuity on `K` only sees the values on `K`. -/
theorem upperSemicontinuousOn_congr {f g : E → ℝ} {K : Set E} (hf : UpperSemicontinuousOn f K)
    (h : ∀ x ∈ K, f x = g x) : UpperSemicontinuousOn g K := by
  intro x hx c hc
  rw [← h x hx] at hc
  filter_upwards [hf x hx c hc, self_mem_nhdsWithin] with y hy hyK
  rwa [← h y hyK]

end SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorDecreasing
