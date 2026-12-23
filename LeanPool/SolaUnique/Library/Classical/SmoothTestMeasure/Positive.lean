/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Defs
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Positive
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics

/-!
# Positivity of a measure from positive smooth tests

For bounded open `Ω ⊆ ℝⁿ` and either problem `P`, a finite signed measure `σ` on the carrier
`P.carrier Ω` that represents a functional `T` on the smooth tests `smoothTestSubmodule P Ω hΩ`,
with `T φ ≥ 0` for every pointwise nonnegative test `φ`, is nonnegative on every measurable set
`PLaplace.smooth_test_measure_nonneg`.

* The span of the restricted smooth tests is the set of restrictions, so it is closed under
  products (`PLaplace.M4_exists_of_mem`, `PLaplace.M4_mul_mem`).
* For `0 ≤ g ∈ C₀`, approximating `√g` by tests `ψ` (density, `PLaplace.dense_smooth_testSpace`)
  makes the nonnegative tests `ψ * ψ` converge to `g`, so the continuous functional
  `f ↦ ∫ f ∂σ` is nonnegative at `g` (`PLaplace.M4_nonneg_of_dense`).
* This functional is then positive on `C_c`; its Riesz measure `μ` has finite mass and satisfies
  `σ⁺ = μ + σ⁻` by uniqueness on `C_c` (`PLaplace.Radon.pos_ext_cc`), so `σ A = μ A ≥ 0`
  (`PLaplace.M4_nonneg_of_integral_nonneg`).
-/

public section

open MeasureTheory
open scoped ZeroAtInfty

namespace PLaplace

section M4Helpers

open scoped CompactlySupported ContDiff

/-! ### The smooth tests are closed under products -/

/-- The Dirichlet smooth tests, unfolded. -/
theorem M4_isSmoothTest_dirichlet {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) :
    Problem.dirichlet.IsSmoothTest Ω φ ↔
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) :=
  Iff.rfl

/-- The Neumann smooth tests, unfolded. -/
theorem M4_isSmoothTest_neumann {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) : Problem.neumann.IsSmoothTest Ω φ ↔ ContDiff ℝ ∞ φ :=
  Iff.rfl

/-- A sum of smooth tests is a smooth test. -/
theorem M4_isSmoothTest_add {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {φ ψ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) (hψ : P.IsSmoothTest Ω ψ) :
    P.IsSmoothTest Ω (fun x => φ x + ψ x) := by
  cases P
  · rw [M4_isSmoothTest_dirichlet] at hφ hψ ⊢
    obtain ⟨h₁, h₂, h₃⟩ := hφ
    obtain ⟨k₁, k₂, k₃⟩ := hψ
    exact ⟨h₁.add k₁, h₂.add k₂, (tsupport_add φ ψ).trans (Set.union_subset h₃ k₃)⟩
  · rw [M4_isSmoothTest_neumann] at hφ hψ ⊢
    exact hφ.add hψ

/-- A scalar multiple of a smooth test is a smooth test. -/
theorem M4_isSmoothTest_const_mul {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (c : ℝ) {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) :
    P.IsSmoothTest Ω (fun x => c * φ x) := by
  cases P
  · rw [M4_isSmoothTest_dirichlet] at hφ ⊢
    obtain ⟨h₁, h₂, h₃⟩ := hφ
    exact ⟨contDiff_const.mul h₁, HasCompactSupport.mul_left (f := fun _ => c) h₂,
      tsupport_mul_subset_right.trans h₃⟩
  · rw [M4_isSmoothTest_neumann] at hφ ⊢
    exact contDiff_const.mul hφ

/-- A product of smooth tests is a smooth test. -/
theorem M4_isSmoothTest_mul {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {φ ψ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) (hψ : P.IsSmoothTest Ω ψ) :
    P.IsSmoothTest Ω (fun x => φ x * ψ x) := by
  cases P
  · rw [M4_isSmoothTest_dirichlet] at hφ hψ ⊢
    obtain ⟨h₁, h₂, h₃⟩ := hφ
    exact ⟨h₁.mul hψ.1, HasCompactSupport.mul_right (f' := ψ) h₂,
      tsupport_mul_subset_left.trans h₃⟩
  · rw [M4_isSmoothTest_neumann] at hφ hψ ⊢
    exact hφ.mul hψ

/-- Every element of the span `smoothTestSubmodule P Ω hΩ` is itself the restriction of a smooth
test. -/
theorem M4_exists_of_mem {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {f : C₀(P.carrier Ω, ℝ)}
    (hf : f ∈ smoothTestSubmodule P Ω hΩ) :
    ∃ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ ∧ ∀ x : P.carrier Ω, f x = φ x := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hg
  | zero => exact ⟨fun _ => 0, isSmoothTest_zero P Ω, fun x => by simp⟩
  | add g h _ _ hg hh =>
    obtain ⟨φ, hφ, hgφ⟩ := hg
    obtain ⟨ψ, hψ, hhψ⟩ := hh
    exact ⟨fun x => φ x + ψ x, M4_isSmoothTest_add P Ω hφ hψ, fun x => by simp [hgφ, hhψ]⟩
  | smul c g _ hg =>
    obtain ⟨φ, hφ, hgφ⟩ := hg
    exact ⟨fun x => c * φ x, M4_isSmoothTest_const_mul P Ω c hφ, fun x => by simp [hgφ]⟩

/-- The smooth tests in `C₀` are closed under products. -/
theorem M4_mul_mem {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {f g : C₀(P.carrier Ω, ℝ)}
    (hf : f ∈ smoothTestSubmodule P Ω hΩ) (hg : g ∈ smoothTestSubmodule P Ω hΩ) :
    f * g ∈ smoothTestSubmodule P Ω hΩ := by
  obtain ⟨φ, hφ, hfφ⟩ := M4_exists_of_mem P Ω hΩ hf
  obtain ⟨ψ, hψ, hgψ⟩ := M4_exists_of_mem P Ω hΩ hg
  exact Submodule.subset_span
    ⟨fun x => φ x * ψ x, M4_isSmoothTest_mul P Ω hφ hψ, fun x => by simp [hfφ, hgψ]⟩

/-! ### Positivity on `C₀` and on measurable sets -/

/-- A continuous functional on `C₀(X, ℝ)` that is nonnegative on the nonnegative elements of a
dense submodule closed under products is nonnegative on all nonnegative elements: write
`g = √g · √g` and approximate `√g`. -/
theorem M4_nonneg_of_dense {X : Type*} [TopologicalSpace X] {S : Submodule ℝ C₀(X, ℝ)}
    (hS : Dense (S : Set C₀(X, ℝ))) (hmul : ∀ f ∈ S, f * f ∈ S) (L : C₀(X, ℝ) → ℝ)
    (hL : Continuous L) (hpos : ∀ f ∈ S, (∀ x, 0 ≤ f x) → 0 ≤ L f) (g : C₀(X, ℝ))
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ L g := by
  obtain ⟨h, hh⟩ : ∃ h : C₀(X, ℝ), ∀ x, h x = √(g x) := by
    refine ⟨{ toFun := fun x => √(g x)
              continuous_toFun := g.continuous.sqrt
              zero_at_infty' := ?_ }, fun _ => rfl⟩
    have := (Real.continuous_sqrt.tendsto 0).comp g.zero_at_infty'
    rw [Real.sqrt_zero] at this
    exact this
  have hg' : g = h * h := by
    ext x
    rw [mul_apply, hh, Real.mul_self_sqrt (hg x)]
  have hcl : IsClosed {f : C₀(X, ℝ) | 0 ≤ L (f * f)} :=
    isClosed_le continuous_const (hL.comp (continuous_id.mul continuous_id))
  have hsub : (S : Set C₀(X, ℝ)) ⊆ {f | 0 ≤ L (f * f)} := fun f hf =>
    hpos _ (hmul f hf) fun x => by
      rw [mul_apply]
      exact mul_self_nonneg _
  rw [hg']
  exact hcl.closure_subset_iff.2 hsub (hS h)

/-- A finite signed measure whose integral is nonnegative on the nonnegative elements of
`C₀(X, ℝ)` is nonnegative: the integral is a positive functional on `C_c(X, ℝ)`, its Riesz measure
`μ` satisfies `σ⁺ = μ + σ⁻`, and so `σ = μ`. -/
theorem M4_nonneg_of_integral_nonneg {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (σ : SignedMeasure X)
    (h : ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ ∫ᵛ x, f x ∂<•σ) (A : Set X)
    (hA : MeasurableSet A) : 0 ≤ σ A := by
  obtain ⟨L, hL⟩ := (Radon.c0Action_bijective (X := X)).1 σ
  let T' : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (L.toLinearMap ∘ₗ Radon.R3_incl) fun φ hφ => by
      change 0 ≤ L (Radon.R3_incl φ)
      rw [hL]
      refine h _ fun x => ?_
      rw [Radon.R3_incl_apply]
      simpa using CompactlySupportedContinuousMap.le_def.1 hφ x
  have hT' : ∀ φ, T' φ = L (Radon.R3_incl φ) := fun _ => rfl
  have : IsFiniteMeasure (RealRMK.rieszMeasure T') :=
    Radon.R3_isFiniteMeasure_riesz T' ‖L‖ fun φ h01 => by
      rw [hT']
      calc L (Radon.R3_incl φ) ≤ ‖L (Radon.R3_incl φ)‖ := Real.le_norm_self _
        _ ≤ ‖L‖ * ‖Radon.R3_incl φ‖ := L.le_opNorm _
        _ ≤ ‖L‖ * 1 := by gcongr; exact Radon.R3_norm_incl_le_one h01
        _ = ‖L‖ := mul_one _
  set μ := RealRMK.rieszMeasure T'
  set Pp := σ.toJordanDecomposition.posPart
  set Nn := σ.toJordanDecomposition.negPart
  have hmeas : Pp = μ + Nn := by
    refine Radon.pos_ext_cc fun φ => ?_
    have hint : ∀ ν : Measure X, IsFiniteMeasure ν → Integrable (fun x => φ x) ν :=
      fun ν _ => (Radon.R3_incl φ).toBCF.integrable ν
    have hφ := hL (Radon.R3_incl φ)
    rw [Radon.R3_vint_eq] at hφ
    simp only [Radon.R3_incl_apply] at hφ
    rw [integral_add_measure (hint _ inferInstance) (hint _ inferInstance), Radon.riesz_integral,
      hT', hφ]
    ring
  have h₁ : σ = Pp.toSignedMeasure - Nn.toSignedMeasure :=
    σ.toSignedMeasure_toJordanDecomposition.symm
  have h₂ : σ A = Pp.real A - Nn.real A := by
    rw [h₁]
    exact Measure.toSignedMeasure_sub_apply hA
  have h₃ : Pp.real A = μ.real A + Nn.real A := by
    rw [hmeas, measureReal_add_apply]
  rw [h₂, h₃, add_sub_cancel_right]
  exact measureReal_nonneg

end M4Helpers

/-- If `σ` represents `T` on the smooth tests and `T` is nonnegative on pointwise nonnegative
tests, then `σ` is nonnegative on every measurable set. -/
theorem smooth_test_measure_nonneg {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (T : smoothTestSubmodule P Ω hΩ →ₗ[ℝ] ℝ) (σ : SignedMeasure (P.carrier Ω))
    (hσ : ∀ φ : smoothTestSubmodule P Ω hΩ, T φ = ∫ᵛ x, (φ : C₀(P.carrier Ω, ℝ)) x ∂<•σ)
    (hpos : ∀ φ : smoothTestSubmodule P Ω hΩ, (∀ x, 0 ≤ (φ : C₀(P.carrier Ω, ℝ)) x) →
      0 ≤ T φ) :
    ∀ A : Set (P.carrier Ω), MeasurableSet A → 0 ≤ σ A := by
  have := locallyCompactSpace_problemCarrier P Ω
  obtain ⟨L, hL⟩ := (Radon.c0Action_bijective (X := P.carrier Ω)).1 σ
  refine M4_nonneg_of_integral_nonneg σ fun g hg => ?_
  rw [← hL]
  refine M4_nonneg_of_dense (dense_smooth_testSpace P Ω hΩ)
    (fun f hf => M4_mul_mem P Ω hΩ hf hf) L L.continuous (fun f hf hf0 => ?_) g hg
  have := hpos ⟨f, hf⟩ hf0
  rw [hσ, ← hL] at this
  exact this

end PLaplace

end
