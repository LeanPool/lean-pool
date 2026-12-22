/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Dirichlet.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contraction properties of symmetric forms

We introduce the unit contraction and the approximate
Markov property from Fukushima, Oshima and Takeda,
Section 1.1.
-/

@[expose] public section

namespace DirichletForms

open MeasureTheory Filter Topology

/-- The unit contraction t ↦ (0 ∨ t) ∧ 1. -/
def unitContraction : NormalContraction where
  toFun := fun t => min (max 0 t) 1
  map_zero := by norm_num
  lipschitz := by
    have hid : LipschitzWith 1 (fun t : ℝ => t) :=
      LipschitzWith.id
    exact (hid.const_max 0).min_const 1

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X)

/-- A normal contraction operates on a symmetric form. -/
def SymmetricForm.Operates
    (E : SymmetricForm (Lp ℝ 2 μ))
    (φ : NormalContraction) : Prop :=
  ∀ u : E.domain,
    ∃ v : E.domain,
      (v : Lp ℝ 2 μ) =
        φ.onL2 μ (u : Lp ℝ 2 μ) ∧
      E.energy v ≤ E.energy u

/-- The unit contraction operates on the form. -/
def SymmetricForm.IsUnitMarkovian
    (E : SymmetricForm (Lp ℝ 2 μ)) : Prop :=
  E.Operates μ unitContraction

/-- The approximate Markov property (E.4) of FOT. -/
def SymmetricForm.IsApproxMarkovian
    (E : SymmetricForm (Lp ℝ 2 μ)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ φ : NormalContraction,
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ.toFun t = t) ∧
      (∀ t : ℝ, -ε ≤ φ.toFun t ∧ φ.toFun t ≤ 1 + ε) ∧
      Monotone φ.toFun ∧
      E.Operates μ φ

/-- Normal contraction implies unit contraction. -/
theorem SymmetricForm.markovian_imp_unit
    (E : SymmetricForm (Lp ℝ 2 μ))
    (h : E.IsMarkovian μ) :
    E.IsUnitMarkovian μ := by
  exact h unitContraction

/-- Unit contraction implies the approximate Markov property. -/
theorem SymmetricForm.unit_imp_approx
    (E : SymmetricForm (Lp ℝ 2 μ))
    (h : E.IsUnitMarkovian μ) :
    E.IsApproxMarkovian μ := by
  intro ε hε
  refine ⟨unitContraction, ?_, ?_, ?_, h⟩
  · intro t ht₀ ht₁
    change min (max 0 t) 1 = t
    rw [max_eq_right ht₀, min_eq_left ht₁]
  · intro t
    change -ε ≤ min (max 0 t) 1 ∧
      min (max 0 t) 1 ≤ 1 + ε
    constructor
    · apply le_min
      · exact le_trans (by linarith : -ε ≤ 0)
          (le_max_left 0 t)
      · linarith
    · exact le_trans (min_le_right _ _) (by linarith)
  · intro a b hab
    change min (max 0 a) 1 ≤ min (max 0 b) 1
    exact min_le_min (max_le_max le_rfl hab) le_rfl

/-! ## Basic analytic properties of normal contractions -/

/-- Normal contractions remain nonexpansive on L². -/
theorem NormalContraction.norm_onL2_sub_le (φ : NormalContraction)
    (u v : Lp ℝ 2 μ) :
    ‖φ.onL2 μ u - φ.onL2 μ v‖ ≤ ‖u - v‖ := by
  simpa only [NormalContraction.onL2, NNReal.coe_one, one_mul] using
    φ.lipschitz.norm_compLp_sub_le φ.map_zero u v

/-- The induced map on L² is continuous. -/
theorem NormalContraction.continuous_onL2 (φ : NormalContraction) :
    Continuous (φ.onL2 μ) := by
  exact φ.lipschitz.continuous_compLp φ.map_zero

/-- The scalar contraction does not increase the absolute value. -/
theorem NormalContraction.abs_apply_le (φ : NormalContraction) (t : ℝ) :
    |φ.toFun t| ≤ |t| := by
  have h := φ.lipschitz.dist_le_mul t 0
  simpa only [φ.map_zero, dist_zero_right, Real.norm_eq_abs,
    NNReal.coe_one, one_mul] using h

/-- A monotone approximate cut-off differs from the unit cut-off by at most ε. -/
theorem approxContraction_abs_sub_le (φ : NormalContraction) {ε : ℝ} (hε : 0 ≤ ε)
    (hfix : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ.toFun t = t)
    (hbound : ∀ t : ℝ, -ε ≤ φ.toFun t ∧ φ.toFun t ≤ 1 + ε)
    (hmono : Monotone φ.toFun) (t : ℝ) :
    |φ.toFun t - unitContraction.toFun t| ≤ ε := by
  change |φ.toFun t - min (max 0 t) 1| ≤ ε
  by_cases ht : t ≤ 0
  · have hφ := hmono ht
    rw [φ.map_zero] at hφ
    rw [max_eq_left ht, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), sub_zero,
      abs_of_nonpos hφ]
    linarith [(hbound t).1]
  · have ht₀ : 0 ≤ t := le_of_lt (lt_of_not_ge ht)
    by_cases ht₁ : t ≤ 1
    · rw [max_eq_right ht₀, min_eq_left ht₁, hfix t ht₀ ht₁, sub_self, abs_zero]
      exact hε
    · have h1t : 1 ≤ t := le_of_lt (lt_of_not_ge ht₁)
      have hφ := hmono h1t
      rw [hfix 1 (by norm_num) le_rfl] at hφ
      rw [max_eq_right ht₀, min_eq_right h1t, abs_of_nonneg (sub_nonneg.mpr hφ)]
      linarith [(hbound t).2]

/-- Squared L² norm expressed using the existing L² inner product. -/
theorem norm_sq_L2_eq_integral_sq (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change inner ℝ (u x) (u x) = (u x) ^ 2
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

/-- Pointwise approximations of the unit contraction converge in L²,
without requiring the total measure to be finite. -/
theorem tendsto_approxContraction_onL2
    (φ : ℕ → NormalContraction) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hfix : ∀ n t, 0 ≤ t → t ≤ 1 → (φ n).toFun t = t)
    (hbound : ∀ n t, -ε n ≤ (φ n).toFun t ∧ (φ n).toFun t ≤ 1 + ε n)
    (hmono : ∀ n, Monotone (φ n).toFun) (u : Lp ℝ 2 μ) :
    Tendsto (fun n => (φ n).onL2 μ u) atTop (𝓝 (unitContraction.onL2 μ u)) := by
  let z : ℕ → Lp ℝ 2 μ := fun n => (φ n).onL2 μ u - unitContraction.onL2 μ u
  have hz (n : ℕ) : ∀ᵐ x ∂μ,
      z n x = (φ n).toFun (u x) - unitContraction.toFun (u x) := by
    have hφ := (φ n).lipschitz.coeFn_compLp (φ n).map_zero u
    have hu := unitContraction.lipschitz.coeFn_compLp unitContraction.map_zero u
    have hs := Lp.coeFn_sub ((φ n).onL2 μ u) (unitContraction.onL2 μ u)
    filter_upwards [hφ, hu, hs] with x hx hy hsx
    change ((φ n).onL2 μ u) x = (φ n).toFun (u x) at hx
    change (unitContraction.onL2 μ u) x = unitContraction.toFun (u x) at hy
    change z n x = ((φ n).onL2 μ u) x - (unitContraction.onL2 μ u) x at hsx
    rw [hsx, hx, hy]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => (z n x) ^ 2) μ :=
    (Lp.memLp (z n)).aestronglyMeasurable.pow 2
  have hint : Integrable (fun x => (4 : ℝ) * (u x) ^ 2) μ :=
    (Lp.memLp u).integrable_sq.const_mul 4
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖(z n x) ^ 2‖ ≤ 4 * (u x) ^ 2 := by
    filter_upwards [hz n] with x hx
    have htri : |(φ n).toFun (u x) - unitContraction.toFun (u x)| ≤
        |(φ n).toFun (u x)| + |unitContraction.toFun (u x)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le ((φ n).toFun (u x)) 0 (unitContraction.toFun (u x)))
    have h := htri.trans
      (add_le_add ((φ n).abs_apply_le (u x)) (unitContraction.abs_apply_le (u x)))
    have hzabs : |z n x| ≤ 2 * |u x| := by rw [hx]; linarith only [h]
    have hsq := (sq_le_sq₀ (abs_nonneg (z n x)) (by positivity : 0 ≤ 2 * |u x|)).2 hzabs
    rw [sq_abs (z n x)] at hsq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      (z n x) ^ 2 ≤ (2 * |u x|) ^ 2 := hsq
      _ = 4 * (u x) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have hza : ∀ᵐ x ∂μ, ∀ n : ℕ,
      z n x = (φ n).toFun (u x) - unitContraction.toFun (u x) :=
    ae_all_iff.2 hz
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => (z n x) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hza] with x hx
    have hzero : Tendsto (fun n => z n x) atTop (𝓝 (0 : ℝ)) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := hlim δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have h := approxContraction_abs_sub_le (φ n) (hε n) (hfix n) (hbound n)
        (hmono n) (u x)
      rw [dist_zero_right, Real.norm_eq_abs, hx n]
      have he := hN n hn
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hε n)] at he
      exact h.trans_lt he
    simpa using hzero.pow 2
  have hi := tendsto_integral_of_dominated_convergence
    (f := fun _ : X => (0 : ℝ)) (fun x => (4 : ℝ) * (u x) ^ 2)
    hmeas hint hdom hpoint
  have hnorm : Tendsto (fun n => ‖z n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_sq_L2_eq_integral_sq μ, integral_zero] using hi
  rw [Metric.tendsto_atTop] at hnorm ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hnorm (δ ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hh
  rw [dist_eq_norm]
  change ‖z n‖ < δ
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).1 hh

end DirichletForms
