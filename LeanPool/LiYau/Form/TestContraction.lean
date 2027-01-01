/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatContraction

/-! # Contraction of the energy functional on nonnegative tests -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] (h : D.IsDirichlet)
  {u v : F} {a b : ℕ → F}

variable {t : ℝ} {w z k y r : F} {φ : ℝ → ℝ}

theorem heat_test_le (ht : 0 ≤ t) (l : LipschitzWith 1 φ) (p : φ 0 = 0)
    (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2)
    (hw : ∀ᵐ x ∂μ, D.j w x = φ (D.j u x))
    (hz : ∀ᵐ x ∂μ, D.j z x = (D.j w x) ^ 2)
    (hk : ∀ᵐ x ∂μ, 0 ≤ D.j k x)
    (hy : ∀ᵐ x ∂μ, D.j y x = D.j w x * D.j k x)
    (hr : ∀ᵐ x ∂μ, D.j r x = D.j u x * D.j k x) :
    2 * inner ℝ (D.j w - h.heat t (D.j w)) (D.j y) -
      inner ℝ (D.j z - h.heat t (D.j z)) (D.j k) ≤
    2 * inner ℝ (D.j u - h.heat t (D.j u)) (D.j r) -
      inner ℝ (D.j v - h.heat t (D.j v)) (D.j k) := by
  let T (a : F) := D.j a - h.heat t (D.j a)
  have i (a b : F) := L2.integrable_inner (𝕜 := ℝ) (T a) (D.j b)
  simp only [L2.inner_def,← integral_const_mul]
  erw [← integral_sub ((i w y).const_mul 2) (i z k),
    ← integral_sub ((i u r).const_mul 2) (i v k)]
  refine integral_mono_ae (((i w y).const_mul 2).sub (i z k))
    (((i u r).const_mul 2).sub (i v k)) ?_
  have e (a : F) : ∀ᵐ x ∂μ, T a x = D.j a x - h.heat t (D.j a) x := Lp.coeFn_sub _ _
  filter_upwards [h.heat_increment_le ht l p hv hw hz,hk,hy,hr,e w,e z,e u,e v]
    with x hx h1 h2 h3 h4 h5 h6 h7
  change 2 * (D.j y x * T w x) - D.j k x * T z x ≤
    2 * (D.j r x * T u x) - D.j k x * T v x
  rw [h2,h3,h4,h5,h6,h7]
  linarith only [mul_le_mul_of_nonneg_right hx h1]

include h in
theorem energy_test_le (l : LipschitzWith 1 φ) (p : φ 0 = 0)
    (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2)
    (hw : ∀ᵐ x ∂μ, D.j w x = φ (D.j u x))
    (hz : ∀ᵐ x ∂μ, D.j z x = (D.j w x) ^ 2)
    (hk : ∀ᵐ x ∂μ, 0 ≤ D.j k x)
    (hy : ∀ᵐ x ∂μ, D.j y x = D.j w x * D.j k x)
    (hr : ∀ᵐ x ∂μ, D.j r x = D.j u x * D.j k x) :
    D.energy w y - D.energy z k / 2 ≤ D.energy u r - D.energy v k / 2 := by
  have a : 2 * D.energy w y - D.energy z k ≤ 2 * D.energy u r - D.energy v k := by
    refine le_of_tendsto_of_tendsto
      (((h.heat_form_limit w y).const_mul 2).sub (h.heat_form_limit z k))
      (((h.heat_form_limit u r).const_mul 2).sub (h.heat_form_limit v k)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← mul_div_assoc,← mul_div_assoc,← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (h.heat_test_le (le_of_lt ht) l p hv hw hz hk hy hr)
      (le_of_lt ht)
  linarith

end
end LiYau.FormData.IsDirichlet
