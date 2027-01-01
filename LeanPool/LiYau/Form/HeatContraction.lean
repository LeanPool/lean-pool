/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EnergyPositive

/-! # Pointwise comparison of heat increments under a normal contraction -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] (h : D.IsDirichlet)
  {u v : F} {a b : ℕ → F}

variable {t : ℝ} {w z : F} {φ : ℝ → ℝ}

theorem heat_upper_le (ht : 0 ≤ t) (u : F) {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ᵐ x ∂μ, D.j u x ≤ C) : ∀ᵐ x ∂μ, h.heat t (D.j u) x ≤ C := by
  rcases hc.eq_or_lt with rfl|hc
  · have a := h.heat_nonneg ht (-D.j u) (by
      filter_upwards [hu,Lp.coeFn_neg (D.j u)] with x he hx
      rw [hx,Pi.neg_apply]
      exact neg_nonneg.mpr he)
    change ∀ᵐ x ∂μ, 0 ≤ h.heatMap t (-D.j u) x at a
    rw [map_neg] at a
    filter_upwards [a,Lp.coeFn_neg (h.heatMap t (D.j u))] with x hx he
    rw [he,Pi.neg_apply] at hx
    exact neg_nonneg.mp hx
  exact h.heat_upper ht u hc hu

omit [CompleteSpace F] [MetricSpace X] in
theorem combine_rep (T : F →L[ℝ] Lp ℝ 2 μ) (u v w z : F) (c d : ℝ) :
    ∀ᵐ x ∂μ, T ((c • u - v) - (d • w - z)) x =
      (c * T u x - T v x) - (d * T w x - T z x) := by
  rw [map_sub,map_sub,map_sub,map_smul,map_smul]
  filter_upwards [Lp.coeFn_sub (c • T u - T v) (d • T w - T z),
    Lp.coeFn_sub (c • T u) (T v),Lp.coeFn_sub (d • T w) (T z),
    Lp.coeFn_smul c (T u),Lp.coeFn_smul d (T w)] with x he a b i j
  simp only [he,Pi.sub_apply,a,b,i,j,Pi.smul_apply,smul_eq_mul]

theorem heat_comparison (ht : 0 ≤ t) (l : LipschitzWith 1 φ) (p : φ 0 = 0)
    (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2)
    (hw : ∀ᵐ x ∂μ, D.j w x = φ (D.j u x))
    (hz : ∀ᵐ x ∂μ, D.j z x = (D.j w x) ^ 2) (c : ℝ) :
    ∀ᵐ x ∂μ, (2*c*h.heat t (D.j u) x - h.heat t (D.j v) x) -
      (2*φ c*h.heat t (D.j w) x - h.heat t (D.j z) x) ≤ c^2 - (φ c)^2 := by
  have sq (x y : ℝ) : (φ x - φ y)^2 ≤ (x-y)^2 := by
    have e := l.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at e
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2
  have a : 0 ≤ c^2 - (φ c)^2 := sub_nonneg.mpr (by simpa [p] using sq c 0)
  have e := h.heat_upper_le ht (((2*c) • u - v) - ((2*φ c) • w - z)) a (by
    filter_upwards [hv,hw,hz,combine_rep D.j u v w z (2*c) (2*φ c)] with x he hi hj hk
    rw [hk,he,hj,hi]
    nlinarith [sq (D.j u x) c])
  filter_upwards [e,combine_rep ((h.heatMap t).comp D.j) u v w z (2*c) (2*φ c)]
    with x hx hy
  exact hy.ge.trans hx

theorem heat_increment_le (ht : 0 ≤ t) (l : LipschitzWith 1 φ) (p : φ 0 = 0)
    (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2)
    (hw : ∀ᵐ x ∂μ, D.j w x = φ (D.j u x))
    (hz : ∀ᵐ x ∂μ, D.j z x = (D.j w x) ^ 2) :
    ∀ᵐ x ∂μ, 2 * D.j w x * (D.j w x - h.heat t (D.j w) x) -
      (D.j z x - h.heat t (D.j z) x) ≤
      2 * D.j u x * (D.j u x - h.heat t (D.j u) x) -
      (D.j v x - h.heat t (D.j v) x) := by
  let s := TopologicalSpace.denseSeq ℝ
  filter_upwards [hv,hw,hz,ae_all_iff.mpr (fun n => h.heat_comparison ht l p hv hw hz (s n))]
    with x he hi hj hk
  let S := {c : ℝ | (2*c*h.heat t (D.j u) x - h.heat t (D.j v) x) -
      (2*φ c*h.heat t (D.j w) x - h.heat t (D.j z) x) ≤ c^2 - (φ c)^2}
  have cl : IsClosed S := by
    have := l.continuous
    exact isClosed_le (by fun_prop) (by fun_prop)
  have a : D.j u x ∈ S := closure_minimal (show range s ⊆ S by
    rintro _ ⟨n,rfl⟩; exact hk n) cl (TopologicalSpace.denseRange_denseSeq ℝ _)
  simp only [S,mem_ofPred_eq] at a
  rw [he,hj,hi]
  linarith

end
end LiYau.FormData.IsDirichlet
