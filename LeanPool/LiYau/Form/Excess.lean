/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatCeiling
public import LeanPool.LiYau.Form.PartIdeal
public import LeanPool.LiYau.Form.Loss

/-! # Positive truncations of heat evolutions as compact comparison tests -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable {ε : ℝ} {U : Set X}

/-- The positive part of a real number above the given threshold. -/
def above (ε r : ℝ) := max (r-ε) 0

theorem above_lip (ε : ℝ) : LipschitzWith 1 (above ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [above,Real.dist_eq,NNReal.coe_one,one_mul,abs_eq_max_neg]
  grind

theorem above_zero (p : 0 ≤ ε) : above ε 0 = 0 := by simp [above,p]

/-- Apply the positive excess above the threshold to a square-integrable function. -/
def excess (p : 0 ≤ ε) : Lp ℝ 2 μ → Lp ℝ 2 μ :=
  (above_lip ε).compLp (above_zero p)

omit [MetricSpace X] in
theorem excess_ae (p : 0 ≤ ε) (u : Lp ℝ 2 μ) :
    ⇑(excess p u) =ᵐ[μ] above ε ∘ ⇑u := (above_lip ε).coeFn_compLp (above_zero p) _

omit [MetricSpace X] in
theorem excess_continuous (p : 0 ≤ ε) :
    Continuous (excess p : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
  (above_lip ε).continuous_compLp _

theorem excess_heat (p : 0 ≤ ε) (ht : 0 ≤ t) (u : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, excess p (h.heat t u) x ≤ h.heat t (excess p u) x := by
  have b : ∀ᵐ x ∂μ, (u - excess p u : Lp ℝ 2 μ) x ≤ ε := by
    filter_upwards [Lp.coeFn_sub u (excess p u),excess_ae p u] with x hx hy
    rw [hx,Pi.sub_apply,hy,Function.comp_apply,above]
    linarith [le_max_left (u x-ε) 0]
  have z := h.heat_ceiling ht p b
  rw [show h.heat t (u - excess p u) = h.heat t u - h.heat t (excess p u) from
    map_sub (h.heatMap t) _ _] at z
  have i : ∀ᵐ x ∂μ, 0 ≤ excess p u x :=
    (excess_ae p u).mono fun _ hx => hx.symm ▸ le_max_right _ _
  filter_upwards [z,Lp.coeFn_sub (h.heat t u) (h.heat t (excess p u)),
    h.heat_nonneg ht _ i, excess_ae p (h.heat t u)] with x hx hy hz he
  rw [hy,Pi.sub_apply] at hx
  rw [he,Function.comp_apply,above]
  exact max_le (by linarith) hz

variable [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [μ.Regular]
include h in
theorem excess_lift (p : 0 ≤ ε) (a : F) : ∃ w, D.j w = excess p (D.j a) := by
  obtain ⟨w,e,_⟩ := h.normal_contraction _ (above_zero p) (above_lip ε) a
  exact ⟨w,Lp.ext (e.trans (excess_ae p _).symm)⟩

theorem heat_excess_test (p : 0 ≤ ε) (u : Lp ℝ 2 μ) (ht : 0 < t)
    {K : Set X} (k : IsCompact K) (j : K ⊆ U)
    (b : ∀ᵐ x ∂μ, x ∉ K → h.heat t u x ≤ ε) :
    ∃ w, D.j w = excess p (h.heat t u) ∧ D.Test U w := by
  obtain ⟨w,e⟩ := h.excess_lift p (h.heatLift u t)
  rw [h.j_heatLift _ ht] at e
  refine ⟨w,e,K,k,j,?_⟩
  filter_upwards [excess_ae p (h.heat t u),b] with x hx hy he
  rw [e,hx,Function.comp_apply,above,max_eq_right (sub_nonpos.mpr (hy he))]

end
end LiYau.FormData.IsDirichlet
