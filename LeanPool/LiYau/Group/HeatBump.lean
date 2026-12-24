/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Continuous
public import LeanPool.LiYau.Form.HeatL1

/-! # The heat of a bump Lipschitz for the right invariant distance -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}
variable [SigmaFinite μ] [μ.IsOpenPosMeasure] [IsIsometricSMul X X]
  {v : Lp ℝ 2 μ} (Z : LeftForm D)

include Z h in
theorem continuous_bump (ht : 0 ≤ t) (p : 0 ≤ M)
    (e : ⇑v =ᵐ[μ] f) (i : ∀ x y : X, |f x - f y| ≤ M * dist x⁻¹ y⁻¹) :
    ∃ g : X → ℝ, Continuous g ∧ ⇑(h.heat t v) =ᵐ[μ] g := by
  apply continuous_of_left_bound (Lp.stronglyMeasurable _).measurable p
  intro z
  have j (x : X) : dist (z*x)⁻¹ x⁻¹ = dist z⁻¹ 1 := by
    rw [mul_inv_rev]
    simpa using dist_mul_left x⁻¹ z⁻¹ 1
  have q : ∀ᵐ x ∂μ, |leftL2 z v x - v x| ≤ M * dist z⁻¹ 1 := by
    filter_upwards [leftL2_rep z v,e,(measurePreserving_mul_left μ z).quasiMeasurePreserving.ae e]
      with x hx hy hz
    rw [hx,hy,hz,← j x]
    exact i _ _
  have r := mul_nonneg p (dist_nonneg (x:=z⁻¹) (y:=1))
  have l := h.heat_sub_ceiling ht r (u:=leftL2 z v) (v:=v) (q.mono fun x hx =>
    (le_abs_self _).trans hx)
  have u := h.heat_sub_ceiling ht r (v:=leftL2 z v) (u:=v) (q.mono fun x hx =>
    (le_abs_self _).trans ((abs_sub_comm _ _).trans_le hx))
  rw [← Z.heat (h:=h) z ht] at l u
  filter_upwards [l,u,leftL2_rep z (h.heat t v)] with x hx hy hz
  rw [j,← hz,abs_le]
  exact ⟨by linarith,hx⟩

end
end LiYau.FormData.IsDirichlet
