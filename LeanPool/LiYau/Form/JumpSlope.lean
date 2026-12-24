/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Loss
public import LeanPool.LiYau.Form.JumpLimit
public import LeanPool.LiYau.Form.FluxWindow

/-! # The short-time limit of a localized heat increment -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau

theorem right_slope_limit {f g : ℝ → ℝ} {a : ℝ} (c : Continuous f)
    (j : ∀ t > 0, HasDerivAt f (-(g t)) t) (l : Tendsto g (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => (f 0 - f t) / t) (𝓝[>] 0) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,p,r⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp l ε he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with t ht ht'
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f (fun u => -g u)
    (show 0 < t from ht) c.continuousOn (fun u hu => j u hu.1)
  have k : (f 0 - f t) / t = g s := by rw [sub_zero] at e; rw [← neg_sub,neg_div,← e,neg_neg]
  rw [k]
  refine r ⟨Metric.mem_ball.mpr ?_, hs.1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
  exact hs.2.trans ht'

end LiYau
open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable [SigmaFinite μ] (d : h.EnergyDominant)
  {w z : Lp ℝ 2 μ} {M N : ℝ} {a₂ y r : F}


theorem jump_ambient_limit (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M)
    (j : ∀ᵐ x ∂μ, 0 ≤ z x ∧ z x ≤ 1) (b : ⇑v =ᵐ[μ] fun x => D.j a x * z x)
    (e : ∀ᵐ x ∂μ, D.j a₂ x = (D.j a x) ^ 2)
    (l : D.HasOperator (D.j a) w) :
    Tendsto (fun s => (2 * inner ℝ (D.j a - h.heat s (D.j a)) v -
      inner ℝ (D.j a₂ - h.heat s (D.j a₂)) z) / s) (𝓝[>] 0)
      (𝓝 (2 * ∫ x, h.formGamma d a x * z x ∂μ)) := by
  have q := right_slope_limit (g := fun s => D.energy a₂ (h.heatLift z s)) (((continuous_const
    (y := D.j a₂)).inner (𝕜 := ℝ) (h.heat_continuous z)
    )) (fun s hs => by rw [h.symm a₂]; exact h.heat_pair_diff a₂ z hs)
    (h.jump_pair_limit d i j e l)
  have k : (∫ x, D.j a x * w x * z x ∂μ) = inner ℝ w v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [b] with x hx
    change _ = v x * w x
    rw [hx]
    ring
  rw [k,h.heat_zero] at q
  have c := ((h.heat_pairing_limit l v).const_mul 2).sub q
  rw [show ∀ x y : ℝ, 2*x-2*(x-y)=2*y by intros;ring] at c
  apply c.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [inner_sub_left,h.heat_symm (le_of_lt (show 0 < s from hs))
    (D.j a₂),sub_div,mul_div_assoc]

end IsDirichlet
end
end LiYau.FormData
