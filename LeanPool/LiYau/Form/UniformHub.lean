/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UniformD
public import LeanPool.LiYau.Form.ClassWeak

/-! # The uniform local characterization by weak PHI and Poisson estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
variable {S : Set ℝ}
variable [ProperSpace X]

/-- Weak parabolic Harnack and Poisson gradient estimates with uniform scale constants. -/
def UniformHub (S : Set ℝ) : Prop :=
  ∃ α H E : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ H ∧ 1 ≤ E ∧
    ∀ R ∈ S, 0 < R → D.WeakPHI (α*R) H ∧ (h.solutionClass d).PE (α*R) E

omit [CompleteSpace X] in
theorem UniformHub.local_scale (q : h.UniformHub d S) :
    ∃ α A δ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < A ∧ 1 ≤ δ ∧
      ∀ R ∈ S, 0 < R → (h.solutionClass d).LocLY (α*R) A δ := by
  obtain ⟨α,H,E,hα,j,hH,hE,L⟩ := q
  let G := 8*E*H*(1+theta0 3 H)
  have t := theta0_nonneg (b:=3) hH
  have g : 0 < G := by unfold G; positivity
  exact ⟨α,max 1 (9*G^2)*(4*theta0 3 H+16*3^2),max 1 (9*G^2),hα,j,
    by positivity,le_max_left _ _,fun R i hr =>
    (h.solutionClass d).HG_locLY ((h.solutionClass d).HG_of_PHI_PE
      (h.phi_of_weak_phi d (L R i hr).1) (L R i hr).2 hH (zero_le_one.trans hE))
      (by norm_num) hH g.le (by norm_num)⟩

namespace Kernel
variable (K : h.Kernel p)
include K m

theorem LY_iff_hub : h.UniformLY d p S ↔ h.UniformHub d S := by
  constructor
  · intro L
    obtain ⟨C,j,w⟩ := (K.LY_iff_wbe h d m).mp L
    have b := zero_le_one.trans j
    refine ⟨1,max 1 (phiCost j b),4*interiorCost C C,one_pos,le_rfl,le_max_left _ _,
      by unfold interiorCost; linarith [abs_nonneg (6*(C/interiorEta C C +
        2*C*interiorEta C C*(1+wbeCutConstant C C)))],?_⟩
    intro R i hr
    rw [one_mul]
    exact ⟨K.wbe_weak_phi h d m j (w R i hr).1 b (w R i hr).2 hr,
      K.wbe_poisson h d m j (w R i hr).1 b (w R i hr).2 hr⟩
  intro q
  obtain ⟨α,A,δ,hα,j,hA,hδ,u⟩ := q.local_scale h d
  refine ⟨4*A/α^2,δ,by positivity,hδ,?_⟩
  intro R i hr t ht x
  have L := K.local_to_LY h d (mul_pos hα hr) hA (u R i hr)
  filter_upwards [L t ht x] with y hy
  rw [mul_pow,← div_div] at hy
  exact hy.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (le_div_self (by positivity) (by positivity) (pow_le_one₀ hα.le j)) ht.le))

end Kernel
end
end LiYau.FormData.IsDirichlet
