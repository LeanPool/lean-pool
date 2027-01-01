/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UniformLY
public import LeanPool.LiYau.Form.WeakLocalLY

/-! # The uniform local characterizations (b) and (c) for the original form -/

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

/-- A local Li–Yau estimate with common constants over the indicated scales. -/
def UniformLocalLY (S : Set ℝ) : Prop :=
  ∃ A δ : ℝ, 0 < A ∧ 1 ≤ δ ∧ ∀ R ∈ S, 0 < R → (h.solutionClass d).LocLY R A δ

/-- A Harnack and gradient criterion with common constants over the indicated scales. -/
def UniformHG (S : Set ℝ) : Prop :=
  ∃ b H G η : ℝ, 1 ≤ b ∧ 1 ≤ H ∧ 0 < G ∧ 0 < η ∧ η < 1 ∧
    ∀ R ∈ S, 0 < R → (h.solutionClass d).CondHG R b H G η

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem UniformHG.toLocal (q : h.UniformHG d S) : h.UniformLocalLY d S := by
  obtain ⟨b,H,G,η,hb,hH,hG,hη,_,L⟩ := q
  have t := theta0_nonneg (b:=b) hH
  exact ⟨max 1 (9*G^2)*(4*theta0 b H+16*b^2),max 1 (9*G^2),by positivity,le_max_left _ _,
    fun R i hr => (h.solutionClass d).HG_locLY (L R i hr) hb hH hG.le hη⟩

namespace Kernel
variable (K : h.Kernel p)
include K m

omit m [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem local_to_LY (hr : 0 < R) (hA : 0 < A) (L : (h.solutionClass d).LocLY R A δ) :
    h.HasLY d p (4*A) (4*A/R^2) δ := by
  intro t ht x
  have q := (h.solutionClass d).locLY_kernel hr hA.le L
    (p:=p) (p':=fun s x y => iteratedDeriv 1 (fun t => p t x y) s) (x:=x)
    (fun S i => ⟨Ioi 0,univ,isOpen_Ioi,isOpen_univ,fun q hq => ⟨i q hq,mem_univ _⟩,
      K.classical_section x⟩) (fun s hs y => K.pos s hs x y) ht
  filter_upwards [q] with y hy
  change h.localGamma d (fun y => log (p t x y)) y - δ *
    (iteratedDeriv 1 (fun t => p t x y) t / p t x y) ≤ A * (4/t+1/R^2) at hy
  rw [iteratedDeriv_one] at hy
  have g : 0 ≤ A/R^2 := by positivity
  simp only [div_eq_mul_inv] at hy g ⊢
  linarith

theorem LY_uniform_HG (L : h.UniformLY d p S) : h.UniformHG d S := by
  obtain ⟨C,j,w⟩ := (K.LY_iff_wbe h d m).mp L
  have b := zero_le_one.trans j
  let H := max 1 (phiCost j b)
  have p : 1 ≤ H := le_max_left _ _
  have t := theta0_nonneg (b:=3) p
  exact ⟨3,H,8*(4*interiorCost C C)*H*(1+theta0 3 H),1/8,by norm_num,p,
    by unfold interiorCost; positivity,by norm_num,by norm_num,
    fun R i hr => K.wbe_HG h d m j (w R i hr).1 b (w R i hr).2 hr⟩

theorem LY_iff_local : h.UniformLY d p S ↔ h.UniformLocalLY d S := by
  refine ⟨fun L => (K.LY_uniform_HG h d m L).toLocal h d,?_⟩
  rintro ⟨A,δ,hA,hδ,q⟩
  exact ⟨4*A,δ,by positivity,hδ,fun R i hr => K.local_to_LY h d hr hA (q R i hr)⟩

theorem LY_iff_HG : h.UniformLY d p S ↔ h.UniformHG d S :=
  ⟨K.LY_uniform_HG h d m,fun q => (K.LY_iff_local h d m).mpr (q.toLocal h d)⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
