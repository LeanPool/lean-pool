/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ValueBilinear
public import LeanPool.LiYau.Form.Operator

/-! # Testing the generator through the integrated bilinear density -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
open Metric
variable {φ φ' : ℝ → ℝ} {M N : ℝ}

omit [SigmaFinite μ] in
include h in
theorem product_lift (e : ⇑(D.j a) =ᵐ[μ] f) (j : ⇑(D.j b) =ᵐ[μ] g)
    (i : ∀ x, |f x| ≤ M) (k : ∀ x, |g x| ≤ N) :
    ∃ c : F, ⇑(D.j c) =ᵐ[μ] fun x => f x * g x := by
  obtain ⟨c,r⟩ := h.bounded_product a b
    (e.mono (fun x hx => hx.symm ▸ i x : ∀ x, D.j a x = f x → |D.j a x| ≤ M))
    (j.mono (fun x hx => hx.symm ▸ k x : ∀ x, D.j b x = g x → |D.j b x| ≤ N))
  refine ⟨c,?_⟩
  filter_upwards [e,j,r] with x hx hy hz
  rw [hz,hx,hy]

/-- The local bilinear density minus the proposed source paired with the test. -/
def residual (f : X → ℝ) (u : Lp ℝ 2 μ) (g : X → ℝ) (x : X) :=
  h.localBilin d f g x - g x * u x

theorem residual_integral (e : ⇑(D.j a) =ᵐ[μ] f) (j : ⇑(D.j b) =ᵐ[μ] g) (u : Lp ℝ 2 μ) :
    Integrable (h.residual d f u g) μ ∧
    ∫ x, h.residual d f u g x ∂μ = D.energy a b - inner ℝ u (D.j b) := by
  obtain ⟨i,k⟩ := h.localBilin_mass d e j
  have q : (fun x => inner ℝ (u x) (D.j b x)) =ᵐ[μ] fun x => g x * u x := by
    filter_upwards [j] with x hx
    rw [hx,Real.inner_apply,mul_comm]
  have r := (L2.integrable_inner (𝕜 := ℝ) u (D.j b)).congr q
  exact ⟨i.sub r,by unfold residual;rw [integral_sub i r,k,L2.inner_def,integral_congr_ae q]⟩

theorem residual_vanish (e : ⇑(D.j a) =ᵐ[μ] f) (l : D.HasOperator (D.j a) u)
    (j : ⇑(D.j b) =ᵐ[μ] g) : ∫ x, h.residual d f u g x ∂μ = 0 := by
  obtain ⟨c,i,k⟩ := l
  rw [(h.residual_integral d e j u).2,← h.injective i,k,sub_self]

theorem operator_of_residual (e : ⇑(D.j a) =ᵐ[μ] f)
    (q : ∀ w : D.coreSpace, ∫ x, h.residual d f u w.val x ∂μ = 0) :
    D.HasOperator (D.j a) u := by
  refine ⟨a,rfl,fun b => ?_⟩
  obtain ⟨w,l⟩ := h.coreLift_seq b
  apply tendsto_nhds_unique_of_eventuallyEq (((D.energy a).continuous.tendsto b).comp l)
    (tendsto_const_nhds.inner ((D.j.continuous.tendsto b).comp l))
  filter_upwards with n
  exact sub_eq_zero.mp ((h.residual_integral d e (h.coreLift_ae (w n)) u).2.symm.trans (q _))

end
end LiYau.FormData.IsDirichlet
