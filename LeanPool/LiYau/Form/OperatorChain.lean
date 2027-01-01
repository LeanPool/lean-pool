/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.OperatorTests

/-! # Generator chain rule by testing against the continuous core -/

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
variable {φ'' : ℝ → ℝ} {C E : ℝ} {w : F}

theorem operator_chain (e : ⇑(D.j a) =ᵐ[μ] f) (l : D.HasOperator (D.j a) u)
    (j : ⇑(D.j b) =ᵐ[μ] φ ∘ f) (q : ⇑(D.j w) =ᵐ[μ] φ' ∘ f)
    (k : ∀ r, HasDerivAt φ (φ' r) r) (r : ∀ z, HasDerivAt φ' (φ'' z) z)
    (c : Continuous φ'') (m : ∀ z, |φ' z| ≤ M)
    (y : ⇑v =ᵐ[μ] fun x => φ' (f x) * u x - φ'' (f x) * h.localGamma d f x) :
    D.HasOperator (D.j b) v := by
  apply h.operator_of_residual d j
  intro z
  obtain ⟨B,hB⟩ := z.val.hasCompactSupport.exists_bound_of_continuous z.val.continuous
  have i : ∀ x, |z.val x| ≤ B := hB
  have p : ∀ x, |(φ' ∘ f) x| ≤ M := fun _ => m _
  obtain ⟨_,t⟩ := h.product_lift q (h.coreLift_ae z) p i
  rw [← h.residual_vanish d e l t]
  have fa : D.LocalDomain univ f := LocalDomain.of_global e
  have fb : D.LocalDomain univ (φ ∘ f) := LocalDomain.of_global j
  have fw : D.LocalDomain univ (φ' ∘ f) := LocalDomain.of_global q
  have fz : D.LocalDomain univ z.val := LocalDomain.of_global (h.coreLift_ae z)
  have cp := continuous_iff_continuousAt.mpr fun x => (r x).continuousAt
  apply integral_congr_ae
  filter_upwards [h.bounded_leibniz d fa fw fz ⟨M,p⟩ ⟨B,i⟩,h.bilin_values_chain d fz fa fb k cp,
    h.bilin_values_chain d fa fa fw r c,h.localBilin_self d fa,y] with x hx hy hz hi he
  unfold residual
  rw [h.localBilin_symm d (φ ∘ f) _,hx,hy,hz,hi,he,h.localBilin_symm d f z.val,
    Function.comp_apply]
  simp only [Function.comp_apply]
  ring

omit [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [μ.Regular] [SigmaFinite μ] [MetricSpace X] [CompleteSpace F] in
theorem mul_mem_L2 (i : AEStronglyMeasurable f μ) (k : ∀ᵐ x ∂μ, |f x| ≤ M)
    (j : MemLp g 2 μ) : MemLp (fun x => f x * g x) 2 μ := by
  apply (j.const_mul M).of_le (i.mul j.aestronglyMeasurable)
  filter_upwards [k] with x hx
  rw [Pi.mul_apply,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) (norm_nonneg _)

theorem gamma_mem_L2 (e : ⇑(D.j a) =ᵐ[μ] f)
    (i : ∀ᵐ x ∂μ, h.localGamma d f x ≤ E) : MemLp (h.localGamma d f) 2 μ := by
  have j := (h.localGamma_energy d e).1
  apply (memLp_two_iff_integrable_sq j.aestronglyMeasurable).mpr
  apply (j.const_mul E).mono' ((h.localGamma_measurable d f).pow_const 2).aestronglyMeasurable
  filter_upwards [i] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right hx (h.localGamma_nonneg d f x)

end
end LiYau.FormData.IsDirichlet
