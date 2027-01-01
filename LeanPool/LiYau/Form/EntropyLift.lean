/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EntropyTaylor
public import LeanPool.LiYau.Form.BridgeKernel

/-! # Form-domain lifts for both terms of the entropy variation -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

include d
open scoped NNReal
variable {u v : F} {f g : X → ℝ} {M N ε : ℝ} {k l : ℝ≥0}

theorem lift_lip_interval {φ : ℝ → ℝ} (a : ⇑(D.j u) =ᵐ[μ] f)
    (b : ∀ x, f x ∈ Icc 0 M) (m : 0 ≤ M) (p : 0 < (k : ℝ))
    (i : LipschitzOnWith k φ (Icc 0 M)) :
    ∃ w : F, ⇑(D.j w) =ᵐ[μ] fun x => φ (f x) - φ 0 := by
  obtain ⟨ψ,j,e⟩ := i.extend_real
  have t : ∀ᵐ x ∂μ, |D.j u x| ≤ M := by
    filter_upwards [a] with x hx
    rw [hx,abs_of_nonneg (b x).1]
    exact (b x).2
  obtain ⟨w,r,_⟩ := h.formGamma_lipschitz d j p t
  refine ⟨w,?_⟩
  filter_upwards [a,r] with x hx he
  rw [he,hx,e (b x),e (show (0:ℝ) ∈ Icc 0 M from ⟨le_rfl,m⟩)]

theorem entropy_lift (a : ⇑(D.j u) =ᵐ[μ] f) (b : ∀ x, f x ∈ Icc 0 M)
    (m : 0 ≤ M) (he : 0 < ε) :
    ∃ w : F, ⇑(D.j w) =ᵐ[μ] fun x => Fe ε (f x) := by
  obtain ⟨_,_,p,_,i,_⟩ := entropy_lipschitz he M
  simpa [Fe] using h.lift_lip_interval d a b m p i

theorem entropy_gradient_lift (a : ⇑(D.j u) =ᵐ[μ] f) (b : ∀ x, f x ∈ Icc 0 M)
    (c : ⇑(D.j v) =ᵐ[μ] g) (e : ∀ x, |g x| ≤ N) (m : 0 ≤ M) (he : 0 < ε) :
    ∃ w : F, ⇑(D.j w) =ᵐ[μ] fun x => g x * Fe1 ε (f x) := by
  obtain ⟨_,l,_,p,_,i⟩ := entropy_lipschitz he M
  obtain ⟨w,r⟩ := h.lift_lip_interval d a b m p i
  have t : ∀ᵐ x ∂μ, |D.j w x| ≤ l*M := by
    filter_upwards [r] with x hx
    rw [hx]
    have s := i.dist_le_mul (f x) (b x) 0 ⟨le_rfl,m⟩
    rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg (b x).1] at s
    exact s.trans (mul_le_mul_of_nonneg_left (b x).2 l.coe_nonneg)
  obtain ⟨z,j⟩ := h.bounded_product v w (c.mono fun x hx => hx.symm ▸ e x) t
  refine ⟨z + Fe1 ε 0 • v,?_⟩
  filter_upwards [rep_add j (rep_smul c (Fe1 ε 0)),r,c] with x hx hw hv
  rw [hx,hw,hv]
  ring

end
end LiYau.FormData.IsDirichlet
