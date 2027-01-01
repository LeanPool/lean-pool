/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UnitLimit

/-! # Cutoff estimates for admissible functions of the intrinsic metric -/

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


/-- Continuous local form functions with energy density at most one. -/
def Admissible (f : X → ℝ) : Prop :=
  Continuous f ∧ D.LocalDomain univ f ∧ ∀ᵐ x ∂μ, h.localGamma d f x ≤ 1

variable {f ψ : X → ℝ} {a : F} {M : ℝ} {V : Set X}

theorem unit_cutoff (hf : h.Admissible d f) (b : ∀ x, |f x| ≤ M)
    (c : Continuous ψ) (k : HasCompactSupport ψ) (e : ⇑(D.j a) =ᵐ[μ] ψ)
    (o : IsOpen V) (i : EqOn ψ 1 V) :
    ∃ w ∈ h.unitOn d V, (⇑(D.j w) =ᵐ[μ] fun x => ψ x * f x) ∧
      D.energy w w ≤ 2*‖D.j a‖^2 + 2*M^2*D.energy a a := by
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuous c
  obtain ⟨p,q⟩ := h.localGamma_product d (.of_global e) hf.2.1 ⟨B,hB⟩ ⟨M,b⟩
  obtain ⟨w,hw⟩ := h.compact_support_lift p (c.mul hf.1) k.mul_right (subset_univ _)
  have g : h.localGamma d (fun x => ψ x * f x) =ᵐ[μ.restrict V] h.localGamma d f := by
    apply h.localGamma_local d o (c := 0)
    filter_upwards with x hx
    rw [show ψ x = 1 from i hx,one_mul,add_zero]
  refine ⟨w,?_,hw,?_⟩
  · change ∀ᵐ x ∂μ.restrict V, h.formGamma d w x ≤ 1
    filter_upwards [g,ae_restrict_of_ae (h.localGamma_global d hw),
      ae_restrict_of_ae hf.2.2] with x hx he ht
    rwa [← he,hx]
  obtain ⟨t,l⟩ := h.localGamma_energy d hw
  obtain ⟨r,j⟩ := h.localGamma_energy d e
  obtain ⟨s,m⟩ := sq_L2 _ e
  rw [l,j,← m,← integral_const_mul,← integral_const_mul,
    ← integral_add (s.const_mul 2) (r.const_mul (2*M^2))]
  refine integral_mono_ae t ((s.const_mul 2).add (r.const_mul (2*M^2))) ?_
  filter_upwards [q,hf.2.2] with x hx he
  have y := hx.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (b x) (Real.sqrt_nonneg _)))
  rw [Real.sqrt_one,mul_one] at y
  have u := pow_le_pow_left₀ (Real.sqrt_nonneg _) y 2
  rw [Real.sq_sqrt (h.localGamma_nonneg d _ _)] at u
  refine u.trans ?_
  have aux (r s : ℝ) : (r+s)^2 ≤ 2*r^2 + 2*s^2 := by nlinarith [sq_nonneg (r-s)]
  apply (aux _ _).trans
  rw [sq_abs,mul_pow,Real.sq_sqrt (h.localGamma_nonneg d _ _)]
  exact le_of_eq (by ring)

end
end LiYau.FormData.IsDirichlet
