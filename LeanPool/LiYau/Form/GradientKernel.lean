/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicHeat
public import LeanPool.LiYau.Form.BilinearRules
public import LeanPool.LiYau.Form.KernelPair
public import LeanPool.LiYau.Gradients

/-! # The canonical gradient-kernel interface -/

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

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem localGamma_log (hf : D.LocalDomain univ f) (c : Continuous f) (j : ∀ x, 0 < f x) :
    ∀ᵐ x ∂μ, h.localGamma d f x = (f x)^2 * h.localGamma d (fun y => Real.log (f y)) x := by
  obtain ⟨a,b⟩ := h.localGamma_chain d (S := Ioi (0:ℝ)) (f := f)
    (φ := Real.log) (φ' := fun z => z⁻¹) isOpen_Ioi j
    (fun z hz => Real.hasDerivAt_log (ne_of_gt hz))
    (continuousOn_id.inv₀ (fun _ hz => ne_of_gt hz)) c hf
  have t := (h.localGamma_chain d isOpen_univ (fun _ => mem_univ _)
    (fun z _ => Real.hasDerivAt_exp z) Real.continuous_exp.continuousOn
    (c.log (fun x => (j x).ne')) a).2
  simp only [Function.comp_def,Real.exp_log (j _)] at b t
  filter_upwards [b,t] with x hx hy
  rw [inv_pow,le_inv_mul_iff₀ (sq_pos_of_pos (j x))] at hx
  exact le_antisymm hy hx

namespace Kernel

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
  [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem row_rep (ht : 0 < t) (x : X) : ⇑(D.j (K.formRow 0 t x)) =ᵐ[μ] p t x := by
  simpa only [iteratedDeriv_zero] using K.point_version 0 ht x

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
include K in
theorem pair_ibp {u : F} (e : ⇑(D.j u) =ᵐ[μ] f) (x : X) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ y, p s x y * f y ∂μ)
      (-∫ y, h.localBilin d (p t x) f y ∂μ) t := by
  rw [(h.localBilin_mass d (K.row_rep h ht x) e).2,K.formRow_equation 0 ht,neg_neg]
  exact K.pair_derivative ht x e

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
include m in
theorem lip_rep (l : ∃ k, LipschitzWith k f) (k : HasCompactSupport f) :
    ∃ a : F, ⇑(D.j a) =ᵐ[μ] f := by
  obtain ⟨_,i⟩ := l
  exact h.compact_support_lift (h.intrinsic_rademacher d m isOpen_univ i.lipschitzOnWith).1
    i.continuous k (subset_univ _)

/-- Equip the intrinsic heat kernel with its gradient estimates. -/
def intrinsicGradient (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d) :
    GradientKernel X where
  toHeatKernelSpace := K.intrinsicHeat h d m
  Γb := h.localBilin d
  Γ_measurable := h.localGamma_measurable d
  mass_le_one t ht x := by
    rw [K.intrinsicHeat_pos_eq h d m ht]
    exact K.mass_le_one ht x
  mass_antitone x s t hs j := by
    rw [K.intrinsicHeat_pos_eq h d m hs,K.intrinsicHeat_pos_eq h d m (hs.trans_le j)]
    exact K.mass_antitone x hs j
  chain_log t ht x := by
    rw [K.intrinsicHeat_pos_eq h d m ht]
    exact h.localGamma_log d (.of_global (K.row_rep h ht x))
      ((K.spatial _ ht).comp (continuous_const.prodMk continuous_id)) (K.pos _ ht x)
  cs := h.localBilin_cs d
  ibp f l k x s hs := by
    obtain ⟨_,e⟩ := lip_rep h d m l k
    exact (K.intrinsicHeat_kernel h d m).pair_ibp h d e x hs
  Ph_continuous f l k s hs := by
    obtain ⟨_,e⟩ := lip_rep h d m l k
    exact (K.intrinsicHeat_kernel h d m).pair_continuous hs e
  l2_strong f l k := by
    obtain ⟨_,e⟩ := lip_rep h d m l k
    exact (K.intrinsicHeat_kernel h d m).pair_strong e

end Kernel
end
end LiYau.FormData.IsDirichlet
