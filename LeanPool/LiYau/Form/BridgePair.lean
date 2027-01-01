/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GradientKernel
public import LeanPool.LiYau.Form.Multiplier

/-! # The time derivative of the weighted bridge pairing -/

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


omit [CompleteSpace F] [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [μ.Regular] [SigmaFinite μ] [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem multiplier_symm (L : F →L[ℝ] F) (e : ∀ a, ∀ᵐ x ∂μ, D.j (L a) x = f x * D.j a x)
    (a b : F) : D.mass (L a) b = D.mass (L b) a := by
  rw [D.mass_eq,D.mass_eq]
  apply integral_congr_ae
  filter_upwards [e a,e b] with x hx hy
  rw [hx,hy]
  ring

namespace Kernel

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem bridge_mass_deriv (L : F →L[ℝ] F)
    (e : ∀ a, ∀ᵐ x ∂μ, D.j (L a) x = f x * D.j a x)
    (x y : X) (hs : 0 < s) (ht : s < t) :
    HasDerivAt (fun r => D.mass (L (K.formRow 0 r x)) (K.formRow 0 (t-r) y))
      (D.energy (K.formRow 0 (t-s) y) (L (K.formRow 0 s x)) -
       D.energy (K.formRow 0 s x) (L (K.formRow 0 (t-s) y))) s := by
  have a := (D.j.comp L).hasFDerivAt.comp_hasDerivAt s (K.formRow_deriv 0 hs x)
  have b := (K.formRow_deriv 0 (sub_pos.mpr ht) y).scomp s ((hasDerivAt_id' s).const_sub t)
  rw [neg_smul,one_smul] at b
  have c := D.j.hasFDerivAt.comp_hasDerivAt s b
  have j := a.inner ℝ c
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,map_neg,inner_neg_right] at j
  rw [K.formRow_equation 0 (sub_pos.mpr ht),K.formRow_equation 0 hs,
    multiplier_symm L e (K.formRow 0 (t-s) y),sub_neg_eq_add]
  exact j

omit [CompleteSpace X] in
include K m in
theorem bridge_pair_derivative (l : ∃ k, LipschitzWith k f) (k : HasCompactSupport f)
    (x y : X) (hs : 0 < s) (ht : s < t) :
    HasDerivAt (fun r => ∫ z, f z * (p r x z * p (t-r) y z) ∂μ)
      (∫ z, (h.localBilin d (p (t-s) y) (fun z => f z * p s x z) z -
        h.localBilin d (p s x) (fun z => f z * p (t-s) y z) z) ∂μ) s := by
  obtain ⟨_,i⟩ := l
  obtain ⟨M,b⟩ := k.exists_bound_of_continuous i.continuous
  obtain ⟨L,e,_⟩ := (h.intrinsic_compatible d m).multiplier h i (M := M) b
  change ∀ a, ∀ᵐ z ∂μ, D.j (L a) z = f z * D.j a z at e
  have r (u : ℝ) (hu : 0 < u) (w : X) :
      ⇑(D.j (L (K.formRow 0 u w))) =ᵐ[μ] fun z => f z * p u w z := by
    filter_upwards [e (K.formRow 0 u w),K.row_rep h hu w] with z he hr
    rw [he,hr]
  obtain ⟨a,j⟩ := h.localBilin_mass d (K.row_rep h (sub_pos.mpr ht) y) (r s hs x)
  obtain ⟨c,q⟩ := h.localBilin_mass d (K.row_rep h hs x) (r (t-s) (sub_pos.mpr ht) y)
  rw [integral_sub a c,j,q]
  apply (K.bridge_mass_deriv h L e x y hs ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs ht] with u hu
  rw [D.mass_eq]
  apply integral_congr_ae
  filter_upwards [r u hu.1 x,K.row_rep h (sub_pos.mpr hu.2) y] with z hx hy
  rw [hx,hy]
  ring

end Kernel
end
end LiYau.FormData.IsDirichlet
