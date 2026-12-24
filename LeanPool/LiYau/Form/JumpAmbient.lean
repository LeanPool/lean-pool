/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JumpDouble

/-! # Comparison of killed jumps with the ambient heat increments -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] {h : D.IsDirichlet}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable {p : ℝ → X → X → ℝ} {K : h.Kernel p}
namespace Kernel
namespace KilledRows
variable (R : KilledRows h K o)
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {w z : Lp ℝ 2 μ}

include R in
theorem jump_ambient (ht : 0 < t) (e : ⇑u =ᵐ[μ] f) (j : ⇑w =ᵐ[μ] fun x => f x ^ 2)
    (a : ⇑z =ᵐ[μ] U.indicator (fun _ => (1 : ℝ)))
    (b : ⇑v =ᵐ[μ] fun x => f x * z x) :
    h.jump o t u w z ≤ 2 * inner ℝ (u - h.heat t u) v - inner ℝ (w - h.heat t w) z := by
  obtain ⟨i,k⟩ := jump_integrable (h := h) (o := o) ht u w z
  have r := L2.integrable_inner (𝕜 := ℝ) (u - h.heat t u) v
  have l := L2.integrable_inner (𝕜 := ℝ) (w - h.heat t w) z
  rw [← k,L2.inner_def,L2.inner_def,← integral_const_mul,← integral_sub (r.const_mul 2) l]
  apply integral_mono_ae i ((r.const_mul 2).sub l)
  filter_upwards [e,j,a,b,Lp.coeFn_sub u (h.heat t u),Lp.coeFn_sub w (h.heat t w),
    R.jump_point ht e j a,jump_density_eq (h := h) (o := o) ht e j a,
    K.represents t ht w,K.represents t ht u,h.killed_zero o ht w,h.killed_zero o ht u,
    h.killed_zero o ht z] with x he hj ha hb hu hw hx hd hi hk zw zu zz
  change _ ≤ 2 * (v x * (u - h.heat t u : Lp ℝ 2 μ) x) -
    z x * (w - h.heat t w : Lp ℝ 2 μ) x
  rw [hd,hu,hw,Pi.sub_apply,Pi.sub_apply,he,hj,hb,ha]
  by_cases g : x ∈ U
  · rw [indicator_of_mem g,← hx,hi,hk]
    apply (R.jump_compare ht e j x _).trans
    exact le_of_eq (by ring)
  rw [indicator_of_notMem g,zw g,zu g,zz g]
  simp

theorem jump_eq (ht : 0 < t) (e : ⇑u =ᵐ[μ] f) (j : ⇑w =ᵐ[μ] fun x => f x ^ 2)
    (a : ⇑z =ᵐ[μ] U.indicator (fun _ => (1 : ℝ))) :
    (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (R.kernel t x y) *
      ENNReal.ofReal ((f x-f y)^2) ∂μ ∂μ) = ENNReal.ofReal (h.jump o t u w z) := by
  obtain ⟨i,k⟩ := jump_integrable (h := h) (o := o) ht u w z
  have b : ∀ᵐ x ∂μ, 0 ≤ h.jumpDensity o t u w z x := by
    filter_upwards [jump_density_eq (h := h) (o := o) ht e j a,R.jump_nonneg ht e j a] with x hx hy
    rwa [hx]
  have q : ∀ᵐ x ∂μ, x ∉ U → h.jumpDensity o t u w z x = 0 := by
    filter_upwards [h.killed_zero o ht w,h.killed_zero o ht u,h.killed_zero o ht z] with x a b c g
    simp [jumpDensity,a g,b g,c g]
  rw [← k,← setIntegral_eq_integral_of_ae_compl_eq_zero q,ofReal_integral_eq_lintegral_ofReal
    i.integrableOn (ae_restrict_of_ae b)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (R.jump_point ht e j a),
    ae_restrict_of_ae (jump_density_eq (h := h) (o := o) ht e j a)] with x hx hy
  rw [hy,← hx,ofReal_integral_eq_lintegral_ofReal
    (jump_integral (R.mem ht x) (R.integrable ht x) e j (f x)).1
    (ae_of_all _ fun _ => mul_nonneg (R.nonneg _ _ _) (sq_nonneg _))]
  have m : (fun y => ENNReal.ofReal (R.kernel t x y * (f x - f y)^2)) =
      U.indicator (fun y => ENNReal.ofReal (R.kernel t x y) * ENNReal.ofReal ((f x-f y)^2)) := by
    funext y
    by_cases g : y ∈ U
    · rw [indicator_of_mem g,ENNReal.ofReal_mul (R.nonneg _ _ _)]
    rw [indicator_of_notMem g,R.symm t x y,R.zero _ g,zero_mul,ENNReal.ofReal_zero]
  exact ((congrArg (fun l => ∫⁻ y, l y ∂μ) m).trans
    (lintegral_indicator o.measurableSet _)).symm

end KilledRows
end Kernel
end IsDirichlet
end
end LiYau.FormData
