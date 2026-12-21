/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JumpPoint

/-! # Subadditivity under time doubling for the killed jump integral -/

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
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {w z : Lp ℝ 2 μ}

/-- The bilinear difference of killed semigroup pairings in the jump estimate. -/
def jump (h : D.IsDirichlet) (o : IsOpen U) (t : ℝ) (u w z : Lp ℝ 2 μ) :=
  2 * (inner ℝ w (h.killed o t z) - inner ℝ u (h.killed o t u))

/-- The integrand representing the difference of killed semigroup pairings. -/
def jumpDensity (h : D.IsDirichlet) (o : IsOpen U) (t : ℝ) (u w z : Lp ℝ 2 μ) (x : X) :=
  z x * h.killed o t w x - 2 * (u x * h.killed o t u x) + w x * h.killed o t z x

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem jump_integrable (ht : 0 < t) (u w z : Lp ℝ 2 μ) :
    Integrable (h.jumpDensity o t u w z) μ ∧ ∫ x, h.jumpDensity o t u w z x ∂μ
      = h.jump o t u w z := by
  obtain ⟨i,a⟩ := integral_pair_L2 (a := z) (b := h.killed o t w) EventuallyEq.rfl EventuallyEq.rfl
  obtain ⟨j,b⟩ := integral_pair_L2 (a := u) (b := h.killed o t u) EventuallyEq.rfl EventuallyEq.rfl
  obtain ⟨k,c⟩ := integral_pair_L2 (a := w) (b := h.killed o t z) EventuallyEq.rfl EventuallyEq.rfl
  refine ⟨(i.sub (j.const_mul 2)).add k,?_⟩
  unfold jumpDensity jump
  have l := integral_add (i.sub (j.const_mul 2)) k
  have r := integral_sub i (j.const_mul 2)
  rw [integral_const_mul,b,a] at r
  erw [r,c] at l
  refine l.trans ?_
  rw [h.killed_symm o ht w z,real_inner_comm u,real_inner_comm w]
  ring

namespace Kernel.KilledRows
variable (R : KilledRows h K o)

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem jump_density_eq (ht : 0 < t) (e : ⇑u =ᵐ[μ] f) (j : ⇑w =ᵐ[μ] fun x => f x ^ 2)
    (a : ⇑z =ᵐ[μ] U.indicator (fun _ => (1 : ℝ))) :
    ∀ᵐ x ∂μ, h.jumpDensity o t u w z x =
      h.killed o t w x - 2*f x*h.killed o t u x + (f x)^2*h.killed o t z x := by
  filter_upwards [h.killed_zero o ht w,e,j,a] with x hx he hj ha
  unfold jumpDensity
  rw [ha,he,hj,mul_assoc]
  by_cases i : x ∈ U
  · rw [indicator_of_mem i,one_mul]
  rw [hx i,mul_zero]

include R in
theorem jump_double (ht : 0 < t) (e : ⇑u =ᵐ[μ] f) (j : ⇑w =ᵐ[μ] fun x => f x ^ 2)
    (a : ⇑z =ᵐ[μ] U.indicator (fun _ => (1 : ℝ))) :
    h.jump o (t+t) u w z ≤ 2 * h.jump o t u w z := by
  obtain ⟨i,k⟩ := jump_integrable (h := h) (o := o) ht u w z
  have b : ∀ᵐ x ∂μ, h.killed o t z x ≤ 1 := by
    have q : ∀ᵐ x ∂μ, 0 ≤ z x ∧ z x ≤ 1 := by
      filter_upwards [a] with x hx
      by_cases y : x ∈ U <;> simp [hx,y]
    filter_upwards [h.killed_bounds o ht (q.mono fun _ hx => hx.1),
      h.heat_subMarkov ht.le z q] with x hx hy
    exact hx.2.trans hy.2
  rw [← k,jump,h.killed_add o ht ht,h.killed_add o ht ht,← h.killed_symm o ht w (h.killed o t z),
    ← h.killed_symm o ht u (h.killed o t u)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner (𝕜 := ℝ) _ _)
    (L2.integrable_inner (𝕜 := ℝ) _ _)]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) _ _).sub
    (L2.integrable_inner (𝕜 := ℝ) _ _)) i
  filter_upwards [b,jump_density_eq (h := h) (o := o) ht e j a,R.jump_nonneg ht e j a]
    with x hx hy hz
  rw [hy]
  change h.killed o t z x * h.killed o t w x - h.killed o t u x * h.killed o t u x ≤ _
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hz,
    sq_nonneg (h.killed o t u x - f x * h.killed o t z x)]

end Kernel.KilledRows
end IsDirichlet
end
end LiYau.FormData
