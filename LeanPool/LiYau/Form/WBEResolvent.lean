/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBE
public import LeanPool.LiYau.KT

/-! # The resolvent estimate without any support restriction -/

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
variable {M N R C : ℝ} {p : ℝ → X → X → ℝ}
variable [ProperSpace X] [Nonempty X]
namespace Kernel
variable {h} (K : h.Kernel p) (d : h.EnergyDominant)
include K

theorem wbe_resolvent (W : h.HasWBE d p R C) (ht : 0 < t) (j : t ≤ R ^ 2)
    (l : D.Laplacian f g) (i : ∀ x, |f x| ≤ M) (b : ∀ᵐ x ∂μ, |g x| ≤ N) (n : 0 ≤ N) :
    ∀ᵐ x ∂μ, √(h.localGamma d f x) ≤ C/√t*M + 2*C*√t*N := by
  obtain ⟨a,v,e,q,k⟩ := l
  obtain ⟨x⟩ := ‹Nonempty X›
  have y := K.wbe_L2 d W ht j
    (e.mono (fun x hx => hx.symm ▸ i x : ∀ x, D.j a x = f x → |D.j a x| ≤ M))
    ((abs_nonneg _).trans (i x))
  have z : ∀ᵐ x ∂μ, |v x| ≤ N := by
    filter_upwards [q,b] with x hx hy
    rwa [hx]
  obtain ⟨u,r⟩ := GradientKernel.integral_sqrt_bound (Λ := 0) (A := 1) one_pos ht
  simp only [sqrt_zero,zero_add,sqrt_one,zero_mul,one_mul] at u r
  let φ := fun s => C * N * (1 / √s)
  have m : IntervalIntegrable φ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (u.const_mul _)
  have w (s) (hs : s ∈ Ioc 0 t) :
      ∀ᵐ x ∂μ, √(h.formGamma d (h.heatLift v s) x) ≤ φ s := by
    rw [show φ s = C/√s*N by unfold φ;ring]
    exact K.wbe_L2 d W hs.1 (hs.2.trans j) z n
  have u' := h.slope_resolvent d k ht w m
  rw [intervalIntegral.integral_of_le ht.le,show (∫ s in Ioc (0:ℝ) t, φ s) = 2*C*√t*N by
    unfold φ; rw [integral_const_mul,r]; ring] at u'
  filter_upwards [y,u',h.localGamma_global d e] with x hx hy hz
  rw [hz]
  exact hy.trans (add_le_add hx le_rfl)

end Kernel
end
end LiYau.FormData.IsDirichlet
