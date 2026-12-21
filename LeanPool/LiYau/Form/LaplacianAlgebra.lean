/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEResolvent
public import LeanPool.LiYau.Form.OperatorProduct
public import LeanPool.LiYau.Form.KernelL2

/-! # A bounded generator algebra under weak Bakry–Émery -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}


/-- A bounded function whose form Laplacian is essentially bounded. -/
def BoundedLaplacian (D : FormData μ F) (f g : X → ℝ) : Prop :=
  D.Laplacian f g ∧ (∃ M, ∀ x, |f x| ≤ M) ∧ ∃ N : ℝ, 0 ≤ N ∧ ∀ᵐ x ∂μ, |g x| ≤ N

namespace IsDirichlet
variable [CompleteSpace F] {h : D.IsDirichlet}
  [BorelSpace X] {p : ℝ → X → X → ℝ} {M N R C t : ℝ}
namespace Kernel
variable (K : h.Kernel p)
include K

theorem boundedLaplacian_heat [μ.IsOpenPosMeasure] [SigmaFinite μ] (l : D.BoundedLaplacian f g)
  (ht : 0 < t) :
    D.BoundedLaplacian (fun x => ∫ y, p t x y * f y ∂μ) (fun x => ∫ y, p t x y * g y ∂μ) := by
  obtain ⟨l,⟨M,i⟩,N,n,j⟩ := l
  refine ⟨K.laplacian_heat l ht,?_⟩
  obtain ⟨a,u,e,q,_⟩ := l
  refine ⟨⟨M,K.pair_bound ((Lp.memLp (D.j a)).ae_eq e) i ht⟩,N,n,?_⟩
  have k : ∀ᵐ x ∂μ, |u x| ≤ N := by
    filter_upwards [q,j] with x hx hy
    rwa [hx]
  filter_upwards [K.heat_version ht u,h.heat_abs_bound ht.le n k] with x hx hy
  rwa [K.pair_eq ht x q,← hx]

variable [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular]
  [SigmaFinite μ] [ProperSpace X] [Nonempty X] (d : h.EnergyDominant)
open Real

theorem boundedLaplacian_slope (W : h.HasWBE d p R C) (hr : 0 < R)
    (l : D.BoundedLaplacian f g) :
    ∃ B, 0 ≤ B ∧ ∀ᵐ x ∂μ, √(h.localGamma d f x) ≤ B := by
  obtain ⟨l,⟨M,i⟩,N,n,j⟩ := l
  have b := K.wbe_resolvent d W (sq_pos_of_pos hr) le_rfl l i j n
  exact ⟨max _ 0,le_max_right _ _,b.mono fun _ hx => hx.trans (le_max_left _ _)⟩

theorem boundedLaplacian_product (W : h.HasWBE d p R C) (hr : 0 < R)
    {k l : X → ℝ} (i : D.BoundedLaplacian f k) (j : D.BoundedLaplacian g l) :
    D.BoundedLaplacian (fun x => f x * g x) (fun x => f x*l x + g x*k x
      + 2*h.localBilin d f g x) := by
  obtain ⟨A,ha,a⟩ := K.boundedLaplacian_slope d W hr i
  obtain ⟨B,hb,b⟩ := K.boundedLaplacian_slope d W hr j
  obtain ⟨q,⟨M,m⟩,P,p₁,p₂⟩ := i
  obtain ⟨r,⟨N,n⟩,Q,q₁,q₂⟩ := j
  obtain ⟨x⟩ := ‹Nonempty X›
  have hm := (abs_nonneg _).trans (m x)
  have hn := (abs_nonneg _).trans (n x)
  refine ⟨h.laplacian_product d q r m n a,⟨M*N,fun x => ?_⟩,M*Q+N*P+2*(A*B),by positivity,?_⟩
  · rw [abs_mul]
    exact mul_le_mul (m x) (n x) (abs_nonneg _) hm
  filter_upwards [a,b,p₂,q₂,h.localBilin_cs d f g] with x hx hy hp hq he
  apply (abs_add_le _ _).trans
  apply add_le_add ((abs_add_le _ _).trans _) _
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (m x) hq (abs_nonneg _) hm)
      (mul_le_mul (n x) hp (abs_nonneg _) hn)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul hx hy (sqrt_nonneg _) ha)) (by norm_num)

end Kernel
end IsDirichlet
end
end LiYau.FormData
