/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.OperatorChain
public import LeanPool.LiYau.Form.GeneratorLocal

/-! # The generator product formula with the cross term in L² -/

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

theorem operator_product_test {w : Lp ℝ 2 μ} {c : F}
    (e : ⇑(D.j a) =ᵐ[μ] f) (j : ⇑(D.j b) =ᵐ[μ] g)
    (i : ∀ x, |f x| ≤ M) (k : ∀ x, |g x| ≤ N)
    (l : D.HasOperator (D.j a) u) (r : ∀ z, (∀ᵐ x ∂μ, x ∉ tsupport f → D.j z x = 0) →
      D.energy b z = inner ℝ v (D.j z))
    (q : ⇑(D.j c) =ᵐ[μ] fun x => f x * g x)
    (p : ⇑w =ᵐ[μ] fun x => f x * v x + g x * u x - 2 * h.localBilin d f g x) :
    D.HasOperator (D.j c) w := by
  apply h.operator_of_residual d q
  intro z
  obtain ⟨B,hB⟩ := z.val.hasCompactSupport.exists_bound_of_continuous z.val.continuous
  have t : ∀ x, |z.val x| ≤ B := hB
  obtain ⟨u₁,m⟩ := h.product_lift e (h.coreLift_ae z) i t
  obtain ⟨_,n⟩ := h.product_lift j (h.coreLift_ae z) k t
  have y := integral_add (h.residual_integral d e n u).1 (h.residual_integral d j m v).1
  have s : ∀ᵐ x ∂μ, x ∉ tsupport f → D.j u₁ x = 0 := by
    filter_upwards [m] with x hx h'
    rw [hx,image_eq_zero_of_notMem_tsupport h',zero_mul]
  rw [h.residual_vanish d e l n,(h.residual_integral d j m v).2,r u₁ s,
    sub_self,add_zero] at y
  rw [← y]
  have fa : D.LocalDomain univ f := LocalDomain.of_global e
  have fb : D.LocalDomain univ g := LocalDomain.of_global j
  have fz : D.LocalDomain univ z.val := LocalDomain.of_global (h.coreLift_ae z)
  apply integral_congr_ae
  filter_upwards [h.bounded_leibniz d fz fa fb ⟨M,i⟩ ⟨N,k⟩,
    h.bounded_leibniz d fa fb fz ⟨N,k⟩ ⟨B,t⟩,
    h.bounded_leibniz d fb fa fz ⟨M,i⟩ ⟨B,t⟩,p] with x hx hy hz he
  unfold residual
  rw [h.localBilin_symm d _ z.val,hx,hy,hz,he,h.localBilin_symm d f z.val,
    h.localBilin_symm d g z.val,h.localBilin_symm d f g]
  ring

theorem operator_product {w : Lp ℝ 2 μ} {c : F}
    (e : ⇑(D.j a) =ᵐ[μ] f) (j : ⇑(D.j b) =ᵐ[μ] g)
    (i : ∀ x, |f x| ≤ M) (k : ∀ x, |g x| ≤ N)
    (l : D.HasOperator (D.j a) u) (r : D.HasOperator (D.j b) v)
    (q : ⇑(D.j c) =ᵐ[μ] fun x => f x * g x)
    (p : ⇑w =ᵐ[μ] fun x => f x * v x + g x * u x - 2 * h.localBilin d f g x) :
    D.HasOperator (D.j c) w := by
  obtain ⟨l₁,e₁,q₁⟩ := r
  have hb := h.injective e₁
  subst l₁
  exact h.operator_product_test d e j i k l (fun z _ => q₁ z) q p

theorem bilin_mem_L2 (e : ⇑(D.j b) =ᵐ[μ] g)
    (i : ∀ᵐ x ∂μ, √(h.localGamma d f x) ≤ M) :
    MemLp (h.localBilin d f g) 2 μ := by
  apply (memLp_two_iff_integrable_sq (h.localBilin_measurable d f g).aestronglyMeasurable).mpr
  apply ((h.localGamma_energy d e).1.const_mul (M^2)).mono'
    ((h.localBilin_measurable d f g).pow_const 2).aestronglyMeasurable
  filter_upwards [i,h.localBilin_cs d f g] with x hx hy
  have r := pow_le_pow_left₀ (abs_nonneg _) (hy.trans
    (mul_le_mul_of_nonneg_right hx (sqrt_nonneg _))) 2
  rw [sq_abs,mul_pow,sq_sqrt (h.localGamma_nonneg d g _)] at r
  rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem laplacian_product {F₁ G₁ : X → ℝ} {C : ℝ} (l : D.Laplacian f F₁)
    (r : D.Laplacian g G₁) (i : ∀ x, |f x| ≤ M) (k : ∀ x, |g x| ≤ N)
    (p : ∀ᵐ x ∂μ, √(h.localGamma d f x) ≤ C) :
    D.Laplacian (fun x => f x * g x) (fun x => f x * G₁ x + g x * F₁ x
      + 2*h.localBilin d f g x) := by
  obtain ⟨a,u,e,eu,hu⟩ := l
  obtain ⟨b,v,j,ev,hv⟩ := r
  obtain ⟨c,q⟩ := h.product_lift e j i k
  have y := mul_mem_L2 ((Lp.memLp (D.j a)).aestronglyMeasurable.congr e)
    (ae_of_all μ i) (Lp.memLp v)
  have z := mul_mem_L2 ((Lp.memLp (D.j b)).aestronglyMeasurable.congr j)
    (ae_of_all μ k) (Lp.memLp u)
  have s := (y.add z).add ((h.bilin_mem_L2 d j p).const_mul 2)
  let w := s.toLp _
  have t : ⇑w =ᵐ[μ] fun x => f x * v x + g x * u x + 2*h.localBilin d f g x := s.coeFn_toLp
  refine ⟨c,w,q,?_,h.operator_product d e j i k hu hv q ?_⟩
  · filter_upwards [t,eu,ev] with x hx hy hz
    rw [hx,hy,hz]
  filter_upwards [t,Lp.coeFn_neg w,Lp.coeFn_neg u,Lp.coeFn_neg v] with x hx hy hi hj
  rw [hy,hi,hj,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,hx]
  ring

end
end LiYau.FormData.IsDirichlet
