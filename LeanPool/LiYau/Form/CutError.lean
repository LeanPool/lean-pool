/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CutDerivative

/-! # Pointwise control of the boundary error by a positive truncated heat test -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable {χ g : X → ℝ} {M r : ℝ} {z : X}

open Real

theorem SpatialCut.error (q : h.SpatialCut d z r M χ g) (hr : 0 < r) (hm : 0 < M)
    {R κ N J ε : ℝ} (k : 0 < κ) (n : 0 < N) (j : 0 < J)
    (b : tsupport χ ⊆ ball z R)
    (p : 0 ≤ ε) (e : ε ≤ J / 2 * exp (-κ * R ^ 2))
    {u w : Lp ℝ 2 μ} {f : X → ℝ} (i : ∀ x, 0 ≤ f x)
    (l : ∀ᵐ x ∂μ, J * exp (-κ * dist x z ^ 2) ≤ u x)
    (a : ∀ᵐ x ∂μ, f x + 2 * √(h.localGamma d f x) ≤ N * exp (-(κ + 1) * dist x z ^ 2))
    (y : ⇑w =ᵐ[μ] fun x => f x * g x + 2 * h.localBilin d χ f x) :
    ∀ᵐ x ∂μ, |w x| ≤ (M*N*2/J * exp (-(r^2))) * excess p u x := by
  have E := q.flat h d (isClosed_tsupport χ).isOpen_compl (u := 0)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  filter_upwards [q.flat h d isOpen_ball q.one,E,h.localBilin_cs d χ f,q.bound,q.grad,
    l,a,y,excess_ae p u] with x hx hx' hcs hb hg hl ha hy he
  rw [hy,he,Function.comp_apply,above]
  have F (H : g x = 0 ∧ h.localGamma d χ x = 0) :
      |f x * g x + 2*h.localBilin d χ f x| = 0 := by
    rw [H.2,sqrt_zero,zero_mul,abs_nonpos_iff] at hcs
    simp [H.1,hcs]
  by_cases X₀ : x ∈ tsupport χ
  · by_cases X₁ : x ∈ ball z r
    · rw [F (hx X₁)]
      exact mul_nonneg (by positivity) (le_max_right _ _)
    have dr := not_lt.mp (mt mem_ball.mpr X₁)
    have dR := mem_ball.mp (b X₀)
    have H : ε ≤ J / 2 * exp (-κ * dist x z ^ 2) :=
      e.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ dist_nonneg dR.le 2) (neg_nonpos.mpr k.le))) (by positivity))
    have Z : J / 2 * exp (-κ * dist x z ^ 2) ≤ max (u x - ε) 0 :=
      le_max_of_le_left (by linarith)
    have A : |f x * g x + 2*h.localBilin d χ f x| ≤ M * (N * exp (-(κ+1)*dist x z ^ 2)) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (i x),abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply le_trans _ (mul_le_mul_of_nonneg_left ha hm.le)
      have V := hcs.trans (mul_le_mul_of_nonneg_right hg (sqrt_nonneg _))
      nlinarith [mul_le_mul_of_nonneg_left hb (i x)]
    apply A.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left Z (by positivity))
    rw [show -(κ+1)*dist x z ^ 2 = -(dist x z ^ 2) + -κ * dist x z ^ 2 by ring,exp_add]
    calc
      _ ≤ M * (N * (exp (-(r^2)) * exp (-κ * dist x z ^ 2))) := by gcongr
      _ = _ := by field_simp
  · rw [F (hx' X₀)]
    exact mul_nonneg (by positivity) (le_max_right _ _)
end
end LiYau.FormData.IsDirichlet
