/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Osc
public import LeanPool.LiYau.Regular.Heat

/-! # Uniform essential oscillation decay for heat solutions from the L² unit ball -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Regularity
open Kernel
include m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel



variable {K W b : ℝ} {u z : Lp ℝ 2 μ}

omit hc Dbl hC P [μ.IsOpenPosMeasure] in
theorem iterate (L : Raise h d R K) (hr : 0 < r) (j : r ≤ R)
    (p : 0 ≤ M) (w : 0 < W) (q : M * r ^ 2 ≤ W) (k : 1 ≤ K)
    (i : D.HasOperator u z)
    (a : ∀ᵐ x ∂μ, x ∈ ball o (2 * r) → u x ∈ Icc b (b + 2 * K * W) ∧ |z x| ≤ M)
    (n : ℕ) :
    ∃ b' : ℝ, ∀ᵐ x ∂μ, x ∈ ball o (2*(r/4^n)) →
      u x ∈ Icc b' (b'+2*K*(shrink K^n*W)) ∧ |z x| ≤ M := by
  induction n with
  | zero => exact ⟨b,by simpa⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    have e := (shrink_bounds k).1
    have s : 0 < shrink K := by linarith
    have f : M*(r/4^n)^2 ≤ shrink K^n*W := by
      rw [div_pow,← mul_div_assoc,← pow_mul,mul_comm n,pow_mul]
      refine (div_le_div_of_nonneg_right q (by positivity)).trans ?_
      rw [div_eq_inv_mul,← inv_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
        (by norm_num;linarith) n) w.le
    rw [pow_succ (4:ℝ),pow_succ' (shrink K),mul_assoc (shrink K),
      show 2*(r/(4^n*4)) = r/4^n/2 by ring]
    exact contract h d m L (by positivity) ((div_le_self hr.le
      (one_le_pow₀ (by norm_num))).trans j) p (by positivity) f k i hB

/-- Uniform local essential oscillation control at positive times for the heat of unit-norm
data. -/
def Oscillation : Prop :=
  ∀ t : ℝ, 0 < t → ∀ o : X, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ v : Lp ℝ 2 μ, ‖v‖ ≤ 1 → ∃ b : ℝ,
      ∀ᵐ x ∂μ, x ∈ ball o r → h.heat t v x ∈ Icc b (b+ε)

theorem oscillation (hR : 0 < R) : Oscillation h := by
  obtain ⟨K,k,L⟩ := raise h d m hc Dbl hC P
  intro t ht o ε he
  obtain ⟨r,M,hr,j,p,b⟩ := heat_local h d m hc Dbl hC P ht hR o
  let W := M+M*(r/2)^2
  have w : 0 < W := by unfold W; positivity
  have q : M*(r/2)^2 ≤ W := le_add_of_nonneg_left p.le
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith [(shrink_bounds k).1] : 0 ≤ shrink K) (shrink_bounds k).2
  have A := (l.mul_const W).const_mul (2*K)
  rw [zero_mul,mul_zero] at A
  obtain ⟨n,hn⟩ := (A.eventually (gt_mem_nhds he)).exists
  refine ⟨2*(r/2/4^n),by positivity,fun v hv => ?_⟩
  obtain ⟨z,i,u⟩ := b v hv
  obtain ⟨B,hB⟩ := iterate h d m (o:=o) (b:=-M) L (half_pos hr)
    ((half_le_self hr.le).trans j) p.le w q k i (by
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      filter_upwards [u] with x hx hy
      obtain ⟨a,c⟩ := hx hy
      have g : W ≤ K*W := le_mul_of_one_le_left w.le k
      exact ⟨⟨(abs_le.mp a).1,by linarith [(abs_le.mp a).2,
        show M ≤ W from le_add_of_nonneg_right (by positivity)]⟩,c⟩) n
  exact ⟨B,by
    filter_upwards [hB] with x hx hy
    exact ⟨(hx hy).1.1,(hx hy).1.2.trans (add_le_add_right hn.le _)⟩⟩

end Regularity
end
end LiYau.FormData.IsDirichlet
