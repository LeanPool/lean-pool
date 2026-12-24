/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ChainBound
public import LeanPool.LiYau.PowerLimit

/-! # A common inverse power for all local Laplacian iterates -/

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
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel

variable {r t : ℝ} {o x : X} {U : Set X} {a : ℕ → F} {χ g : X → ℝ}
  {B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

theorem wbe_chain_power (hr : 0 < r) (j : r ≤ R) (u : r ≤ 1)
    (q : h.SpatialCut d o (r / 2) M χ g) (k : tsupport χ ⊆ ball o r)
    (e : ∀ u, ⇑(B u) =ᵐ[μ] fun x => χ x * u x) (a : ℕ → F) :
    ∃ n : ℕ, PowerBound (K.chainRow h B a) (ball o (r/4)) r (n+1) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  obtain ⟨n,hn⟩ := exists_nat_gt (logb 2 c)
  refine ⟨n,?_⟩
  intro i
  have H := wbeHeight_pos hc hC
  let A := wbeHeight hc hC * (c^2*(G.V o r)⁻¹)
  have V := G.V_pos o hr
  have P : 0 ≤ A := by unfold A; positivity
  refine ⟨A * (∫ y in ball o r, |D.j (a i) y| ∂μ),
    mul_nonneg P (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro t ht x hx
  have h₀ := ht.1
  have t₀ := pow_pos ht.1 2
  have L := G.inverse_volume hc Dbl hr j t₀ (pow_le_pow_left₀ ht.1.le ht.2 2) (o:=o) (x:=x)
    (by rw [dist_comm];linarith [mem_ball.mp hx])
  have A₁ : (√(t^2)/r)^(-logb 2 c) ≤ (t^(n+1))⁻¹ := by
    rw [sqrt_sq ht.1.le,rpow_neg (by positivity)]
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity : 0 < t^(n+1))
    calc
      _ = t ^ ((n+1:ℕ):ℝ) := (rpow_natCast _ _).symm
      _ ≤ t ^ logb 2 c := rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans u) (by push_cast;linarith)
      _ ≤ _ := rpow_le_rpow ht.1.le (le_div_self ht.1.le hr u)
        (logb_nonneg (by norm_num) hc)
  rw [mul_div_right_comm]
  apply inner_support_bound (μ:=μ) measurableSet_ball (G.measure_ball_lt_top _ _)
  filter_upwards [e (K.row (t^2) x),K.row_ae t₀ x] with y hy hy'
  rw [hy,hy',abs_of_nonneg (mul_nonneg (q.range y).1 (K.pos _ t₀ x y).le)]
  refine ⟨(mul_le_of_le_one_left (K.pos _ t₀ x y).le (q.range y).2).trans ?_,
    fun i => by rw [image_eq_zero_of_notMem_tsupport (mt (@k _) i),zero_mul]⟩
  have E := tailScale_pos c
  apply (K.wbe_gaussian_upper h d m hc Dbl hC W hR t₀
    (pow_le_pow_left₀ ht.1.le (ht.2.trans j) 2) x y).trans
  refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr
    (by positivity)))).trans ?_
  unfold A
  rw [div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.trans (mul_le_mul_of_nonneg_left A₁ (by positivity))) H.le

end Kernel
end
end LiYau.FormData.IsDirichlet
