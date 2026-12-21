/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Lower

/-! # A uniform near-diagonal lower bound from conservation and smoothing -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t r B A : ℝ} {x y : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

/-- The fraction of the diffusion radius over which the row gradient bound preserves positivity. -/
def nearRadius (C : ℝ) := 1 / (8*(1+C))
/-- The local mass threshold obtained by comparing the volumes at two diffusion scales. -/
def nearMass (c : ℝ) (n : ℕ) := 1 / (4 * (c^2 * exp (4*log c*n)))

theorem near_lower (hc : 1 ≤ c) (D : G.rowVolume R c)
    (hC : 0 ≤ C) (L : G.rowLip R C) (hR : 0 < R)
    (mass : ∀ s > 0, ∀ x, ∫ y, G.p s x y ∂G.μ = 1)
    (tv : ∀ s > 0, s ≤ R ^ 2 → ∀ x y, (∫ z, |G.p s x z - G.p s y z| ∂G.μ) ≤
      C / √s * dist x y)
    {n : ℕ} (hn : 2 ≤ n) (q : (∑' j : ℕ, ENNReal.ofReal (rowTail c C (j + n))) ≤
        ENNReal.ofReal (1 / 4))
    (ht : 0 < t) (j : t ≤ R ^ 2) (x y : X) (w : dist x y ≤ nearRadius C * √t) :
    nearMass c n ≤ G.V x (√t) * G.p t x y := by
  let s := t/2
  have i : 0 < s := half_pos ht
  have k := (half_le_self ht.le).trans j
  have hp := sqrt_pos.mpr i
  have a : ∫ z in (ball x (n*√s))ᶜ, G.p s x z ∂G.μ ≤ 1/4 := by
    have e := G.tail_bound geo_step hc D hC (G.rowLip_indicator L) x i hR k hn
    simp_rw [G.symm s _ x] at e
    rw [← ofReal_integral_eq_lintegral_ofReal (G.integrable _ i x).integrableOn
      (ae_of_all _ fun z => (G.pos _ i x z).le)] at e
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/4)).mp
    exact e.trans ((tsum_le_tsum (fun j => ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (tailb_nonneg hC _) (one_le_pow₀ hc)))).trans q)
  have b : ∫ z, |G.p s x z - G.p s y z| ∂G.μ ≤ 1/4 := by
    apply (tv s i k x y).trans
    have z : √t ≤ 2*√s := by
      have l : t = s+s := (add_halves t).symm
      nlinarith [sq_sqrt ht.le,sq_sqrt i.le,sqrt_nonneg t]
    apply (mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left z
      (show 0 ≤ nearRadius C by unfold nearRadius; positivity))) (by positivity : 0 ≤ C/√s)).trans
    unfold nearRadius
    field_simp
    linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have u := G.overlap_lower i (mul_pos np hp) x y (mass _ i x) a b
  rw [show s+s=t from add_halves t] at u
  have z := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (G.measure_ball_lt_top x _).ne)
      (rev_vol1 G.μ geo_step hc D x hp ((sqrt_le_sqrt k).trans_eq (sqrt_sq hR.le))
        (mul_pos np hp).le)
  rw [mul_div_cancel_right₀ _ hp.ne', ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at z
  have v : G.V x (√s) ≤ G.V x (√t) := ENNReal.toReal_mono (G.measure_ball_lt_top _ _).ne
    (measure_mono (ball_subset_ball (sqrt_le_sqrt (half_le_self ht.le))))
  have e := u.trans (mul_le_mul_of_nonneg_right
    (z.trans (mul_le_mul_of_nonneg_left v (by positivity))) (G.pos _ ht x y).le)
  unfold nearMass
  rw [div_le_iff₀ (by positivity)]
  linarith

end ShortTimeKernel
end
end LiYau
