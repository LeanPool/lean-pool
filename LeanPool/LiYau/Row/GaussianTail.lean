/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Decay
public import LeanPool.LiYau.Row.Far

/-! # Gaussian tail at arbitrary radii under doubling and heat smoothing -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t r B : ℝ} {x y : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

theorem gaussian_tail (hc : 1 ≤ c) (D : G.rowVolume R c) (hC : 0 ≤ C) (L : G.rowLip R C)
    (hR : 0 < R) (ht : 0 < t) (j : t ≤ R ^ 2) (x : X) (mass : ∫ y, G.p t x y ∂G.μ ≤ 1)
    (b : 1 ≤ B) (q : ∀ n : ℕ, 2 ≤ n →
      (∑' j : ℕ, ENNReal.ofReal (tailb c C (j+n))) ≤
        ENNReal.ofReal (B * exp (-((n:ℝ)-1)^2 / tailScale c))) (hr : 0 ≤ r) :
    (∫ y in (ball x r)ᶜ, G.p t x y ∂G.μ) ≤
      B * exp 1 * exp (-(r^2 / (4*tailScale c*t))) := by
  let u := r/√t
  have hp := sqrt_pos.mpr ht
  have h := tailScale_pos c
  have i : 0 ≤ u := div_nonneg hr hp.le
  have e : r^2/(4*tailScale c*t) = u^2/(4*tailScale c) := by
    unfold u
    rw [div_pow,sq_sqrt ht.le]
    ring
  rw [e]
  by_cases a : 4 ≤ u
  · let n := ⌊u⌋₊
    have d : (n:ℝ) ≤ u := Nat.floor_le i
    have l : u < n+1 := Nat.lt_floor_add_one _
    have hn : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ (n:ℝ) by linarith)
    have k : (ball x r)ᶜ ⊆ (ball x ((n:ℝ)*√t))ᶜ :=
      compl_subset_compl.mpr (ball_subset_ball ((le_div_iff₀ hp).mp d))
    have z := G.tail_bound geo_step hc D hC (G.rowLip_indicator L) x ht hR j hn
    have w := (lintegral_mono_set k (f := fun z => ENNReal.ofReal (G.p t z x))).trans
      (z.trans (q n hn))
    simp_rw [G.symm t _ x] at w
    rw [← ofReal_integral_eq_lintegral_ofReal (G.integrable _ ht x).integrableOn
      (ae_of_all _ fun y => (G.pos _ ht x y).le)] at w
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp w |>.trans
    have p : u^2/(4*tailScale c) ≤ ((n:ℝ)-1)^2 / tailScale c := by
      rw [div_le_div_iff₀ (by positivity) h]
      have m := pow_le_pow_left₀ i (show u ≤ 2*((n:ℝ)-1) by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_right m h.le]
    apply mul_le_mul (le_mul_of_one_le_right (by linarith) (one_le_exp (by norm_num))) _
      (exp_pos _).le (by positivity)
    rw [neg_div]
    exact exp_le_exp.mpr (neg_le_neg p)
  apply le_trans ((setIntegral_le_integral (G.integrable _ ht x)
    (ae_of_all _ fun z => (G.pos _ ht x z).le)).trans mass)
  rw [mul_assoc,← exp_add]
  apply one_le_mul_of_one_le_of_one_le b
  apply one_le_exp
  have v : 16 ≤ tailScale c := le_max_right _ _
  rw [← sub_eq_add_neg,sub_nonneg,div_le_iff₀ (by positivity)]
  nlinarith

end ShortTimeKernel
end
end LiYau
