/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.GaussianTail

/-! # Splitting the heat kernel into two tails at half time -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t r B A : ℝ} {x y : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
theorem split_tail (ht : 0 < t) (x y : X)
    (a : ∀ w, G.p t x w ≤ A) (b : ∀ w, G.p t y w ≤ B) :
    G.p (t+t) x y ≤
      B * (∫ w in (ball x (dist x y/2))ᶜ, G.p t x w ∂G.μ) +
      A * (∫ w in (ball y (dist x y/2))ᶜ, G.p t y w ∂G.μ) := by
  let E := (ball x (dist x y/2))ᶜ
  let F := (ball y (dist x y/2))ᶜ
  have i : MeasurableSet E := measurableSet_ball.compl
  have j : MeasurableSet F := measurableSet_ball.compl
  rw [G.semigroup _ ht _ ht, ← integral_indicator i, ← integral_indicator j,
    ← integral_const_mul,← integral_const_mul,← integral_add
      (((G.integrable _ ht x).indicator i).const_mul B)
      (((G.integrable _ ht y).indicator j).const_mul A)]
  apply integral_mono_of_nonneg (ae_of_all _ fun w =>
    mul_nonneg (G.pos _ ht x w).le (G.pos _ ht w y).le)
    ((((G.integrable _ ht x).indicator i).const_mul B).add
      (((G.integrable _ ht y).indicator j).const_mul A))
  filter_upwards with w
  simp only [Pi.add_apply, G.symm t w y]
  have p := (G.pos _ ht x w).le
  have q := (G.pos _ ht y w).le
  have l := mul_nonneg (p.trans (a w)) (indicator_nonneg (s := F) (fun z _ =>
    (G.pos _ ht y z).le) w)
  by_cases v : w ∈ E
  · rw [indicator_of_mem v,mul_comm B]
    exact (mul_le_mul_of_nonneg_left (b w) p).trans (le_add_of_nonneg_right l)
  have k : w ∈ F := by
    simp only [E,mem_compl_iff,not_not,mem_ball] at v
    rw [mem_compl_iff,mem_ball]
    linarith [dist_triangle x w y,dist_comm x w]
  rw [indicator_of_notMem v,indicator_of_mem k,mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_right (a w) q

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
theorem volume_half (hc : 1 ≤ c) (D : G.rowVolume R c) (hR : 0 < R)
    (ht : 0 < t) (j : t ≤ R ^ 2) (x : X) :
    (G.V x (√(t/2)))⁻¹ ≤ c * (G.V x (√t))⁻¹ := by
  have u := G.rowWeight_dyadic (δ := 0) le_rfl hc D (half_pos ht)
    ((sqrt_le_sqrt ((half_le_self ht.le).trans j)).trans_eq (sqrt_sq hR.le)) 0 x
  rw [rowWeight,zero_add,two_mul,add_halves,pow_zero,div_one,pow_one,zero_add] at u; exact u

theorem upper_symmetric (hc : 1 ≤ c) (D : G.rowVolume R c)
    (hC : 0 ≤ C) (L : G.rowLip R C) (hR : 0 < R)
    (mass : ∀ s > 0, ∀ x, ∫ y, G.p s x y ∂G.μ ≤ 1)
    (ha : 0 ≤ A) (a : ∀ s > 0, s ≤ R ^ 2 → ∀ x y, G.p s x y ≤ A * (G.V x (√s))⁻¹)
    (b : 1 ≤ B) (q : ∀ n : ℕ, 2 ≤ n →
      (∑' j : ℕ, ENNReal.ofReal (tailb c C (j+n))) ≤
        ENNReal.ofReal (B * exp (-((n:ℝ)-1)^2 / tailScale c)))
    (ht : 0 < t) (j : t ≤ R^2) (x y : X) :
    G.p t x y ≤ A * c * B * exp 1 * ((G.V x (√t))⁻¹ + (G.V y (√t))⁻¹) *
      exp (-(dist x y ^ 2 / (8*tailScale c*t))) := by
  have i := half_pos ht
  have k := (half_le_self ht.le).trans j
  have w (z u) := (a _ i k z u).trans
    (mul_le_mul_of_nonneg_left (G.volume_half hc D hR ht j z) ha)
  have l := G.split_tail i x y (w x) (w y)
  rw [add_halves] at l
  have g (z) := G.gaussian_tail hc D hC L hR i k z (mass _ i z) b q
    (show 0 ≤ dist x y / 2 by positivity)
  have d (z) := (G.V_pos z (sqrt_pos.mpr ht)).le
  have u (z) : 0 ≤ A * (c * (G.V z (√t))⁻¹) := by have := d z; positivity
  apply l.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (g x) (u y))
    (mul_le_mul_of_nonneg_left (g y) (u x)))
  rw [show (dist x y/2)^2 / (4*tailScale c*(t/2)) =
    dist x y^2 / (8*tailScale c*t) by ring]
  exact le_of_eq (by ring)

end ShortTimeKernel
end
end LiYau
