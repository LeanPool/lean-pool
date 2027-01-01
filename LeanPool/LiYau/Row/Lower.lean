/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Center

/-! # Near-diagonal lower bound from overlap on one ball -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t r B A : ℝ} {x y : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

private theorem scalar_overlap {a b v : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (w : 0 < v) :
    a ≤ |a-b| + v*(a*b) + 1/(4*v) := by
  have i (z : ℝ) : z ≤ v*(z*z) + 1/(4*v) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*v*z-1)]
  rcases le_total a b with l|l
  · have u := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l p) w.le
    linarith [i a,abs_nonneg (a-b)]
  have u := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l q) w.le
  linarith [i b,le_abs_self (a-b)]

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
theorem overlap_lower (ht : 0 < t) (hr : 0 < r) (x y : X)
    (mass : ∫ z, G.p t x z ∂G.μ = 1)
    (tail : ∫ z in (ball x r)ᶜ, G.p t x z ∂G.μ ≤ 1 / 4)
    (tv : ∫ z, |G.p t x z - G.p t y z| ∂G.μ ≤ 1 / 4) :
    1 / 4 ≤ G.V x r * G.p (t+t) x y := by
  have a := G.integrable _ ht x
  have b := G.integrable _ ht y
  have l : Integrable (fun z => G.p t x z * G.p t y z) G.μ := by
    by_contra hn
    have e := G.semigroup _ ht _ ht x y
    simp_rw [G.symm t _ y] at e
    rw [integral_undef hn] at e
    exact (G.pos _ (add_pos ht ht) x y).ne' e
  have v := G.V_pos x hr
  have u := integral_add_compl measurableSet_ball a (s := ball x r)
  rw [mass] at u
  have d : Integrable (fun z => |G.p t x z - G.p t y z|) G.μ := (a.sub b).abs
  have w := (d.add (l.const_mul (G.V x r)))
  have o := setIntegral_le_integral w (s := ball x r) (ae_of_all _ fun z =>
    add_nonneg (abs_nonneg _) (mul_nonneg v.le
      (mul_nonneg (G.pos _ ht x z).le (G.pos _ ht y z).le)))
  have i : IntegrableOn (fun _ => 1/(4*G.V x r)) (ball x r) G.μ :=
    integrableOn_const (G.measure_ball_lt_top _ _).ne
  have k := integral_mono a.integrableOn (w.integrableOn.add i)
    (fun z => scalar_overlap (G.pos _ ht x z).le (G.pos _ ht y z).le v)
  rw [integral_add' w.integrableOn i,setIntegral_const,smul_eq_mul] at k
  rw [integral_add' d (l.const_mul _),integral_const_mul] at o
  have z : G.μ.real (ball x r) * (1 / (4 * G.V x r)) = 1 / 4 := by
    change G.V x r * _ = _
    field_simp
  rw [z] at k
  rw [G.semigroup _ ht _ ht]
  simp_rw [G.symm t _ y]
  linarith

end ShortTimeKernel
end
end LiYau
