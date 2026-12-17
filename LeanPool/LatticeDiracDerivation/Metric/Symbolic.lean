/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Clock
public import LeanPool.LatticeDiracDerivation.Metric.Transport

/-! # Local density identities -/

@[expose] public section
namespace LeanMetric.Symbolic
open LeanDirac LeanGauge Filter Topology
noncomputable section

/-- A local density invariant. The two area gradients need not be aligned. -/
def quad (x z a t : ℝ) := t ^ 2 - (1 + x + z) * t + x + a

theorem aligned (r p t : ℝ) :
    quad (r ^ 2 / 361) (p ^ 2 / 361) 0 t = poly r p t := by
  unfold quad poly m11 m22 mix
  ring

theorem extremePair {r p : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) :
    ∃ l f : ℝ, 0 < l ∧ l < 1 ∧ 1 < f ∧
      (∀ t, quad (r ^ 2 / 361) (p ^ 2 / 361) 0 t = (t - l) * (t - f)) ∧
      l * f = clock r ^ 2 ∧ l + f = 1 + (r ^ 2 + p ^ 2) / 361 := by
  obtain ⟨l,f,hl,lo,hi,el,ef,_⟩ := spectrum r p hr hp
  have ne : l ≠ f := (lo.trans hi).ne
  have prod := product_clock el ef ne
  have sum : l+f = 1+(r^2+p^2)/361 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    unfold poly m11 m22 mix at el ef
    linear_combination el - ef
  refine ⟨l,f,hl,lo,hi,?_,prod,sum⟩
  intro t
  unfold quad
  unfold clock at prod
  linear_combination t*sum - prod

/-- The tilted quadratic cannot add a root outside the outer pair. -/
theorem between {l f x z a t : ℝ} (sep : l < f) (ha : 0 ≤ a)
    (fac : ∀ s, quad x z 0 s = (s - l) * (s - f)) (h : quad x z a t = 0) :
    l ≤ t ∧ t ≤ f := by
  have ht : (t-l)*(t-f) ≤ 0 := by
    rw [← fac]
    unfold quad at *
    linarith
  constructor
  · by_contra! e
    exact (not_lt_of_ge ht) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  · by_contra! e
    exact (not_lt_of_ge ht) (mul_pos (by linarith) (by linarith))

theorem inverseData {l f u v x z a : ℝ}
    (lf : l * f = x) (sum : l + f = 1 + x + z) (uv : u * v = x + a) :
    x = l * f ∧ z = (1 - l) * (f - 1) ∧ a = u * v - l * f := by
  exact ⟨lf.symm,by linarith,by linarith⟩

/-- Positive squared-speed ratios factor uniquely into a common scale
and reciprocal residuals. Determinant one is a normalization choice. -/
theorem fixedSplit {a b l f g : ℝ}
    (hl : 0 < l) (hf : 0 < f) (pg : 0 < g)
    (prod : a * b = g ^ 2 * (l * f)) :
    ((a / l) / g) * ((b / f) / g) = 1 ∧
    ∀ k : ℝ, 0 < k → ((a / l) / k) * ((b / f) / k) = 1 → k = g := by
  constructor
  · field_simp
    linarith
  · intro k pk e
    field_simp at e
    have he : k^2 = g^2 := by
      apply mul_right_cancel₀ (mul_pos hl hf).ne'
      linarith
    exact (sq_eq_sq₀ pk.le pg.le).mp he

/-- Clocks set lapse N. With determinant-one residuals the spatial
coefficient B satisfies N²/B=N and hence B=N. -/
theorem spatialScale {N B : ℝ} (hn : 0 < N) (hb : 0 < B) :
    N ^ 2 / B = N ↔ B = N := by
  rw [div_eq_iff hb.ne',pow_two,mul_right_inj' hn.ne']
  exact eq_comm

/-- Removing a scale and a common clock by a radial cross ratio. -/
theorem clockRatio (r k M : ℝ) (hr : 0 < r) (hk : 0 < k) (hm : M ≠ 0) :
    (M / r) / (M / (k * r)) = k ∧ (M / r ^ 2) / (M / (k * r) ^ 2) = k ^ 2 := by
  constructor <;> field_simp

/-- A weak static metric shifts every speed-normalized response by a
common affine law. Two modes at the same speed cancel both coefficients. -/
theorem equalSpeedDifference (a h x u v : ℝ) :
    (a + h * x + u) - (a + h * x + v) = u - v := by ring

theorem residualFreedom (a h x u A H : ℝ) :
    a + h * x + u = A + H * x + (u + (a - A) + (h - H) * x) := by ring

theorem nullTest (x y z a h : ℝ) :
    (y - z) * (a + h * x) + (z - x) * (a + h * y) + (x - y) * (a + h * z) = 0 := by ring

/-- Two distinct detector windows separate the bulk and endpoint terms. -/
theorem windows {A B a b x y : ℝ} (ne : x ≠ y)
    (hx : a = A + B * x) (hy : b = A + B * y) :
    A = (x * b - y * a) / (x - y) ∧ B = (a - b) / (x - y) := by
  rw [hx, hy]
  constructor <;> apply (eq_div_iff (sub_ne_zero.mpr ne)).2 <;> ring

/-- For the conditional ray transport of Transport.lean, the two
small-speed intercepts cannot both equal the native clock target one.
x = r²/361, z = P/361, y = x sqrt(A/B), s is the radial slope.
No numerical choice of homogeneous reference is used. -/
theorem clockObstruction {x y z s l f u v : ℝ}
    (px : 0 < x) (small : x ≤ 1) (py : 0 < y) (pz : 0 < z) (ps : 0 ≤ s)
    (roots : l + f = 1 + y + z) (sep : l < f)
    (low : (2 * l - (1 + y + z)) * u = (y + z) * l - y)
    (high : (2 * f - (1 + y + z)) * v = (y + z) * f - y)
    (same : u = v) :
    x ^ 2 * (1 - s) * u < y * (x + z) := by
  have cr := (Transport.crossing roots sep low high).mp same
  rw [← same] at high
  have twice : 2*u = y+z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr sep.ne')
    linear_combination high - low
  have lt : u < y := by nlinarith [sq_pos_of_pos (add_pos py pz)]
  have hu : 0 < u := by linarith
  have bound : x^2*(1-s) ≤ x := by
    nlinarith [mul_nonneg (sq_nonneg x) ps]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound hu.le)
    (by nlinarith [mul_lt_mul_of_pos_left lt px, mul_pos py pz])

end
end LeanMetric.Symbolic
