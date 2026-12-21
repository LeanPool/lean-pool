/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.RevSD
public import LeanPool.LiYau.PoincareA

/-! # Comparing inverse volumes at the space and time scales of one heat step -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t s M : ℝ} {x y : X} {n : ℕ}

/-- Volume doubling up to a prescribed radius, with a fixed doubling constant. -/
def rowVolume (R c : ℝ) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
    G.μ (ball x (2*r)) ≤ ENNReal.ofReal c * G.μ (ball x r)

/-- The inverse volume at the diffusion scale, regularized by a positive offset. -/
def rowWeight (δ t : ℝ) (x : X) := δ + (G.V x (√t))⁻¹

omit [OpensMeasurableSpace X] in
theorem rowWeight_lower (δ t : ℝ) (x : X) : δ ≤ G.rowWeight δ t x :=
  le_add_of_nonneg_right (inv_nonneg.mpr ENNReal.toReal_nonneg)

omit [OpensMeasurableSpace X] in
theorem volume_double (hc : 1 ≤ c) (D : G.rowVolume R c) (hs : 0 < s) (j : s ≤ R) (x : X) :
    G.V x (2*s) ≤ c * G.V x s := by
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (G.measure_ball_lt_top x s).ne) (D x s hs j)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith : 0 ≤ c)] at q
  exact q

omit [OpensMeasurableSpace X] in
theorem volume_move [GeodesicSpace X] (hc : 1 ≤ c) (D : G.rowVolume R c)
    (hs : 0 < s) (j : s ≤ R) (i : dist x y ≤ n * s) : G.V x s ≤ c^n * G.V y s := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at i
    simp [dist_eq_zero.mp (le_antisymm i dist_nonneg)]
  | succ n ih =>
    obtain ⟨z,hz,hy⟩ := geo_step x y s hs.le
    have k : ball x s ⊆ ball z (2*s) := by
      intro w hw
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w x z]
    have a : G.V x s ≤ G.V z (2*s) :=
      ENNReal.toReal_mono (G.measure_ball_lt_top z _).ne (measure_mono k)
    have b : dist z y ≤ n*s := by
      push_cast at i
      exact hy.trans (max_le (by linarith) (by positivity))
    rw [pow_succ',mul_assoc]
    exact (a.trans (G.volume_double hc D hs j z)).trans
      (mul_le_mul_of_nonneg_left (ih b) (by linarith))

omit [OpensMeasurableSpace X] in
theorem rowWeight_move [GeodesicSpace X] {δ : ℝ} (hδ : 0 ≤ δ) (hc : 1 ≤ c) (D : G.rowVolume R c)
    (ht : 0 < t) (j : √t ≤ R) (i : dist y x ≤ ((n : ℝ) + 1) * √t) :
    G.rowWeight δ t y ≤ c^(n+2) * G.rowWeight δ (2*t) x := by
  have p := sqrt_pos.mpr ht
  have q : G.V x (√(2*t)) ≤ G.V x (2*√t) := by
    apply ENNReal.toReal_mono (G.measure_ball_lt_top x _).ne
    apply measure_mono
    apply ball_subset_ball
    nlinarith [sq_sqrt ht.le,sq_sqrt (show 0 ≤ 2*t by positivity),sqrt_nonneg (2*t)]
  have k := G.volume_move (n := n+1) hc D p j (x := x) (y := y) (by
    rw [dist_comm,Nat.cast_add,Nat.cast_one]; exact i)
  have a : G.V x (√(2*t)) ≤ c^(n+2) * G.V y (√t) := by
    rw [show n+2 = (n+1)+1 by rfl,pow_succ',mul_assoc]
    exact (q.trans (G.volume_double hc D p j x)).trans
      (mul_le_mul_of_nonneg_left k (by linarith))
  unfold rowWeight
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left hδ (one_le_pow₀ hc)) ?_
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (G.V_pos _ p)
    (G.V_pos _ (sqrt_pos.mpr (by positivity))),one_mul]
  exact a

omit [OpensMeasurableSpace X] in
theorem rowWeight_dyadic {δ : ℝ} (hδ : 0 ≤ δ) (hc : 1 ≤ c)
  (D : G.rowVolume R c)
    (ht : 0 < t) (j : √t ≤ R) (k : ℕ) (x : X) :
    (G.V x (√t/2^k))⁻¹ ≤ c^(k+1) * G.rowWeight δ (2*t) x := by
  have p := sqrt_pos.mpr ht
  have a : G.V x (√t) ≤ c^k * G.V x (√t/2^k) := by
    have q := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (G.measure_ball_lt_top x _).ne) (vol_dyadic G.μ D x p j k)
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by linarith : 0 ≤ c)] at q
    exact q
  have q : G.V x (√(2*t)) ≤ G.V x (2*√t) := by
    apply ENNReal.toReal_mono (G.measure_ball_lt_top x _).ne
    apply measure_mono
    apply ball_subset_ball
    nlinarith [sq_sqrt ht.le,sq_sqrt (show 0 ≤ 2*t by positivity),sqrt_nonneg (2*t)]
  have cp : 0 ≤ c := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ)
    (pow_nonneg cp (k+1)))
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (G.V_pos _ (by positivity))
    (G.V_pos _ (sqrt_pos.mpr (by positivity))),one_mul,pow_succ',mul_assoc]
  exact (q.trans (G.volume_double hc D p j x)).trans (mul_le_mul_of_nonneg_left a cp)

end ShortTimeKernel
end
end LiYau
