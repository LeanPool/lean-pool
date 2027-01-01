/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Chain

/-! # Gaussian lower estimate at all distances and times by subdivision -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t r B A : ℝ} {x y : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

variable {ε m a : ℝ}

omit [SecondCountableTopology X] [ProperSpace X] in
theorem lower_global (hc : 1 ≤ c) (D : G.rowVolume R c) (hR : 0 < R)
    (he : 0 < ε) (k : ε ≤ 1) (hm : 0 < m)
    (ha : 0 < a) (ha1 : a ≤ 1) (l : a ≤ m) (v : a * chainCost c ε ≤ m)
    (q : ∀ s > 0, s ≤ R ^ 2 → ∀ x y, dist x y ≤ ε * √s → m ≤ G.V x (√s) * G.p s x y)
    (ht : 0 < t) (x y : X) :
    exp (log a * (1 + t/R ^ 2 + dist x y^2/((ε/2)^2*t))) ≤ G.V x (√t) * G.p t x y := by
  let u := dist x y^2/((ε/2)^2*t)
  let n := ⌊t/R ^ 2 + u⌋₊+1
  have b : 0 ≤ u := by unfold u; positivity
  have p : 0 < n := Nat.succ_pos _
  have g : (1:ℝ) ≤ n := by exact_mod_cast p
  have np : 0 < (n:ℝ) := by positivity
  have e : t/R ^ 2 + u < n := by simpa [n] using Nat.lt_floor_add_one (t/R ^ 2 + u)
  have f : (n:ℝ) ≤ 1 + t/R ^ 2 + u := by
    unfold n
    push_cast
    linarith [Nat.floor_le (show 0 ≤ t/R ^ 2+u by positivity)]
  let s := t/(n:ℝ)
  have i : 0 < s := div_pos ht np
  have j : s ≤ R ^ 2 := by
    rw [show s = t/(n:ℝ) from rfl,div_le_iff₀ np,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (by linarith)
  have z : dist y x ≤ n * (ε/2 * √s) := by
    rw [dist_comm]
    apply le_of_sq_le_sq _ (by positivity)
    have h := (div_le_iff₀ (by positivity : 0 < (ε/2)^2*t)).mp
      (show u ≤ (n:ℝ) by linarith [show 0 ≤ t/R ^ 2 by positivity])
    apply h.trans_eq
    rw [mul_pow,mul_pow,sq_sqrt i.le]
    unfold s
    field_simp
  have r := G.chain_lower hc D i ((sqrt_le_sqrt j).trans_eq (sqrt_sq hR.le))
    he k hm ha l v (q _ i j) n p y x z
  rw [show n*s=t from mul_div_cancel₀ _ np.ne',G.symm t y x] at r
  have h : G.V x (√s) ≤ G.V x (√t) := ENNReal.toReal_mono (G.measure_ball_lt_top _ _).ne
    (measure_mono (ball_subset_ball (sqrt_le_sqrt (div_le_self ht.le g))))
  refine le_trans ?_ (r.trans (mul_le_mul_of_nonneg_right h (G.pos _ ht x y).le))
  rw [← exp_log ha,← exp_natCast_mul,log_exp,exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonpos_right f (log_nonpos ha.le ha1)

/-- The lower-bound factor per step after normalizing by the chaining volume cost. -/
def chainBase (c ε m : ℝ) := min 1 (min m (m / chainCost c ε))

theorem chainBase_spec (hc : 1 ≤ c) (he : 0 < ε) (hm : 0 < m) :
    0 < chainBase c ε m ∧ chainBase c ε m ≤ 1 ∧ chainBase c ε m ≤ m ∧
      chainBase c ε m * chainCost c ε ≤ m := by
  have w : 0 < chainCost c ε := by unfold chainCost; positivity
  unfold chainBase
  exact ⟨by positivity,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (le_div_iff₀ w).mp ((min_le_right _ _).trans (min_le_right _ _))⟩

end ShortTimeKernel
end
end LiYau
