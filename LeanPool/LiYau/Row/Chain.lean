/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Diagonal

/-! # Chaining a near-diagonal lower bound along geodesics -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t r B A : ℝ} {x y : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

variable {ε m a s : ℝ}

/-- The volume cost of shrinking a chaining ball by the relative scale ε. -/
def chainCost (c ε : ℝ) := c * (c * (ε / 4) ^ (-logb 2 c))

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] in
theorem chain_volume (hc : 1 ≤ c) (D : G.rowVolume R c)
    (hs : 0 < s) (j : s ≤ R) (he : 0 < ε) (k : ε ≤ 1) (x w : X)
    (u : dist x w ≤ s) :
    G.V x s ≤ chainCost c ε * G.V w (ε/4*s) := by
  have v := G.volume_move hc D hs j (x := x) (y := w) (n := 1) (by simpa)
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (G.measure_ball_lt_top w _).ne)
      (rev_vol3 G.μ hc D w hs j (by positivity : 0 < ε/4) (by linarith))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at e
  rw [pow_one] at v
  unfold chainCost
  rw [mul_assoc]
  exact v.trans (mul_le_mul_of_nonneg_left e (by linarith))

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
theorem lower_ball_step (hs : 0 < s) (ht : 0 < t) (x y w : X)
    (hm : 0 ≤ m)
    (v : a * G.V x (√s) ≤ m * G.V w r)
    (l : ∀ z ∈ ball w r, m ≤ G.V x (√s) * G.p s x z)
    (b : 0 ≤ B) (q : ∀ z ∈ ball w r, B ≤ G.V y (√s) * G.p t z y) :
    a * B ≤ G.V y (√s) * G.p (s+t) x y := by
  have i : Integrable (fun z => G.p s x z * G.p t z y) G.μ := by
    by_contra hn
    have e := G.semigroup _ hs _ ht x y
    rw [integral_undef hn] at e
    exact (G.pos _ (add_pos hs ht) x y).ne' e
  let V := G.V x (√s)
  let W := G.V y (√s)
  have d : 0 < V := G.V_pos x (sqrt_pos.mpr hs)
  have e : 0 < W := G.V_pos y (sqrt_pos.mpr hs)
  have z := setIntegral_mono_on (integrableOn_const (μ := G.μ) (C := m*B)
    (G.measure_ball_lt_top w r).ne) ((i.const_mul (V*W)).integrableOn) measurableSet_ball
    (fun z h => (mul_le_mul (l z h) (q z h) b (hm.trans (l z h))).trans_eq
      (mul_mul_mul_comm _ _ _ _))
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at z
  have f := z.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral i
    (ae_of_all _ fun z => mul_nonneg (G.pos _ hs x z).le (G.pos _ ht z y).le))
      (mul_nonneg d.le e.le))
  rw [← G.semigroup _ hs _ ht] at f
  change G.V w r * _ ≤ _ at f
  apply le_of_mul_le_mul_left _ d
  change V * (a*B) ≤ V * (W * G.p (s+t) x y)
  change a * V ≤ _ at v
  linarith [mul_le_mul_of_nonneg_right v b]

omit [SecondCountableTopology X] [ProperSpace X] in
theorem chain_lower (hc : 1 ≤ c) (D : G.rowVolume R c)
    (hs : 0 < s) (j : √s ≤ R) (he : 0 < ε) (k : ε ≤ 1)
    (hm : 0 < m) (ha : 0 < a) (l : a ≤ m) (v : a * chainCost c ε ≤ m)
    (q : ∀ x y, dist x y ≤ ε * √s → m ≤ G.V x (√s) * G.p s x y)
    (n : ℕ) (hn : 0 < n) (x y : X) (u : dist x y ≤ n * (ε / 2 * √s)) :
    a^n ≤ G.V y (√s) * G.p (n*s) x y := by
  have p := sqrt_pos.mpr hs
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp only [Nat.zero_add,Nat.cast_one,one_mul,pow_one] at u ⊢
      rw [G.symm s x y]
      exact l.trans (q y x (by rw [dist_comm]; nlinarith))
    have np : 0 < n := Nat.pos_of_ne_zero h
    have np' : (1:ℝ) ≤ n := by exact_mod_cast np
    push_cast at u ⊢
    obtain ⟨w,b,g⟩ := geo_step x y (3*ε / 4 * √s) (by positivity)
    have d := G.chain_volume hc D p j he k x w (b.trans (by nlinarith))
    have r : 0 < ε / 4 * √s := by positivity
    rw [pow_succ',add_mul,one_mul,add_comm]
    refine G.lower_ball_step (r := ε / 4 * √s) hs (by positivity) x y w hm.le ?_ ?_
      (pow_nonneg ha.le _) ?_
    · apply (mul_le_mul_of_nonneg_left d ha.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right v (G.V_pos w r).le
    · intro z hz
      rw [mem_ball,dist_comm] at hz
      exact q _ _ (by linarith [dist_triangle x w z])
    intro z hz
    rw [mem_ball] at hz
    apply ih np
    have e : ε / 4 * √s ≤ n*(ε/2*√s) := by
      nlinarith [mul_le_mul_of_nonneg_right np' (show 0 ≤ ε/2*√s by positivity)]
    rcases le_max_iff.mp g with f|f <;> linarith [dist_triangle z w y]

end ShortTimeKernel
end
end LiYau
