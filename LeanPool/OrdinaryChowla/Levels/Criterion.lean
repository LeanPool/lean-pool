/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Constants
public import LeanPool.OrdinaryChowla.Levels.Walk
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

/-! # Applying the finite walk with the estimates of §§A.17–A.18

The final criterion takes the local raising error in the form exp(-z/2)
and the upper-end estimate in the form C exp(-√R). It proves the initial
bound uniformly over the choice of the test. It does not require a bound
at any intermediate level or assume that a move raises the score.
-/

@[expose] public section
noncomputable section

/-! ## Explicit numerical parameters for §A.18

Use the reciprocal t = 1/δ. Then z = t^100, the walk has exactly ⌈t^5⌉
moves, and both its cost and the subsequent descent fit in exp(t^50).
All estimates are finite, with an explicit sufficient threshold on t.
-/

section

namespace Chowla.Levels

/-- The schedule of §A.18 in terms of t = 1/δ. -/
def schedule (J : ℕ) (t : ℝ) : Params where
  J := J
  N := ⌈t ^ 5⌉₊
  δ := 1 / t
  ξ := (1 / t) ^ 10
  ε := Real.exp (-(t ^ 100 / 4))
  K := Real.exp (t ^ 50)

/-- Explicit size condition sufficient for the walk. -/
structure Large (J : ℕ) (t : ℝ) : Prop where
  depth : 2 ≤ J
  big : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ t

namespace Large

variable {J : ℕ} {t : ℝ} (h : Large J t)
include h

theorem depth_real : 2 ≤ (J : ℝ) := by exact_mod_cast h.depth

theorem depth_one : 1 ≤ (J : ℝ) := by linarith [h.depth_real]

theorem depth_pos : 0 < (J : ℝ) := by linarith [h.depth_real]

theorem depth_bound : 100000 * (J : ℝ) ≤ t := by
  have h₃ : (J : ℝ) ≤ (J : ℝ) ^ 3 := le_self_pow₀ h.depth_one (by decide)
  have h₄ : 1 ≤ 100000 * (J : ℝ) ^ 3 := by linarith [h.depth_one]
  exact le_trans (by linarith : 100000 * (J : ℝ) ≤ 100000 * (J : ℝ) ^ 3)
    ((le_self_pow₀ h₄ (by decide : 2 ≠ (0 : ℕ))).trans h.big)

theorem t_bound : 200 ≤ t := by linarith [h.depth_real, h.depth_bound]
theorem t_one : 1 ≤ t := by linarith [h.t_bound]
theorem t_pos : 0 < t := by linarith [h.t_bound]

theorem n_le : ((schedule J t).N : ℝ) ≤ 2 * t ^ 5 := by
  have h₁ : 1 ≤ t ^ 5 := one_le_pow₀ h.t_one
  change (⌈t ^ 5⌉₊ : ℝ) ≤ _
  linarith [(Nat.ceil_lt_add_one (show 0 ≤ t ^ 5 by linarith))]

theorem small_error : (schedule J t).ε ≤ (schedule J t).θ * (schedule J t).q / 100 := by
  have ht := h.t_pos
  have hJ := h.depth_pos
  have h₁ : 1600 * (J : ℝ) * t ^ 2 ≤ t ^ 3 := by
    rw [pow_succ' t 2]
    exact mul_le_mul_of_nonneg_right (by linarith [h.depth_bound]) (sq_nonneg _)
  have h₂ : 400 * (J : ℝ) * t ^ 2 ≤ Real.exp (t ^ 100 / 4) := by
    linarith only [h₁, pow_le_pow_right₀ h.t_one (by decide : 3 ≤ 100),
      Real.add_one_le_exp (t ^ 100 / 4)]
  change Real.exp (-(t ^ 100 / 4)) ≤ 1 / (4 * (J : ℝ)) * (1 / t) ^ 2 / 100
  rw [Real.exp_neg, ← one_div]
  calc
    _ ≤ 1 / (400 * (J : ℝ) * t ^ 2) := one_div_le_one_div_of_le (by positivity) h₂
    _ = _ := by field_simp; ring

theorem width_walk : 3 * ((schedule J t).N : ℝ) * (schedule J t).ξ ≤ 1 / 2 := by
  have ht := h.t_pos
  have ht₅ : 12 ≤ t ^ 5 := by
    linarith [h.t_bound, le_self_pow₀ h.t_one (by decide : 5 ≠ (0 : ℕ))]
  change _ * (1 / t) ^ 10 ≤ _
  calc
    _ ≤ 3 * (2 * t ^ 5) * (1 / t) ^ 10 := by gcongr; exact h.n_le
    _ = 6 / t ^ 5 := by field_simp; ring
    _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith

theorem width_descent : (J : ℝ) * (schedule J t).ξ ≤ 1 / 2 := by
  have ht := h.t_pos
  change (J : ℝ) * (1 / t) ^ 10 ≤ _
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith [le_self_pow₀ h.t_one (by decide : 10 ≠ (0 : ℕ)), h.depth_bound, h.depth_one]

omit h in
private theorem pow_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) _

theorem factor_eq : (schedule J t).factor = 20 * t ^ 2 := by
  have := h.t_pos
  change 20 / (1 / t) ^ 2 = _
  field_simp

theorem cost_walk :
    (schedule J t).cost (schedule J t).N ≤ Real.exp (t ^ 50 / 2) := by
  have ht := h.t_pos
  rw [Params.cost, h.factor_eq]
  refine le_trans (pow_le_exp_mul (by positivity) _) (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ 2 * t ^ 5 * (20 * t ^ 2) := mul_le_mul_of_nonneg_right h.n_le (by positivity)
    _ = 80 * t ^ 7 / 2 := by ring
    _ ≤ t * t ^ 7 / 2 := by
      have h₁ : 80 ≤ t := by linarith [h.t_bound]
      gcongr
    _ = t ^ 8 / 2 := by ring
    _ ≤ t ^ 50 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ h.t_one (by decide)) (by norm_num)

theorem cost_descent : (3 : ℝ) ^ J ≤ Real.exp (t ^ 50 / 2) := by
  refine le_trans (pow_le_exp_mul (by norm_num) J) (Real.exp_le_exp.mpr ?_)
  linarith [le_self_pow₀ h.t_one (by decide : 50 ≠ (0 : ℕ)), h.depth_bound, h.depth_one]

theorem total_cost : (schedule J t).cost (schedule J t).N * (3 : ℝ) ^ J ≤
    (schedule J t).K := by
  calc
    _ ≤ Real.exp (t ^ 50 / 2) * Real.exp (t ^ 50 / 2) :=
      mul_le_mul h.cost_walk h.cost_descent (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_halves]; rfl

theorem gain_eq : (schedule J t).g = 1 / (1600 * (J : ℝ) ^ 2 * t ^ 4) := by
  have := h.t_pos
  have := h.depth_pos
  change (1 / (4 * (J : ℝ))) ^ 2 * ((1 / t) ^ 2) ^ 2 / 100 = _
  field_simp
  ring

theorem gain_pos : 0 < (schedule J t).g := by
  have := h.t_pos
  have := h.depth_pos
  rw [h.gain_eq]
  positivity

theorem gain_le : (schedule J t).g ≤ 1 := by
  rw [h.gain_eq]
  have h₁ : 1 ≤ (J : ℝ) ^ 2 := one_le_pow₀ h.depth_one
  have h₂ : 1 ≤ t ^ 4 := one_le_pow₀ h.t_one
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (show 1 ≤ 1600 * (J : ℝ) ^ 2 * t ^ 4 by
      simpa only [one_mul] using mul_le_mul
        (show 1 ≤ 1600 * (J : ℝ) ^ 2 by linarith) h₂ zero_le_one
        (by positivity)) |>.trans (le_of_eq (one_div_one))

omit h in
private theorem exp_half_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have ha := Real.add_one_le_exp (-(x / 2))
  rw [Real.exp_neg] at ha
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + x by linarith)
  have hc : 1 ≤ (1 + x) * (Real.exp (x / 2))⁻¹ := by nlinarith
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at hc
  exact hc

/-- The exponential growth in the reciprocal of δ. -/
theorem power_lower :
    Real.exp (t / (3200 * (J : ℝ) ^ 2)) ≤ (1 + (schedule J t).g) ^ (schedule J t).N := by
  have ht := h.t_pos
  have hJ := h.depth_pos
  let p := schedule J t
  have hn : t ^ 5 ≤ (p.N : ℝ) := Nat.le_ceil _
  have hg : 0 < p.g := h.gain_pos
  calc
    _ = Real.exp (t ^ 5 * (p.g / 2)) := by
      congr 1
      dsimp only [p]
      rw [h.gain_eq]
      field_simp
      ring
    _ ≤ Real.exp ((p.N : ℝ) * (p.g / 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by positivity))
    _ ≤ (1 + p.g) ^ p.N := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_half_le hg.le h.gain_le) _

theorem exponent_gap :
    20 + (J : ℝ) * (2 + 4 * Real.sqrt t) < t / (3200 * (J : ℝ) ^ 2) := by
  have hJ := h.depth_pos
  have hs : 100000 * (J : ℝ) ^ 3 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le h.big
  have h₃ := le_self_pow₀ h.depth_one (by decide : 3 ≠ (0 : ℕ))
  have hs₁ : 1 ≤ Real.sqrt t := by linarith [h.depth_one]
  have hj₁ : (J : ℝ) ≤ (J : ℝ) * Real.sqrt t :=
    le_mul_of_one_le_right hJ.le hs₁
  have hs₂ : 83200 * (J : ℝ) ^ 3 < Real.sqrt t := by linarith
  calc
    _ ≤ 26 * (J : ℝ) * Real.sqrt t := by linarith [h.depth_one]
    _ < _ := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [mul_lt_mul_of_pos_right hs₂ (show 0 < Real.sqrt t by linarith),
        Real.sq_sqrt h.t_pos.le]

theorem power_upper :
    20 * (2 / (schedule J t).q) ^ J < Real.exp (t / (3200 * (J : ℝ) ^ 2)) := by
  have ht := h.t_pos
  have hs : Real.sqrt t ≤ Real.exp (Real.sqrt t) := by
    linarith [Real.add_one_le_exp (Real.sqrt t)]
  have hs₄ : t ^ 2 ≤ Real.exp (4 * Real.sqrt t) := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 4
    rw [← Real.exp_natCast_mul, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt ht.le] at hh
    norm_num at hh
    exact hh
  have hrat : 2 / (schedule J t).q ≤ Real.exp (2 + 4 * Real.sqrt t) := by
    rw [Real.exp_add]
    have hq : 2 / (schedule J t).q = 2 * t ^ 2 := by
      change 2 / (1 / t) ^ 2 = _
      field_simp
    rw [hq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 2]) hs₄ (sq_nonneg _) (Real.exp_pos _).le
  have hqpos : 0 ≤ 2 / (schedule J t).q := by
    change 0 ≤ 2 / (1 / t) ^ 2
    positivity
  calc
    _ ≤ Real.exp 20 * Real.exp (2 + 4 * Real.sqrt t) ^ J :=
      mul_le_mul (by linarith [Real.add_one_le_exp 20]) (pow_le_pow_left₀ hqpos hrat J)
        (pow_nonneg hqpos _) (Real.exp_pos _).le
    _ = Real.exp (20 + (J : ℝ) * (2 + 4 * Real.sqrt t)) := by
      rw [Real.exp_add 20, Real.exp_natCast_mul]
    _ < _ := Real.exp_lt_exp.mpr h.exponent_gap

theorem amplification :
    20 * (2 / (schedule J t).q) ^ J < (1 + (schedule J t).g) ^ (schedule J t).N :=
  h.power_upper.trans_le h.power_lower

theorem regular : Regular (schedule J t) where
  depth := h.depth
  delta_pos := one_div_pos.mpr h.t_pos
  delta_small := one_div_le_one_div_of_le (by norm_num) h.t_bound
  eps_nonneg := (Real.exp_pos _).le
  eps_small := h.small_error
  xi_nonneg := pow_nonneg (one_div_pos.mpr h.t_pos).le _
  walk_width := h.width_walk
  descent_width := h.width_descent
  total_cost := h.total_cost
  amplification := h.amplification

end Large
end Chowla.Levels

end

namespace Chowla.Levels

namespace Large

variable {J : ℕ} {t : ℝ} (h : Large J t)
include h

theorem sqrt_height : Real.sqrt (t ^ 100) = t ^ 50 := by
  rw [show (100 : ℕ) = 50 * 2 by decide, pow_mul, Real.sqrt_sq (pow_nonneg h.t_pos.le _)]

/-- The terminal exponential saving absorbs the implied constant and
the inverse of the smallest possible score divisor. -/
theorem terminal_le {R C : ℝ} (hR : t ^ 100 ≤ R) (hC : C ≤ t) :
    C * Real.exp (-Real.sqrt R) ≤ 10 * ((schedule J t).q / 2) ^ J := by
  have ht := h.t_pos
  have hq := h.regular.q_pos
  have hj := h.depth_pos
  have h₁ : 2 * t ≤ Real.sqrt R := by
    calc
      _ ≤ t ^ 2 := by nlinarith [h.t_bound]
      _ ≤ t ^ 50 := pow_le_pow_right₀ h.t_one (by decide)
      _ = _ := h.sqrt_height.symm
      _ ≤ _ := Real.sqrt_le_sqrt hR
  have h₂ : t / (3200 * (J : ℝ) ^ 2) ≤ t := by
    apply div_le_self ht.le
    linarith [one_le_pow₀ h.depth_one (n := 2)]
  have h₃ : (2 / (schedule J t).q) ^ J ≤ Real.exp t := by
    have hh := h.power_upper.trans_le (Real.exp_le_exp.mpr h₂)
    linarith [show 0 ≤ (2 / (schedule J t).q) ^ J by positivity]
  calc
    _ ≤ Real.exp t * Real.exp (-Real.sqrt R) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
    _ ≤ Real.exp (-t) := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    _ ≤ ((schedule J t).q / 2) ^ J := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      calc
        1 = ((schedule J t).q / 2) ^ J * (2 / (schedule J t).q) ^ J := by
          rw [← mul_pow, div_mul_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), div_self hq.ne', one_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

end Large

namespace System

variable {T : Type*} [SMul ℝ T] [Sub T] (M : System T)

/-- The local hypotheses in the notation of the manuscript. In the complex
setting the absolute error of the real part in the second summand is
bounded by the absolute error of the full pairing. -/
structure Estimates (J : ℕ) (δ z R C : ℝ) : Prop extends M.Rules (δ ^ 10) where
  raise {j : ℕ} {r k : ℝ} {a : T} :
    1 ≤ j → j < J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test j r k a →
    ∃ c : T, M.test (j + 1) (r + 2 * δ ^ 10) (2 * k) c ∧
      |M.size c ^ 2 - M.size (M.U a) ^ 2| +
      |M.cross a (M.U c) - M.size (M.U a) ^ 2| +
      max 0 (M.size (M.U c) ^ 2 - M.size (M.U a) ^ 2) ≤ Real.exp (-z / 2)
  low {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test 0 r k a →
    M.pair 0 a ≤ 10 * M.size a
  terminal {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test J r k a →
    M.size a ≤ 1 → M.pair J a ≤ C * Real.exp (-Real.sqrt R)

namespace Estimates

variable {M : System T} {J : ℕ} {δ z R C : ℝ}

/-- Translate the analytic estimates to the exact scales of the walk. -/
theorem inputs (H : M.Estimates J δ z R C) (h : Large J (1 / δ))
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ) :
    M.Inputs (schedule J (1 / δ)) := by
  let p := schedule J (1 / δ)
  have hw : p.ξ = δ ^ 10 := by simp [p, schedule]
  have hk : p.K = Real.exp (Real.sqrt z) := by rw [hz, h.sqrt_height]; rfl
  have he : Real.exp (-z / 2) = p.ε ^ 2 := by
    change Real.exp (-z / 2) = Real.exp (-((1 / δ) ^ 100 / 4)) ^ 2
    rw [← Real.exp_natCast_mul, hz]
    congr 1
    push_cast
    ring
  refine { toRules := ?_, raise := ?_, low := ?_, terminal := ?_ }
  · change M.Rules p.ξ
    rw [hw]
    exact H.toRules
  · intro j r k a hj hj' hr hr' hk₀ hk' ha
    obtain ⟨c, hc, e⟩ := H.raise hj hj' hr hr' hk₀ (hk'.trans_eq hk) ha
    refine ⟨c, ?_, RaiseBound.of_sum (e.trans_eq he)⟩
    change M.test (j + 1) (r + 2 * p.ξ) (2 * k) c
    rw [hw]
    exact hc
  · intro r k a hr hr' hk₀ hk' ha
    exact H.low hr hr' hk₀ (hk'.trans_eq hk) ha
  · intro r k a hr hr' hk₀ hk' ha hu
    exact (H.terminal hr hr' hk₀ (hk'.trans_eq hk) ha hu).trans
      (h.terminal_le (hz.symm.le.trans hR) hC)

/-- The normalized starting test of §A.18 cannot attain δ/8. -/
theorem normalized (H : M.Estimates J δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1) :
    M.pair 1 a < δ / 8 := by
  have h : Large J (1 / δ) := ⟨hJ, hδ⟩
  simpa only [schedule, one_div, inv_inv] using
    (H.inputs h hz hR hC).normalized h.regular ha hu

/-- Finite form of the contradiction at level one, before dividing D by four. -/
theorem initial (H : M.Estimates J δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : T} (hd : M.test 1 2 1 d) (hu : M.size d ≤ 4) :
    M.pair 1 d < δ / 2 := by
  have h : Large J (1 / δ) := ⟨hJ, hδ⟩
  simpa only [schedule, one_div, inv_inv] using
    (H.inputs h hz hR hC).initial h.regular hd hu

end Estimates
end System
end Chowla.Levels
