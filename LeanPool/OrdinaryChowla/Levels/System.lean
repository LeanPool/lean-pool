/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Constants

/-! # Abstract harmonic tests for the finite walk

A test can be a complex-valued sequence. Only its real pairings and
squared-norm identity are needed. No Hilbert structure on the ambient
type of all functions is required. In particular the identities that
involve sums have hypotheses of admissibility (hence finite support in
the sequence application).
-/

@[expose] public section
noncomputable section

/-! ## Scalar estimates for one move

The inputs in RaiseBound are one-sided consequences of the three estimates
in Lemma A.5. The norm bound for lowering is derived from them, including
its error constant.
-/

section

namespace Chowla.Levels

/-- Here v is the norm after lowering, c the norm of the raised test,
r the real part of its lowered pairing against the original test,
and b the norm after raising and lowering. -/
structure RaiseBound (ε v c r b : ℝ) : Prop where
  top : c ^ 2 ≤ v ^ 2 + ε ^ 2
  cross : v ^ 2 - ε ^ 2 ≤ r
  back : b ^ 2 ≤ v ^ 2 + ε ^ 2

namespace RaiseBound

variable {ε v c r b a : ℝ}

/-- A direct conversion from the sum-of-errors form of Lemma A.5. -/
theorem of_sum (err : |c ^ 2 - v ^ 2| + |r - v ^ 2| + max 0 (b ^ 2 - v ^ 2) ≤ ε ^ 2) :
    RaiseBound ε v c r b := by
  have hc := abs_nonneg (c ^ 2 - v ^ 2)
  have hr := abs_nonneg (r - v ^ 2)
  have hb : 0 ≤ max 0 (b ^ 2 - v ^ 2) := le_max_left _ _
  constructor
  · linarith [le_abs_self (c ^ 2 - v ^ 2)]
  · linarith [neg_le_abs (r - v ^ 2)]
  · linarith [le_max_right (0 : ℝ) (b ^ 2 - v ^ 2)]

theorem raised_le (e : RaiseBound ε v c r b) (hv : 0 ≤ v) (he : 0 ≤ ε) :
    c ≤ v + ε := by
  by_contra! h
  nlinarith only [e.top, mul_nonneg hv he,
    mul_pos (sub_pos.mpr h) (show 0 < c + (v + ε) by linarith)]

/-- Test the square of the difference with the lowered raised word. -/
theorem lowered_le (e : RaiseBound ε v c r b) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hd : 0 ≤ a ^ 2 - 2 * r + b ^ 2) : v ≤ a + 2 * ε := by
  have hv : v ^ 2 ≤ a ^ 2 + 3 * ε ^ 2 := by linarith [e.cross, e.back]
  by_contra! h
  nlinarith only [hv, mul_nonneg ha he, sq_nonneg ε,
    mul_pos (sub_pos.mpr h) (show 0 < v + (a + 2 * ε) by linarith)]

end RaiseBound

namespace Params

/-- The denominator in the move that keeps the level unchanged. -/
def divisor (p : Params) (v : ℝ) : ℝ := 1 - p.θ * (1 - p.θ) * v ^ 2

end Params

namespace Regular

variable {p : Params} (h : Regular p)
include h

theorem down_cost {j : ℕ} (hj : j ≤ p.J) :
    (1 + p.g) / p.ratio j * 3 ≤ p.factor := by
  rw [div_mul_eq_mul_div, Params.factor, div_le_div_iff₀ (h.ratio_pos hj) h.q_pos]
  linarith [h.ratio_lower hj, mul_le_mul_of_nonneg_right h.g_le h.q_pos.le, h.q_pos]

theorem large_of_not_down {j : ℕ} (hj : j ≤ p.J) {v : ℝ} (hv : 0 ≤ v)
    (fail : p.ratio j / (1 + p.g) < v) : p.q / 3 < v := by
  rw [div_lt_iff₀ (by linarith [h.g_pos])] at fail
  linarith [h.ratio_lower hj, mul_le_mul_of_nonneg_right h.g_le hv]

theorem up_cost {v : ℝ} (hlarge : p.q / 3 < v) :
    (1 / (v + p.ε)) * 2 ≤ p.factor := by
  have hpos : 0 < v + p.ε := by linarith [h.eps_nonneg, h.q_pos]
  rw [div_mul_eq_mul_div, Params.factor, div_le_div_iff₀ hpos h.q_pos]
  linarith [h.eps_nonneg, h.q_pos]

theorem divisor_ge {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) :
    1 / 2 ≤ p.divisor v := by
  have hv2 : v ^ 2 ≤ 4 := by nlinarith
  have ht : p.θ * (1 - p.θ) ≤ 1 / 8 := by nlinarith [h.theta_le]
  unfold Params.divisor
  linarith [mul_le_mul ht hv2 (sq_nonneg v) (by norm_num : (0 : ℝ) ≤ 1 / 8)]

theorem divisor_le (v : ℝ) : p.divisor v ≤ 1 := by
  have ht : 0 ≤ 1 - p.θ := by linarith [h.theta_le]
  exact sub_le_self _ (mul_nonneg (mul_nonneg h.theta_pos.le ht) (sq_nonneg v))

theorem stay_cost {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) :
    (1 / p.divisor v) * (1 + 6 * p.θ) ≤ p.factor := by
  have hD := h.divisor_ge hv hv'
  apply le_trans _ h.factor_ge
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < p.divisor v)]
  linarith [h.theta_le]

/-- The margin when the downward step is unavailable. -/
theorem eps_large {v : ℝ} (hlarge : p.q / 3 < v) :
    p.ε ≤ 3 * p.θ * v / 100 := by
  linarith [h.eps_small, mul_lt_mul_of_pos_left hlarge h.theta_pos]

/-- If neither normalized adjacent move works, this is the coefficient
on the correlation of the lowered raised test. -/
theorem adjacent_bound {j : ℕ} {v : ℝ} (hlarge : p.q / 3 < v)
    (fail : p.ratio j / (1 + p.g) < v) :
    (1 + p.g) * p.ratio (j + 1) * (v + p.ε) ≤
      (1 - 3 * p.θ / 2) * v ^ 2 := by
  have hv : 0 < v := by linarith [h.q_pos]
  have he := h.eps_nonneg
  have ht := h.theta_pos
  have hg := h.g_pos
  have hd : 0 ≤ 1 - 2 * p.θ := by linarith [h.theta_le]
  rw [div_lt_iff₀ (by linarith : 0 < 1 + p.g)] at fail
  have hm : (1 + p.g) * (v + p.ε) ≤ (1 + p.θ / 10) * v := by
    linarith [mul_le_mul_of_nonneg_right h.g_le he,
      mul_le_mul_of_nonneg_right h.g_small hv.le, h.eps_large hlarge]
  have hn : (1 + p.g) * (1 + p.θ / 10) ≤ 1 + p.θ / 2 := by
    linarith [mul_le_mul_of_nonneg_right h.g_le ht.le, h.g_small]
  have hb : (1 - 2 * p.θ) * (1 + p.θ / 2) ≤ 1 - 3 * p.θ / 2 := by
    nlinarith [sq_nonneg p.θ]
  rw [Params.ratio_succ]
  calc
    _ ≤ (1 + p.g) * ((1 - 2 * p.θ) * (v * (1 + p.g))) * (v + p.ε) := by
      gcongr
    _ = (1 - 2 * p.θ) * v * (1 + p.g) * ((1 + p.g) * (v + p.ε)) := by ring
    _ ≤ (1 - 2 * p.θ) * v * (1 + p.g) * ((1 + p.θ / 10) * v) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (1 - 2 * p.θ) * ((1 + p.g) * (1 + p.θ / 10)) * v ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hn hd).trans hb) (sq_nonneg _)

/-- The norm after subtracting θ times the correction fits the new denominator. -/
theorem stay_square {a v c r b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hlarge : p.q / 3 < v) (e : RaiseBound p.ε v c r b) :
    a ^ 2 - 2 * p.θ * r + p.θ ^ 2 * b ^ 2 ≤ p.divisor v ^ 2 := by
  have ht := h.theta_pos
  have hv : 0 < v := by linarith [h.q_pos]
  have he : p.ε ≤ p.θ * v := by linarith [h.eps_large hlarge, mul_pos ht hv]
  have hsq : p.ε ^ 2 ≤ p.θ ^ 2 * v ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ h.eps_nonneg he _
  have hcoef : 2 * p.θ + p.θ ^ 2 ≤ 1 := by nlinarith [h.theta_le]
  have herr : (2 * p.θ + p.θ ^ 2) * p.ε ^ 2 ≤ p.θ ^ 2 * v ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hcoef).trans hsq
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha ha'
  have hl := mul_le_mul_of_nonneg_left e.cross ht.le
  have hu := mul_le_mul_of_nonneg_left e.back (sq_nonneg p.θ)
  calc
    _ ≤ 1 - 2 * p.θ * (1 - p.θ) * v ^ 2 := by linarith only [ha2, hl, hu, herr]
    _ ≤ p.divisor v ^ 2 := by
      unfold Params.divisor
      linarith only [sq_nonneg (p.θ * (1 - p.θ) * v ^ 2)]

/-- Normalization of the same-level correction increases the score by 1+g. -/
theorem stay_gain {v : ℝ} (hlarge : p.q / 3 < v) :
    (1 + p.g) * p.divisor v ≤ 1 - p.θ * ((1 - 3 * p.θ / 2) * v ^ 2) := by
  have hv : 0 < v := by linarith [h.q_pos]
  have hv2 : p.q ^ 2 ≤ 9 * v ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 3 * v - p.q by linarith) (show 0 ≤ 3 * v + p.q by
      linarith [h.q_pos])]
  have hg : p.g ≤ p.θ ^ 2 * v ^ 2 / 2 := by
    unfold Params.g
    linarith [mul_le_mul_of_nonneg_left hv2 (sq_nonneg p.θ),
      mul_nonneg (sq_nonneg p.θ) (sq_nonneg v)]
  have h₁ : p.g * p.divisor v ≤ p.g := mul_le_of_le_one_right h.g_pos.le (h.divisor_le _)
  rw [add_mul, one_mul]
  apply le_trans (add_le_add_right h₁ _)
  unfold Params.divisor
  linarith only [hg]

end Regular
end Chowla.Levels

end

namespace Chowla.Levels

/-- The predicate test j r k A records support radius r and upper cost k
at level j. Level zero can ignore cost. The predicate itself places no
upper limit on the two budgets. Budget limits enter only the estimates. -/
structure System (T : Type*) where
  /-- Admissible tests at a given level, radius and cost. -/
  test : ℕ → ℝ → ℝ → T → Prop
  /-- Operator taking a test to the next comparison. -/
  U : T → T
  /-- Size functional on the test space. -/
  size : T → ℝ
  /-- Real cross term for comparing two tests. -/
  cross : T → T → ℝ
  /-- Unnormalized real pairing of a test at a given level. -/
  pair : ℕ → T → ℝ

namespace System

variable {T : Type*} (M : System T)

/-- The normalized real pairing, in the notation of §A.18. -/
def score (p : Params) (j : ℕ) (a : T) : ℝ := M.pair j a / p.D j

/-- A state after n moves. Store the score inequality after clearing the denominator. -/
structure State (p : Params) (n j : ℕ) (a : T) : Prop where
  level : j ≤ p.J
  legal : M.test j (p.radius n) (p.cost n) a
  unit : M.size a ≤ 1
  value : p.target n * p.D j ≤ M.pair j a

theorem State.score_ge {M : System T} {p : Params} {n j : ℕ} {a : T}
    (s : M.State p n j a) (h : Regular p) : p.target n ≤ M.score p j a :=
  (le_div_iff₀ (h.D_pos s.level)).2 s.value

variable [SMul ℝ T] [Sub T]

/-- Structural facts about admissible tests. The center of support and
block length are encoded in the level. The scalar in these rules is real. -/
structure Rules (ξ : ℝ) : Prop where
  nonneg (a : T) : 0 ≤ M.size a
  weaken {j : ℕ} {r r' k k' : ℝ} {a : T} :
    M.test j r k a → r ≤ r' → k ≤ k' → M.test j r' k' a
  scale {j : ℕ} {r k t : ℝ} {a : T} :
    M.test j r k a → 0 ≤ t → M.test j r (t * k) (t • a)
  sub {j : ℕ} {r k l : ℝ} {a b : T} :
    M.test j r k a → M.test j r l b → M.test j r (k + l) (a - b)
  size_scale {j : ℕ} {r k t : ℝ} {a : T} :
    M.test j r k a → 0 ≤ t → M.size (t • a) = t * M.size a
  size_sub {j : ℕ} {r r' k l : ℝ} {a b : T} (t : ℝ) :
    M.test j r k a → M.test j r' l b →
    M.size (a - t • b) ^ 2 =
      M.size a ^ 2 - 2 * t * M.cross a b + t ^ 2 * M.size b ^ 2
  pair_scale {j : ℕ} {r k : ℝ} {a : T} (t : ℝ) :
    M.test j r k a → M.pair j (t • a) = t * M.pair j a
  pair_sub {j : ℕ} {r r' k l : ℝ} {a b : T} (t : ℝ) :
    M.test j r k a → M.test j r' l b →
    M.pair j (a - t • b) = M.pair j a - t * M.pair j b
  lower {j : ℕ} {r k : ℝ} {a : T} :
    M.test (j + 1) r k a → M.test j (r + ξ) (3 * k) (M.U a)
  recurrence {j : ℕ} {r k : ℝ} {a : T} :
    M.test (j + 1) r k a → M.pair (j + 1) a = M.pair j (M.U a)

/-- Local analytic inputs. The raising estimate is the one-sided form
of Lemma A.5. The terminal estimate uses only normalized tests at J.
The estimate at level zero has to hold for non-unit inputs too. -/
structure Inputs (p : Params) : Prop extends M.Rules p.ξ where
  raise {j : ℕ} {r k : ℝ} {a : T} :
    1 ≤ j → j < p.J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test j r k a →
    ∃ c : T, M.test (j + 1) (r + 2 * p.ξ) (2 * k) c ∧
      RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c))
  low {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test 0 r k a → M.pair 0 a ≤ 10 * M.size a
  terminal {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test p.J r k a → M.size a ≤ 1 →
    M.pair p.J a ≤ 10 * (p.q / 2) ^ p.J

namespace Inputs

variable {M : System T} {p : Params} (H : M.Inputs p)
include H

theorem contraction {j : ℕ} {r k : ℝ} {a c : T} (he : 0 ≤ p.ε)
    (ha : M.test j r k a) (hc : M.test (j + 1) (r + 2 * p.ξ) (2 * k) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c))) :
    M.size (M.U a) ≤ M.size a + 2 * p.ε := by
  apply e.lowered_le (H.nonneg _) he
  have hs := sq_nonneg (M.size (a - (1 : ℝ) • M.U c))
  rw [H.size_sub 1 ha (H.lower hc)] at hs
  simpa only [mul_one, one_pow, one_mul] using hs

/-- Iterating just the unnormalized lowering. The total budget and radius
are hypotheses so the estimate at the next lower level needs no slack. -/
theorem descent (h : Regular p) {j : ℕ} (hj : j < p.J) {r k : ℝ} {a : T}
    (hr : 1 ≤ r) (hr' : r + (j : ℝ) * p.ξ ≤ 3)
    (hk : 1 ≤ k) (hk' : k * 3 ^ j ≤ p.K) (ha : M.test j r k a) :
    M.pair j a ≤ 10 * (M.size a + (j : ℝ) * (2 * p.ε)) := by
  induction j generalizing r k a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hr' hk' ⊢
    exact H.low hr hr' hk hk' ha
  | succ j ih =>
    have hξ := h.xi_nonneg
    have hr₃ : r ≤ 3 := by
      linarith [show 0 ≤ ((j + 1 : ℕ) : ℝ) * p.ξ by positivity]
    have hk₃ : k ≤ p.K :=
      (le_mul_of_one_le_right (by linarith : 0 ≤ k)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))).trans hk'
    obtain ⟨c, hc, e⟩ := H.raise (Nat.succ_pos _) hj hr hr₃ hk hk₃ ha
    have hv := H.contraction h.eps_nonneg ha hc e
    have hrstep : r + p.ξ + (j : ℝ) * p.ξ ≤ 3 := by
      rw [Nat.cast_succ] at hr'
      linarith
    have hkstep : 3 * k * 3 ^ j ≤ p.K := by
      rw [pow_succ] at hk'
      linarith
    have hstep := ih (Nat.lt_of_succ_lt hj) (by linarith : 1 ≤ r + p.ξ)
      hrstep (by linarith : 1 ≤ 3 * k) hkstep (H.lower ha)
    rw [H.recurrence ha, Nat.cast_succ]
    linarith only [hv, hstep]

/-- The bound (E:all) over the whole interior, derived from the base. -/
theorem interior_bound (h : Regular p) {j : ℕ} {r k : ℝ} {a : T}
    (hj : j < p.J) (hr : 1 ≤ r) (hr' : r ≤ 5 / 2)
    (hk : 1 ≤ k) (hk' : k * 3 ^ j ≤ p.K)
    (ha : M.test j r k a) (hu : M.size a ≤ 1) : M.pair j a ≤ 20 := by
  have hj' : (j : ℝ) ≤ p.J := by exact_mod_cast hj.le
  have hr₃ : r + (j : ℝ) * p.ξ ≤ 3 := by
    linarith [h.descent_width, mul_le_mul_of_nonneg_right hj' h.xi_nonneg]
  have hd := H.descent h hj hr hr₃ hk hk' ha
  have he : 0 ≤ 2 * p.ε := by linarith [h.eps_nonneg]
  linarith only [hd, hu, h.eps_depth, mul_le_mul_of_nonneg_right hj' he]

/-- Endpoints cannot accommodate even the initial score. -/
theorem interior (h : Regular p) {n j : ℕ} {a : T} (hn : n ≤ p.N)
    (s : M.State p n j a) : 1 ≤ j ∧ j < p.J := by
  have hr := h.radius_ge n
  have hr' : p.radius n ≤ 3 := by linarith [h.radius_le hn]
  have hk := h.cost_ge n
  have hk' := h.cost_le hn
  constructor
  · by_contra! hj
    have : j = 0 := by omega
    subst j
    have hlo := H.low hr hr' hk hk' s.legal
    have hval := s.value
    rw [Params.D_zero, mul_one] at hval
    linarith [s.unit, h.target_ge n]
  · refine lt_of_le_of_ne s.level ?_
    intro heq
    subst j
    have hhi := H.terminal hr hr' hk hk' s.legal s.unit
    have hscale := h.D_lower (le_refl p.J)
    have hpos := h.D_pos (le_refl p.J)
    linarith only [hhi, s.value, hscale, hpos,
      mul_le_mul_of_nonneg_right (h.target_ge n) hpos.le]

end Inputs
end System
end Chowla.Levels
