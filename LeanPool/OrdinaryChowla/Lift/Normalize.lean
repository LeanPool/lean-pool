/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Normalization
public import LeanPool.OrdinaryChowla.Lift.Coordinates
public import LeanPool.OrdinaryChowla.Bipartition.Identity

/-! # Horizontal normalization with polynomial losses -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} {Y Q h Z T K m w r₀ : ℝ} {d b b₀ p q A : ℕ}
  {E : Edges α} {P : Finset ℕ} {x : α → ℝ} {v : α → ℕ → ι → ℝ}
  {z : α → ℕ → ℝ} {W : ι → ℝ} {R : α → ℕ → ι → ℤ} {a l : α}

/-- A bounded integral polynomial on the comparison window is constant, even when
the center of the range of values is an arbitrary real number. -/
theorem right_constant {f : ℕ → ℤ}
    (hf : ∀ t : ℝ, |t - m| ≤ r₀ → |rightEval d f t - w| ≤ K)
    (hr : max 1 (interpolation d * K) < r₀) :
    ∀ t : ℝ, rightEval d f t = f 0 := by
  let g := series d (fun i => (f i : ℝ)) - C w
  have hg : g.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (series_degree _ _) (by simp))
  have hc (i : ℕ) (hi : 0 < i) (hi' : i ≤ d) : ∃ z : ℤ, g.coeff i * (1 : ℝ) ^ i = z := by
    refine ⟨f i, ?_⟩
    rw [show g = _ from rfl, coeff_sub, series_coeff hi', coeff_C, ite_eq_right hi.ne',
      sub_zero, one_pow, mul_one]
  have hsmall (t : ℝ) (ht : |t - m| ≤ r₀) : |g.eval t| ≤ K := by
    rw [show g = _ from rfl, Polynomial.eval_sub, series_eval, eval_C]
    exact hf t ht
  have hdeg := const_of_clear hg zero_lt_one hc hsmall (by rwa [one_mul])
  intro t
  have h := congrArg (fun f : ℝ[X] => f.eval t) (eq_C_of_natDegree_le_zero hdeg.le)
  dsimp only [g] at h
  rw [Polynomial.eval_sub, series_eval, eval_C, eval_C, coeff_sub, series_coeff (Nat.zero_le _),
    coeff_C_zero] at h
  exact sub_left_inj.mp h

/-- Coefficient after clearing the horizontal term and subtracting the two dilated polynomials. -/
def moved (b b₀ p q : ℕ) (c L R : ℕ → ι → ℤ) (i : ι) (j : ℕ) :=
  clearHorizontal b b₀ c j i + stretch p R j i - stretch q L j i

theorem moved_eval (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d p q : ℕ) (c L R : ℕ → ι → ℤ) (i : ι) (t : ℝ) :
    rightEval d (moved b b₀ p q c L R i) t =
      ((b : ℝ) • rightVector d b₀ c t + rightVector d 1 R (p * t) -
        rightVector d 1 L (q * t)) i := by
  rw [← horizontal_clear hb₀ hd, ← stretch_eval, ← stretch_eval]
  rw [show moved b b₀ p q c L R i = fun j =>
    clearHorizontal b b₀ c j i + stretch p R j i - stretch q L j i by rfl, right_sub, right_add]
  simp only [rightVector, Pi.add_apply, Pi.sub_apply, Nat.cast_one, div_one]

variable [Fintype ι] {B : Bracket ι} {c : ℕ → ι → ℤ} {D : ℕ → ℤ}

theorem moved_value (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (e : RawEdge B d b₀ (v a) (v l) (z a) (z l) p q c D T m r₀)
    (R : α → ℕ → ι → ℤ) (i : ι) (t : ℝ) :
    rightEval d (moved b b₀ p q c (R a) (R l) i) t =
      vectorEval (2 * d) (normalVector d b (v a) (R a)) (q * t) i -
      vectorEval (2 * d) (normalVector d b (v l) (R l)) (p * t) i -
      b * (e.e i).eval t := by
  rw [moved_eval hb₀ hd, normalVector_eval, normalVector_eval, e.horizontal]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The two charts differ by a constant after dilation. Thus the adjusted right
factor, which has integral coefficients, is exactly constant on the horizontal space. -/
theorem moved_constant (hp : Positions E x P Y Q) (he : (p, q) ∈ E a l)
    (hh : 0 < h) (hy : 12 ≤ Y) (hz : 6 ≤ Z)
    (hb₀ : 0 < b₀) (hd : b₀ ∣ b) (hb : (b : ℝ) ≤ K)
    (e : RawEdge B d b₀ (v a) (v l) (z a) (z l) p q c D T (h * x a / q) (h / Q))
    (ha : ∀ t : ℝ, |t - h * x a| ≤ Z * h → ∀ i, |vectorEval (2 * d)
      (normalVector d b (v a) (R a)) t i - W i * Y * Real.log (t / (h * x a))| ≤ K)
    (hl : ∀ t : ℝ, |t - h * x l| ≤ Z * h → ∀ i, |vectorEval (2 * d)
      (normalVector d b (v l) (R l)) t i - W i * Y * Real.log (t / (h * x l))| ≤ K)
    (hr : max 1 (interpolation d * (2 * K + K * T)) < h / Q) :
    ∃ C : ι → ℤ, ∀ t : ℝ, (b : ℝ) • rightVector d b₀ c t + rightVector d 1 (R l) (p * t)
      - rightVector d 1 (R a) (q * t) = fun i => (C i : ℝ) := by
  let f := moved b b₀ p q c (R a) (R l)
  refine ⟨fun i => f i 0, ?_⟩
  intro t
  funext i
  rw [← moved_eval hb₀ hd]
  apply right_constant (w := W i * Y * Real.log (q * x l / (p * x a))) (m := h * x a / q) _ hr
  intro u hu
  have hm : |h * x a / q - h * x a / q| ≤ h / Q := by
    rw [sub_self, abs_zero]
    exact (div_pos hh hp.qpos).le
  obtain ⟨h₁, h₂⟩ := two_centers hp he hh hm hu
  have ha' := ha _ (h₁.trans (mul_le_mul_of_nonneg_right hz hh.le)) i
  have hl' := hl _ (h₂.trans (mul_le_mul_of_nonneg_right hz hh.le)) i
  have he' : |(b : ℝ) * (e.e i).eval u| ≤ K * T := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hb (e.esmall u hu i) (abs_nonneg _) ((Nat.cast_nonneg b).trans hb)
  rw [moved_value hb₀ hd e, ← dilated_logs hp he hy hh h₁, mul_sub]
  apply (le_of_eq _).trans ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans ((add_le_add ha' hl').trans_eq (two_mul K).symm)) he'))
  congr 1
  ring

theorem window_height (hq : 16 ≤ Q) (hh : Q ^ 20 ≤ h) :
    Q ^ 4 ≤ h / Q := by
  have h1 : 1 ≤ Q := by linarith
  rw [le_div_iff₀ (by linarith : 0 < Q), ← pow_succ]
  exact (pow_le_pow_right₀ h1 (show 5 ≤ 20 by decide)).trans hh

theorem rigid_height (hq : 16 ≤ Q) (hh : Q ^ 20 ≤ h)
    (hi : interpolation d ≤ Q) (hk : K ≤ Q) (ht : T ≤ K) (ht' : 2 ≤ T) :
    max 1 (interpolation d * (2 * K + K * T)) < h / Q := by
  have hq' : 0 < Q := by linarith
  have h1 : 1 < Q := by linarith
  have h2 : 2 * K + K * T ≤ 2 * Q ^ 2 := by
    have h := mul_le_mul hk (ht.trans hk) (by linarith) hq'.le
    nlinarith
  apply lt_of_lt_of_le _ (window_height hq hh)
  apply max_lt (one_lt_pow₀ h1 (by decide))
  apply lt_of_le_of_lt (mul_le_mul hi h2 (by nlinarith) hq'.le)
  have h3 : 2 * Q ^ 3 < Q * Q ^ 3 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

/-- Radius used for the local coordinate chart. -/
def chartRadius (A : ℕ) : ℝ := 4 * ((A + 3 : ℕ) : ℝ)

theorem chartRadius_ge (A : ℕ) : 6 ≤ chartRadius A := by
  unfold chartRadius
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) A]

omit [Fintype ι] in
theorem chart_control {x₀ : ℝ} {v₀ : ℕ → ι → ℝ} {M : ℝ}
    (hy : 0 < Y) (hx : Y ≤ x₀) (hx' : x₀ ≤ 2 * Y) (hh : 0 < h)
    (hZ : 2 * chartRadius A ≤ Y) (hk : K ≤ M)
    (he : ∀ t : ℝ, |t - h * x₀| ≤ chartRadius A * h → ∀ i,
      |vectorEval d v₀ t i - W i * Y * Real.log (t / (h * x₀))| ≤ K) :
    HorizontalControl W d A M h Y x₀ v₀ := by
  intro u hu i
  have hx₀ := hy.trans_le hx
  have hz : ((A + 3 : ℕ) : ℝ) ≤ Y := by unfold chartRadius at hZ; linarith
  have he' := he _ (chartPoint_window hy hx₀ hx' hh hu hz) i
  have hlog : Real.log (chartPoint h x₀ Y u / (h * x₀)) = u / Y := by
    rw [chartPoint, mul_div_cancel_left₀ _ (by positivity), Real.log_exp]
  rw [hlog, show W i * Y * (u / Y) = u * W i by field_simp] at he'
  exact he'.trans hk

theorem Aligned.normalize (ha : Aligned E (dyadicPrimes Q) x v d b₀ Y h (chartRadius A) K)
    (hp : Positions E x (dyadicPrimes Q) Y Q) (hs : Scale Y Q (dyadicPrimes Q).card)
    (hb₀ : 0 < b₀) (ht : 2 ≤ T) (htk : T ≤ K) (hk : K ≤ Q)
    (hz : 2 * chartRadius A ≤ Y) (hi : interpolation d ≤ Q)
    (hh : Q ^ 20 ≤ h) (hr : Raw B d b₀ E x v z Q h T) :
    Normalized B d A b₀ E x v z Y Q h (K ^ 2 * T) := by
  obtain ⟨S, b, R, W, hb, hb', hd, hS, hW, hf⟩ := ha
  have hq := hp.qpos
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  have ht₀ : 0 ≤ T := by linarith
  have hk₀ : 1 ≤ K := by linarith
  have hbig : K ≤ K ^ 2 * T := (le_self_pow₀ hk₀ (show 2 ≠ 0 by decide)).trans
    (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  refine ⟨S, b, R, W, hb, hb'.trans hbig, hd, hS.trans ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right hbig (by unfold countEdges; positivity)
  · intro i
    have h : K ≤ Y ^ 3 := (hk.trans hs.upper).trans (le_self_pow₀ hp.hY (by decide))
    rw [pow_add, mul_comm]
    exact (hW i).trans (mul_le_mul_of_nonneg_right h (pow_nonneg hp.ypos.le _))
  · intro i hi
    exact chart_control hp.ypos (hp.scale i).1 (hp.scale i).2 hh' hz hbig (hf i hi)
  intro i j p q h₁ h₂ he
  obtain ⟨c, D, ⟨e⟩⟩ := hr he
  have hrigid := rigid_height hs.q16 hh hi hk htk ht
  obtain ⟨C, hC⟩ := moved_constant hp he hh' (by linarith [hs.y16]) (chartRadius_ge A)
    hb₀ hd hb' e (hf i h₁) (hf j h₂) hrigid
  obtain ⟨D', ⟨e'⟩⟩ := e.normalize hb₀ hb hd ht₀ (R i) (R j) C hC
  have hle := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg b) hb' 2) ht₀
  refine ⟨C, D', ⟨e'.e, e'.g, e'.edeg, e'.gdeg, ?_, ?_, e'.horizontal, e'.central⟩⟩
  · exact fun t ht i => (e'.esmall t ht i).trans hle
  exact fun t ht => (e'.gsmall t ht).trans hle

universe u v

/-- Horizontal normalization with a uniform cost and no replacement edges.
The exponent depends only on the horizontal dimension, degree and chart radius. -/
theorem normalization (hGRH : GRH.DirichletLNonvanishingRightOfHalf) (r d A : ℕ) :
    Normalization.{u, v} r d A := by
  obtain ⟨n, a, ha, hfamily⟩ := family.{u, v} hGRH r d
  obtain ⟨j, hj⟩ := fixed_power (windowFactor d (chartRadius A) + 1)
  let m := j + (1 + n * r + n)
  have hm : 0 < m := by unfold m; omega
  obtain ⟨c, hc, hpow⟩ := eventually_power hGRH m zero_lt_one
  refine ⟨m * 2 + 1, min a c, Nat.succ_pos _, lt_min ha hc, ?_⟩
  filter_upwards [hfamily, hpow, eventually_scale hGRH, eventually_ge_atTop (2 * chartRadius A),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (interpolation d))]
    with Y hf hp hs hz hi
  intro Q hlo hup α ι fin inst dec ne B b₀ E x v z h T hr hpos hsym ht hT hh he hb₀ hb₀' hraw
  have hsc := hs Q hlo hup
  have hN : (1 : ℝ) ≤ (dyadicPrimes Q).card := by linarith [hsc.n16]
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT₁
  have hQ := hpos.qpos
  have h₀ : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hK : T ^ m ≤ Q := by
    simpa only [one_mul] using hp Q hlo hup T ht (decrease_gap hN (min_le_right _ _) hT)
  have hwidth : 2 ≤ h / Q := (show (2 : ℝ) ≤ Q by linarith [hsc.q16]).trans
    ((le_self_pow₀ hpos.hQ (show 4 ≠ 0 by decide)).trans (window_height hsc.q16 hh))
  have hcoord := hf Q hlo hup univ (card_univ.trans hr) hpos hsym ht
    (decrease_gap hN (min_le_left _ _) hT) hh he hb₀ hb₀'
    (hraw.compatible hQ hwidth hb₀ hb₀')
  have hcost : (windowFactor d (chartRadius A) + 1) * (T * (T ^ n) ^ (Fintype.card ι) * T ^ n)
      ≤ T ^ m := by
    rw [hr, ← pow_mul]
    unfold m
    rw [pow_add T j (1 + n * r + n), pow_add T (1 + n * r) n, pow_add T 1 (n * r), pow_one]
    exact mul_le_mul_of_nonneg_right (hj T ht) (by positivity)
  have halign := hcoord.align hpos h₀ (by linarith [chartRadius_ge A]) hz (one_le_pow₀ hT₁)
    hb₀ hb₀' hT₁ hcost
  rw [pow_succ, pow_mul]
  exact halign.normalize hpos hsc hb₀ ht (power_lower ht hm) hK hz (hi.trans hsc.log_q)
    hh hraw

end Poly
end
end Chowla.Lift
