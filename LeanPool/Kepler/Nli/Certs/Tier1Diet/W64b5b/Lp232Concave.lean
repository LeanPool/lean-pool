/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Trig.SphereKit

/-!
# Lp232Concave

Kepler.Nli.Tier1Diet.W64b5b.Lp232Concave — Pure-algebra coordinate-wise concavity
proofs replacing the 8-file `TaylorSecond.NLI6.LP829Res` family (0 leaves, 0 Taylor imports):
  1. `lp232_deltaY_ge_98`: `98 ≤ deltaY y1..y6` from `98 ≤ deltaX (3969/625) (y2^2) (y3^2) (y4^2) 4
  4`
     via the 64-vertex concave polynomial bound `G_α(c1, x2..x6) ≥ 98` (`α = 1/2` at `c1 = 4`, `α =
     1` at `c1 = 3969/625`).
  2. `deltaY_ge_133_260`: `133 ≤ deltaY y1 y2 y3 (63/25) y5 y6` via 32-vertex concavity.
  3. `deltaY_le_513_260`: `deltaY y1 y2 y3 (63/25) y5 y6 ≤ 513` via Schur/SOS `4*Δ ≤ s1*s2*s3`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open Kepler.Text


theorem w5b_quad_concave_min {a b c lo hi x : ℝ}
    (ha : a ≤ 0) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hL : 0 ≤ a * lo ^ 2 + b * lo + c) (hR : 0 ≤ a * hi ^ 2 + b * hi + c) :
    0 ≤ a * x ^ 2 + b * x + c := by
  rcases eq_or_lt_of_le (le_trans hlo hhi) with rfl | hlt
  · have : x = lo := le_antisymm hhi hlo; rwa [this]
  · have hid : (hi - lo) * (a * x ^ 2 + b * x + c) =
        (hi - x) * (a * lo ^ 2 + b * lo + c) + (x - lo) * (a * hi ^ 2 + b * hi + c)
        + (-a) * (hi - lo) * (x - lo) * (hi - x) := by ring
    have h1 : 0 ≤ (hi - x) * (a * lo ^ 2 + b * lo + c) := mul_nonneg (by linarith) hL
    have h2 : 0 ≤ (x - lo) * (a * hi ^ 2 + b * hi + c) := mul_nonneg (by linarith) hR
    have h3 : 0 ≤ (-a) * (hi - lo) * (x - lo) * (hi - x) := by
      have : 0 ≤ (-a) * (hi - lo) := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ (x - lo) * (hi - x) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    nlinarith

private theorem sq_mem_252' {z : ℝ} (h : 2 ≤ z ∧ z ≤ 63 / 25) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 :=
  ⟨by nlinarith, by nlinarith⟩

private def w5bDeltaXZ (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
  x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
  x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
  x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private def w5b350CornerOk (c1 numA denA : Int) : Bool :=
  [40000, 63504].all fun x2 =>
  [40000, 63504].all fun x3 =>
  [90601, 112896].all fun x4 =>
  [40000, 63504].all fun x5 =>
  [40000, 63504].all fun x6 =>
    decide (0 ≤ denA * (w5bDeltaXZ c1 x2 x3 x4 x5 x6 - 98 * 1000000000000) -
                numA * (w5bDeltaXZ 63504 x2 x3 x4 40000 40000 - 98 * 1000000000000))

private theorem w5b350_corners_ok_4 : w5b350CornerOk 40000 1 2 = true := by decide +kernel
private theorem w5b350_corners_ok_hi : w5b350CornerOk 63504 1 1 = true := by decide +kernel

private theorem w5b350_G_nonneg_5d {c1 numA denA : Int}
    (hc1 : (0 : ℝ) ≤ (denA : ℝ) * ((c1 : ℝ) / 10000) - (numA : ℝ) * (3969 / 625))
    (ha23 : (0 : ℝ) ≤ (denA : ℝ) * 4 - (numA : ℝ) * 4)
    (hden : (0 : ℝ) < (denA : ℝ))
    (hok : w5b350CornerOk c1 numA denA = true)
    {x2 x3 x4 x5 x6 : ℝ}
    (hx2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625) (hx3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625)
    (hx4 : 90601 / 10000 ≤ x4 ∧ x4 ≤ 7056 / 625)
    (hx5 : 4 ≤ x5 ∧ x5 ≤ 3969 / 625) (hx6 : 4 ≤ x6 ∧ x6 ≤ 3969 / 625) :
    (0 : ℝ) ≤ (denA : ℝ) * (deltaX ((c1 : ℝ) / 10000) x2 x3 x4 x5 x6 - 98) -
      (numA : ℝ) * (deltaX (3969 / 625) x2 x3 x4 4 4 - 98) := by
  let G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun b c d e f =>
    (denA : ℝ) * (deltaX ((c1 : ℝ) / 10000) b c d e f - 98) -
    (numA : ℝ) * (deltaX (3969 / 625) b c d 4 4 - 98)
  change 0 ≤ G x2 x3 x4 x5 x6
  have hS_bd : ∀ x : ℝ, (x = 4 ∨ x = 3969 / 625) → 4 ≤ x ∧ x ≤ 3969 / 625 := by
    rintro x (rfl | rfl) <;> norm_num
  have hD_bd : ∀ x : ℝ, (x = 90601 / 10000 ∨ x = 7056 / 625) → 90601 / 10000 ≤ x ∧ x ≤ 7056 / 625 :=
    by
    rintro x (rfl | rfl) <;> norm_num
  have hstep6 : ∀ b c d e, 4 ≤ c → 0 ≤ G b c d e 4 → 0 ≤ G b c d e (3969 / 625) → 0 ≤ G b c d e x6
    := by
    intro b c d e hc' hL hR
    have hq : ∀ f, G b c d e f = (-(denA : ℝ) * c) * f ^ 2 +
        ((denA : ℝ) * (c * ((c1 : ℝ) / 10000 + b - c + d + e) + ((c1 : ℝ) / 10000) * d + b * e -
          ((c1 : ℝ) / 10000) * b - d * e)) * f +
        ((denA : ℝ) * (((c1 : ℝ) / 10000) * d * (-((c1 : ℝ) / 10000) + b + c - d + e) + b * e * ((c1
          : ℝ) / 10000 - b + c + d - e) - b * c * d - ((c1 : ℝ) / 10000) * c * e - 98) -
         (numA : ℝ) * (deltaX (3969 / 625) b c d 4 4 - 98)) := fun f => by simp only [G, deltaX];
           ring
    rw [hq x6]; exact w5b_quad_concave_min (by nlinarith) hx6.1 hx6.2 (by rwa [← hq 4]) (by rwa [←
      hq (3969 / 625)])
  have hstep5 : ∀ b c d f, 4 ≤ b → 0 ≤ G b c d 4 f → 0 ≤ G b c d (3969 / 625) f → 0 ≤ G b c d x5 f
    := by
    intro b c d f hb' hL hR
    have hq : ∀ e, G b c d e f = (-(denA : ℝ) * b) * e ^ 2 +
        ((denA : ℝ) * (b * ((c1 : ℝ) / 10000 - b + c + d + f) + ((c1 : ℝ) / 10000) * d + c * f -
          ((c1 : ℝ) / 10000) * c - d * f)) * e +
        ((denA : ℝ) * (((c1 : ℝ) / 10000) * d * (-((c1 : ℝ) / 10000) + b + c - d + f) + c * f * ((c1
          : ℝ) / 10000 + b - c + d - f) - b * c * d - ((c1 : ℝ) / 10000) * b * f - 98) -
         (numA : ℝ) * (deltaX (3969 / 625) b c d 4 4 - 98)) := fun e => by simp only [G, deltaX];
           ring
    rw [hq x5]; exact w5b_quad_concave_min (by nlinarith) hx5.1 hx5.2 (by rwa [← hq 4]) (by rwa [←
      hq (3969 / 625)])
  have hstep4 : ∀ b c e f, 0 ≤ G b c (90601 / 10000) e f → 0 ≤ G b c (7056 / 625) e f → 0 ≤ G b c x4
    e f := by
    intro b c e f hL hR
    have hq : ∀ d, G b c d e f = (-((denA : ℝ) * ((c1 : ℝ) / 10000) - (numA : ℝ) * (3969 / 625))) *
      d ^ 2 +
        ((denA : ℝ) * (((c1 : ℝ) / 10000) * (-((c1 : ℝ) / 10000) + b + c + e + f) + b * e + c * f -
          b * c - e * f) -
         (numA : ℝ) * ((3969 / 625) * (-(3969 / 625) + b + c + 4 + 4) + b * 4 + c * 4 - b * c - 4 *
           4)) * d +
        ((denA : ℝ) * (b * e * ((c1 : ℝ) / 10000 - b + c - e + f) + c * f * ((c1 : ℝ) / 10000 + b -
          c + e - f) - ((c1 : ℝ) / 10000) * c * e - ((c1 : ℝ) / 10000) * b * f - 98) -
         (numA : ℝ) * (b * 4 * (3969 / 625 - b + c - 4 + 4) + c * 4 * (3969 / 625 + b - c + 4 - 4) -
           (3969 / 625) * c * 4 - (3969 / 625) * b * 4 - 98)) := fun d => by simp only [G, deltaX];
           ring
    rw [hq x4]; exact w5b_quad_concave_min (by linarith) hx4.1 hx4.2 (by rwa [← hq (90601 / 10000)])
      (by rwa [← hq (7056 / 625)])
  have hstep3 : ∀ b d e f, 4 ≤ f → 0 ≤ G b 4 d e f → 0 ≤ G b (3969 / 625) d e f → 0 ≤ G b x3 d e f
    := by
    intro b d e f hf' hL hR
    have hq : ∀ c, G b c d e f = (-((denA : ℝ) * f - (numA : ℝ) * 4)) * c ^ 2 +
        ((denA : ℝ) * (f * ((c1 : ℝ) / 10000 + b + d + e - f) + ((c1 : ℝ) / 10000) * d + b * e - b *
          d - ((c1 : ℝ) / 10000) * e) -
         (numA : ℝ) * (4 * (3969 / 625 + b + d + 4 - 4) + (3969 / 625) * d + b * 4 - b * d - (3969 /
           625) * 4)) * c +
        ((denA : ℝ) * (((c1 : ℝ) / 10000) * d * (-((c1 : ℝ) / 10000) + b - d + e + f) + b * e * ((c1
          : ℝ) / 10000 - b + d - e + f) - ((c1 : ℝ) / 10000) * b * f - d * e * f - 98) -
         (numA : ℝ) * ((3969 / 625) * d * (-(3969 / 625) + b - d + 4 + 4) + b * 4 * (3969 / 625 - b
           + d - 4 + 4) - (3969 / 625) * b * 4 - d * 4 * 4 - 98)) := fun c => by simp only [G,
           deltaX]; ring
    rw [hq x3]; exact w5b_quad_concave_min (by nlinarith) hx3.1 hx3.2 (by rwa [← hq 4]) (by rwa [←
      hq (3969 / 625)])
  have hstep2 : ∀ c d e f, 4 ≤ e → 0 ≤ G 4 c d e f → 0 ≤ G (3969 / 625) c d e f → 0 ≤ G x2 c d e f
    := by
    intro c d e f he' hL hR
    have hq : ∀ b, G b c d e f = (-((denA : ℝ) * e - (numA : ℝ) * 4)) * b ^ 2 +
        ((denA : ℝ) * (e * ((c1 : ℝ) / 10000 + c + d - e + f) + ((c1 : ℝ) / 10000) * d + c * f - c *
          d - ((c1 : ℝ) / 10000) * f) -
         (numA : ℝ) * (4 * (3969 / 625 + c + d - 4 + 4) + (3969 / 625) * d + c * 4 - c * d - (3969 /
           625) * 4)) * b +
        ((denA : ℝ) * (((c1 : ℝ) / 10000) * d * (-((c1 : ℝ) / 10000) + c - d + e + f) + c * f * ((c1
          : ℝ) / 10000 - c + d + e - f) - ((c1 : ℝ) / 10000) * c * e - d * e * f - 98) -
         (numA : ℝ) * ((3969 / 625) * d * (-(3969 / 625) + c - d + 4 + 4) + c * 4 * (3969 / 625 - c
           + d + 4 - 4) - (3969 / 625) * c * 4 - d * 4 * 4 - 98)) := fun b => by simp only [G,
           deltaX]; ring
    rw [hq x2]; exact w5b_quad_concave_min (by nlinarith) hx2.1 hx2.2 (by rwa [← hq 4]) (by rwa [←
      hq (3969 / 625)])
  have hcor : ∀ b ∈ ([40000, 63504] : List Int), ∀ c ∈ ([40000, 63504] : List Int),
      ∀ d ∈ ([90601, 112896] : List Int), ∀ e ∈ ([40000, 63504] : List Int),
      ∀ f ∈ ([40000, 63504] : List Int),
      0 ≤ G ((b : ℝ) / 10000) ((c : ℝ) / 10000) ((d : ℝ) / 10000) ((e : ℝ) / 10000) ((f : ℝ) /
        10000) := by
    intro b hb c hc d hd e he f hf
    unfold w5b350CornerOk at hok; simp only [List.all_eq_true] at hok
    have hint : (0 : Int) ≤ denA * (w5bDeltaXZ c1 b c d e f - 98 * 1000000000000) -
        numA * (w5bDeltaXZ 63504 b c d 40000 40000 - 98 * 1000000000000) := of_decide_eq_true (hok b
          hb c hc d hd e he f hf)
    have hreal : (0 : ℝ) ≤ ((denA * (w5bDeltaXZ c1 b c d e f - 98 * 1000000000000) -
        numA * (w5bDeltaXZ 63504 b c d 40000 40000 - 98 * 1000000000000) : Int) : ℝ) := by
          exact_mod_cast hint
    have hsc : ((denA * (w5bDeltaXZ c1 b c d e f - 98 * 1000000000000) -
        numA * (w5bDeltaXZ 63504 b c d 40000 40000 - 98 * 1000000000000) : Int) : ℝ) =
        (1000000000000 : ℝ) * G ((b : ℝ) / 10000) ((c : ℝ) / 10000) ((d : ℝ) / 10000) ((e : ℝ) /
          10000) ((f : ℝ) / 10000) := by
      simp only [G, w5bDeltaXZ, deltaX]; push_cast; ring
    rw [hsc] at hreal; linarith
  have hZ : ∀ x : ℝ, (x = 4 ∨ x = 3969 / 625) → ∃ z ∈ ([40000, 63504] : List Int), (z : ℝ) / 10000 =
    x := by
    rintro x (rfl | rfl)
    · exact ⟨40000, by decide, by norm_num⟩
    · exact ⟨63504, by decide, by norm_num⟩
  have hD : ∀ x : ℝ, (x = 90601 / 10000 ∨ x = 7056 / 625) → ∃ z ∈ ([90601, 112896] : List Int), (z :
    ℝ) / 10000 = x := by
    rintro x (rfl | rfl)
    · exact ⟨90601, by decide, by norm_num⟩
    · exact ⟨112896, by decide, by norm_num⟩
  have hc0 : ∀ b c d e f : ℝ, (b = 4 ∨ b = 3969 / 625) → (c = 4 ∨ c = 3969 / 625) →
      (d = 90601 / 10000 ∨ d = 7056 / 625) → (e = 4 ∨ e = 3969 / 625) → (f = 4 ∨ f = 3969 / 625) →
      0 ≤ G b c d e f := by
    intro b c d e f hb hc hd he hf
    obtain ⟨bz, hbz, rfl⟩ := hZ b hb; obtain ⟨cz, hcz, rfl⟩ := hZ c hc
    obtain ⟨dz, hdz, rfl⟩ := hD d hd; obtain ⟨ez, hez, rfl⟩ := hZ e he
    obtain ⟨fz, hfz, rfl⟩ := hZ f hf
    exact hcor bz hbz cz hcz dz hdz ez hez fz hfz
  -- Linear 5-step reduction (zero exponential goal explosion!)
  have h6 : ∀ b c d e : ℝ, (b = 4 ∨ b = 3969 / 625) → (c = 4 ∨ c = 3969 / 625) →
      (d = 90601 / 10000 ∨ d = 7056 / 625) → (e = 4 ∨ e = 3969 / 625) → 0 ≤ G b c d e x6 :=
    fun b c d e hb hc hd he => hstep6 b c d e (hS_bd c hc).1
      (hc0 b c d e 4 hb hc hd he (Or.inl rfl)) (hc0 b c d e (3969 / 625) hb hc hd he (Or.inr rfl))
  have h5 : ∀ b c d : ℝ, (b = 4 ∨ b = 3969 / 625) → (c = 4 ∨ c = 3969 / 625) →
      (d = 90601 / 10000 ∨ d = 7056 / 625) → 0 ≤ G b c d x5 x6 :=
    fun b c d hb hc hd => hstep5 b c d x6 (hS_bd b hb).1
      (h6 b c d 4 hb hc hd (Or.inl rfl)) (h6 b c d (3969 / 625) hb hc hd (Or.inr rfl))
  have h4 : ∀ b c : ℝ, (b = 4 ∨ b = 3969 / 625) → (c = 4 ∨ c = 3969 / 625) → 0 ≤ G b c x4 x5 x6 :=
    fun b c hb hc => hstep4 b c x5 x6
      (h5 b c (90601 / 10000) hb hc (Or.inl rfl)) (h5 b c (7056 / 625) hb hc (Or.inr rfl))
  have h3 : ∀ b : ℝ, (b = 4 ∨ b = 3969 / 625) → 0 ≤ G b x3 x4 x5 x6 :=
    fun b hb => hstep3 b x4 x5 x6 hx6.1
      (h4 b 4 hb (Or.inl rfl)) (h4 b (3969 / 625) hb (Or.inr rfl))
  exact hstep2 x3 x4 x5 x6 hx5.1 (h3 4 (Or.inl rfl)) (h3 (3969 / 625) (Or.inr rfl))

theorem lp232_deltaY_ge_98 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 301 / 100 ≤ y4 ∧ y4 ≤ 84 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hP : 98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4) :
    98 ≤ deltaY y1 y2 y3 y4 y5 y6 := by
  have hx1 := sq_mem_252' h1; have hx2 := sq_mem_252' h2; have hx3 := sq_mem_252' h3
  have hx4 : 90601 / 10000 ≤ y4 * y4 ∧ y4 * y4 ≤ 7056 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx5 := sq_mem_252' h5; have hx6 := sq_mem_252' h6
  have hlo : 98 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    have hg := w5b350_G_nonneg_5d (c1 := 40000) (numA := 1) (denA := 2)
      (by norm_num) (by norm_num) (by norm_num) w5b350_corners_ok_4 hx2 hx3 hx4 hx5 hx6
    norm_num at hg; linarith
  have hhi : 98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    have hg := w5b350_G_nonneg_5d (c1 := 63504) (numA := 1) (denA := 1)
      (by norm_num) (by norm_num) (by norm_num) w5b350_corners_ok_hi hx2 hx3 hx4 hx5 hx6
    norm_num at hg; linarith
  unfold deltaY
  have hq : ∀ a, deltaX a (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) - 98 =
      (-(y4 * y4)) * a ^ 2 +
      (y4 * y4 * (y2 * y2 + y3 * y3 - y4 * y4 + y5 * y5 + y6 * y6) +
       y2 * y2 * (y5 * y5) + y3 * y3 * (y6 * y6) - y3 * y3 * (y5 * y5) - y2 * y2 * (y6 * y6)) * a +
      (y2 * y2 * (y5 * y5) * (-(y2 * y2) + y3 * y3 + y4 * y4 - y5 * y5 + y6 * y6) +
       y3 * y3 * (y6 * y6) * (y2 * y2 - y3 * y3 + y4 * y4 + y5 * y5 - y6 * y6) -
       y2 * y2 * (y3 * y3) * (y4 * y4) - y4 * y4 * (y5 * y5) * (y6 * y6) - 98) := fun a => by
    unfold deltaX; ring
  have hres := w5b_quad_concave_min (a := -(y4 * y4)) (lo := 4) (hi := 3969 / 625) (x := y1 * y1)
    (by nlinarith) hx1.1 hx1.2 (by rw [← hq 4]; linarith) (by rw [← hq (3969 / 625)]; linarith)
  rw [← hq (y1 * y1)] at hres; linarith

private def w5b260CornerOk : Bool :=
  [40000, 63504].all fun x1 =>
  [40000, 63504].all fun x2 =>
  [40000, 63504].all fun x3 =>
  [40000, 63504].all fun x5 =>
  [40000, 63504].all fun x6 =>
    decide (133 * 1000000000000 ≤ w5bDeltaXZ x1 x2 x3 63504 x5 x6)

private theorem w5b260_corners_ok : w5b260CornerOk = true := by decide +kernel

theorem deltaY_ge_133_260 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    133 ≤ deltaY y1 y2 y3 (63 / 25) y5 y6 := by
  have hx1 := sq_mem_252' h1; have hx2 := sq_mem_252' h2; have hx3 := sq_mem_252' h3
  have hx5 := sq_mem_252' h5; have hx6 := sq_mem_252' h6
  let G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c e f => deltaX a b c (3969 / 625) e f - 133
  have hS_bd : ∀ x : ℝ, (x = 4 ∨ x = 3969 / 625) → 4 ≤ x := by
    rintro x (rfl | rfl) <;> norm_num
  have hstep6 : ∀ a b c e, 4 ≤ c → 0 ≤ G a b c e 4 → 0 ≤ G a b c e (3969 / 625) → 0 ≤ G a b c e (y6
    * y6) := by
    intro a b c e hc' hL hR
    have hq : ∀ f, G a b c e f = (-c) * f ^ 2 +
        (c * (a + b - c + 3969 / 625 + e) + a * (3969 / 625) + b * e - a * b - (3969 / 625) * e) * f
          +
        (a * (3969 / 625) * (-a + b + c - 3969 / 625 + e) + b * e * (a - b + c + 3969 / 625 - e) - b
          * c * (3969 / 625) - a * c * e - 133) := fun f => by
      simp only [G, deltaX]; ring
    rw [hq (y6 * y6)]; exact w5b_quad_concave_min (by linarith) hx6.1 hx6.2 (by rwa [← hq 4]) (by
      rwa [← hq (3969 / 625)])
  have hstep5 : ∀ a b c f, 4 ≤ b → 0 ≤ G a b c 4 f → 0 ≤ G a b c (3969 / 625) f → 0 ≤ G a b c (y5 *
    y5) f := by
    intro a b c f hb' hL hR
    have hq : ∀ e, G a b c e f = (-b) * e ^ 2 +
        (b * (a - b + c + 3969 / 625 + f) + a * (3969 / 625) + c * f - a * c - (3969 / 625) * f) * e
          +
        (a * (3969 / 625) * (-a + b + c - 3969 / 625 + f) + c * f * (a + b - c + 3969 / 625 - f) - b
          * c * (3969 / 625) - a * b * f - 133) := fun e => by
      simp only [G, deltaX]; ring
    rw [hq (y5 * y5)]; exact w5b_quad_concave_min (by linarith) hx5.1 hx5.2 (by rwa [← hq 4]) (by
      rwa [← hq (3969 / 625)])
  have hstep3 : ∀ a b e f, 4 ≤ f → 0 ≤ G a b 4 e f → 0 ≤ G a b (3969 / 625) e f → 0 ≤ G a b (y3 *
    y3) e f := by
    intro a b e f hf' hL hR
    have hq : ∀ c, G a b c e f = (-f) * c ^ 2 +
        (f * (a + b + 3969 / 625 + e - f) + a * (3969 / 625) + b * e - b * (3969 / 625) - a * e) * c
          +
        (a * (3969 / 625) * (-a + b - 3969 / 625 + e + f) + b * e * (a - b + 3969 / 625 - e + f) - a
          * b * f - (3969 / 625) * e * f - 133) := fun c => by
      simp only [G, deltaX]; ring
    rw [hq (y3 * y3)]; exact w5b_quad_concave_min (by linarith) hx3.1 hx3.2 (by rwa [← hq 4]) (by
      rwa [← hq (3969 / 625)])
  have hstep2 : ∀ a c e f, 4 ≤ e → 0 ≤ G a 4 c e f → 0 ≤ G a (3969 / 625) c e f → 0 ≤ G a (y2 * y2)
    c e f := by
    intro a c e f he' hL hR
    have hq : ∀ b, G a b c e f = (-e) * b ^ 2 +
        (e * (a + c + 3969 / 625 - e + f) + a * (3969 / 625) + c * f - c * (3969 / 625) - a * f) * b
          +
        (a * (3969 / 625) * (-a + c - 3969 / 625 + e + f) + c * f * (a - c + 3969 / 625 + e - f) - a
          * c * e - (3969 / 625) * e * f - 133) := fun b => by
      simp only [G, deltaX]; ring
    rw [hq (y2 * y2)]; exact w5b_quad_concave_min (by linarith) hx2.1 hx2.2 (by rwa [← hq 4]) (by
      rwa [← hq (3969 / 625)])
  have hstep1 : ∀ b c e f, 0 ≤ G 4 b c e f → 0 ≤ G (3969 / 625) b c e f → 0 ≤ G (y1 * y1) b c e f :=
    by
    intro b c e f hL hR
    have hq : ∀ a, G a b c e f = (-(3969 / 625)) * a ^ 2 +
        ((3969 / 625) * (b + c - 3969 / 625 + e + f) + b * e + c * f - c * e - b * f) * a +
        (b * e * (-b + c + 3969 / 625 - e + f) + c * f * (b - c + 3969 / 625 + e - f) - b * c *
          (3969 / 625) - (3969 / 625) * e * f - 133) := fun a => by
      simp only [G, deltaX]; ring
    rw [hq (y1 * y1)]; exact w5b_quad_concave_min (by norm_num) hx1.1 hx1.2 (by rwa [← hq 4]) (by
      rwa [← hq (3969 / 625)])
  have hcor : ∀ a ∈ ([40000, 63504] : List Int), ∀ b ∈ ([40000, 63504] : List Int),
      ∀ c ∈ ([40000, 63504] : List Int), ∀ e ∈ ([40000, 63504] : List Int),
      ∀ f ∈ ([40000, 63504] : List Int),
      0 ≤ G ((a : ℝ) / 10000) ((b : ℝ) / 10000) ((c : ℝ) / 10000) ((e : ℝ) / 10000) ((f : ℝ) /
        10000) := by
    intro a ha b hb c hc e he f hf
    have hok := w5b260_corners_ok; unfold w5b260CornerOk at hok; simp only [List.all_eq_true] at hok
    have hint : (133 * 1000000000000 : Int) ≤ w5bDeltaXZ a b c 63504 e f := of_decide_eq_true (hok a
      ha b hb c hc e he f hf)
    have hreal : ((133 * 1000000000000 : Int) : ℝ) ≤ ((w5bDeltaXZ a b c 63504 e f : Int) : ℝ) := by
      exact_mod_cast hint
    have hsc : ((w5bDeltaXZ a b c 63504 e f : Int) : ℝ) - ((133 * 1000000000000 : Int) : ℝ) =
        (1000000000000 : ℝ) * G ((a : ℝ) / 10000) ((b : ℝ) / 10000) ((c : ℝ) / 10000) ((e : ℝ) /
          10000) ((f : ℝ) / 10000) := by
      simp only [G, w5bDeltaXZ, deltaX]; push_cast; ring
    have hdiff : (0 : ℝ) ≤ ((w5bDeltaXZ a b c 63504 e f : Int) : ℝ) - ((133 * 1000000000000 : Int) :
      ℝ) := by linarith
    rw [hsc] at hdiff; linarith
  have hZ : ∀ x : ℝ, (x = 4 ∨ x = 3969 / 625) → ∃ z ∈ ([40000, 63504] : List Int), (z : ℝ) / 10000 =
    x := by
    rintro x (rfl | rfl)
    · exact ⟨40000, by decide, by norm_num⟩
    · exact ⟨63504, by decide, by norm_num⟩
  have hc0 : ∀ a b c e f : ℝ, (a = 4 ∨ a = 3969 / 625) → (b = 4 ∨ b = 3969 / 625) →
      (c = 4 ∨ c = 3969 / 625) → (e = 4 ∨ e = 3969 / 625) → (f = 4 ∨ f = 3969 / 625) → 0 ≤ G a b c e
        f := by
    intro a b c e f ha hb hc he hf
    obtain ⟨az, haz, rfl⟩ := hZ a ha; obtain ⟨bz, hbz, rfl⟩ := hZ b hb
    obtain ⟨cz, hcz, rfl⟩ := hZ c hc; obtain ⟨ez, hez, rfl⟩ := hZ e he
    obtain ⟨fz, hfz, rfl⟩ := hZ f hf
    exact hcor az haz bz hbz cz hcz ez hez fz hfz
  -- Linear 5-step reduction (zero exponential goal explosion!)
  have h6' : ∀ a b c e : ℝ, (a = 4 ∨ a = 3969 / 625) → (b = 4 ∨ b = 3969 / 625) →
      (c = 4 ∨ c = 3969 / 625) → (e = 4 ∨ e = 3969 / 625) → 0 ≤ G a b c e (y6 * y6) :=
    fun a b c e ha hb hc he => hstep6 a b c e (hS_bd c hc)
      (hc0 a b c e 4 ha hb hc he (Or.inl rfl)) (hc0 a b c e (3969 / 625) ha hb hc he (Or.inr rfl))
  have h5' : ∀ a b c : ℝ, (a = 4 ∨ a = 3969 / 625) → (b = 4 ∨ b = 3969 / 625) →
      (c = 4 ∨ c = 3969 / 625) → 0 ≤ G a b c (y5 * y5) (y6 * y6) :=
    fun a b c ha hb hc => hstep5 a b c (y6 * y6) (hS_bd b hb)
      (h6' a b c 4 ha hb hc (Or.inl rfl)) (h6' a b c (3969 / 625) ha hb hc (Or.inr rfl))
  have h3' : ∀ a b : ℝ, (a = 4 ∨ a = 3969 / 625) → (b = 4 ∨ b = 3969 / 625) →
      0 ≤ G a b (y3 * y3) (y5 * y5) (y6 * y6) :=
    fun a b ha hb => hstep3 a b (y5 * y5) (y6 * y6) hx6.1
      (h5' a b 4 ha hb (Or.inl rfl)) (h5' a b (3969 / 625) ha hb (Or.inr rfl))
  have h2' : ∀ a : ℝ, (a = 4 ∨ a = 3969 / 625) →
      0 ≤ G a (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) :=
    fun a ha => hstep2 a (y3 * y3) (y5 * y5) (y6 * y6) hx5.1
      (h3' a 4 ha (Or.inl rfl)) (h3' a (3969 / 625) ha (Or.inr rfl))
  have hmain : 0 ≤ G (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) :=
    hstep1 (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) (h2' 4 (Or.inl rfl)) (h2' (3969 / 625) (Or.inr
      rfl))
  unfold deltaY; simp only [G] at hmain
  have h63 : (63 / 25 : ℝ) * (63 / 25) = 3969 / 625 := by norm_num
  rw [h63]; linarith

private theorem deltaX_le_513_box {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : 4 ≤ x1 ∧ x1 ≤ 3969 / 625) (hx2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625)
    (hx3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625) (hx4 : 4 ≤ x4 ∧ x4 ≤ 3969 / 625)
    (hx5 : 4 ≤ x5 ∧ x5 ≤ 3969 / 625) (hx6 : 4 ≤ x6 ∧ x6 ≤ 3969 / 625) :
    deltaX x1 x2 x3 x4 x5 x6 ≤ 513 := by
  have hschur : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      0 ≤ a ^ 3 + b ^ 3 + c ^ 3 - a ^ 2 * b - a ^ 2 * c - b ^ 2 * a - b ^ 2 * c - c ^ 2 * a - c ^ 2
        * b + 3 * a * b * c := by
    have hord : ∀ a b c : ℝ, 0 ≤ c → c ≤ b → b ≤ a →
        0 ≤ a ^ 3 + b ^ 3 + c ^ 3 - a ^ 2 * b - a ^ 2 * c - b ^ 2 * a - b ^ 2 * c - c ^ 2 * a - c ^
          2 * b + 3 * a * b * c := by
      intro a b c hc hcb hba
      have hid : a ^ 3 + b ^ 3 + c ^ 3 - a ^ 2 * b - a ^ 2 * c - b ^ 2 * a - b ^ 2 * c - c ^ 2 * a -
        c ^ 2 * b + 3 * a * b * c =
          (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) := by ring
      rw [hid]
      have h1' : 0 ≤ (a - b) ^ 2 * (a + b - c) := mul_nonneg (sq_nonneg _) (by linarith)
      have h2' : 0 ≤ c * (a - c) * (b - c) := mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
      linarith
    intro a b c ha hb hc
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · convert hord c b a ha hab hbc using 1; ring
      · rcases le_total a c with hac | hca
        · convert hord b c a ha hac hcb using 1; ring
        · convert hord b a c hc hca hab using 1; ring
    · rcases le_total a c with hac | hca
      · convert hord c a b hb hba hac using 1; ring
      · rcases le_total b c with hbc | hcb
        · convert hord a c b hb hbc hca using 1; ring
        · exact hord a b c hc hcb hba
  have hbound : ∀ s1 s2 s3 d1 d2 d3 : ℝ,
      (8 ≤ s1 ∧ s1 ≤ 7938 / 625) → (8 ≤ s2 ∧ s2 ≤ 7938 / 625) → (8 ≤ s3 ∧ s3 ≤ 7938 / 625) →
      (-(1469 / 625 : ℝ) ≤ d3 ∧ d3 ≤ 1469 / 625) →
      0 ≤ (s1 ^ 3 + s2 ^ 3 + s3 ^ 3 - s1 ^ 2 * s2 - s1 ^ 2 * s3 - s2 ^ 2 * s1 - s2 ^ 2 * s3 - s3 ^ 2
        * s1 - s3 ^ 2 * s2 + 3 * s1 * s2 * s3) +
          (d1 ^ 2 * (s2 + s3 - s1) + d2 ^ 2 * (s1 + s3 - s2) + d3 ^ 2 * (s1 + s2 - s3) - 2 * d1 * d2
            * d3) := by
    intro s1 s2 s3 d1 d2 d3 hs1 hs2 hs3 hd3
    have hS := hschur s1 s2 s3 (by linarith) (by linarith) (by linarith)
    have hquad : 0 ≤ 3 * d1 ^ 2 + 3 * d2 ^ 2 - 2 * d1 * d2 * d3 := by
      have hid : 3 * d1 ^ 2 + 3 * d2 ^ 2 - 2 * d1 * d2 * d3 =
          3 * (d1 - d2 * d3 / 3) ^ 2 + d2 ^ 2 * (3 - d3 ^ 2 / 3) := by ring
      rw [hid]
      have hsq : d3 ^ 2 ≤ (1469 / 625) ^ 2 := by nlinarith only [hd3.1, hd3.2]
      nlinarith only [hsq, sq_nonneg (d1 - d2 * d3 / 3), sq_nonneg d2]
    have h1' : 3 ≤ s2 + s3 - s1 := by linarith only [hs1.2, hs2.1, hs3.1]
    have h2' : 3 ≤ s1 + s3 - s2 := by linarith only [hs1.1, hs2.2, hs3.1]
    have h3' : 0 ≤ s1 + s2 - s3 := by linarith only [hs1.1, hs2.1, hs3.2]
    have m1 : d1 ^ 2 * 3 ≤ d1 ^ 2 * (s2 + s3 - s1) := mul_le_mul_of_nonneg_left h1' (sq_nonneg d1)
    have m2 : d2 ^ 2 * 3 ≤ d2 ^ 2 * (s1 + s3 - s2) := mul_le_mul_of_nonneg_left h2' (sq_nonneg d2)
    have m3 : 0 ≤ d3 ^ 2 * (s1 + s2 - s3) := mul_nonneg (sq_nonneg d3) h3'
    linarith only [hS, hquad, m1, m2, m3]
  have hpos := hbound (x1 + x4) (x2 + x5) (x3 + x6) (x1 - x4) (x2 - x5) (x3 - x6)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith,
      by linarith⟩
  have hid : (x1 + x4) * (x2 + x5) * (x3 + x6) - 4 * deltaX x1 x2 x3 x4 x5 x6 =
      ((x1 + x4) ^ 3 + (x2 + x5) ^ 3 + (x3 + x6) ^ 3 - (x1 + x4) ^ 2 * (x2 + x5) - (x1 + x4) ^ 2 *
        (x3 + x6) -
       (x2 + x5) ^ 2 * (x1 + x4) - (x2 + x5) ^ 2 * (x3 + x6) - (x3 + x6) ^ 2 * (x1 + x4) - (x3 + x6)
         ^ 2 * (x2 + x5) +
       3 * (x1 + x4) * (x2 + x5) * (x3 + x6)) +
      ((x1 - x4) ^ 2 * ((x2 + x5) + (x3 + x6) - (x1 + x4)) +
       (x2 - x5) ^ 2 * ((x1 + x4) + (x3 + x6) - (x2 + x5)) +
       (x3 - x6) ^ 2 * ((x1 + x4) + (x2 + x5) - (x3 + x6)) -
       2 * (x1 - x4) * (x2 - x5) * (x3 - x6)) := by
    unfold deltaX; ring
  have h12 : (x1 + x4) * (x2 + x5) ≤ (7938 / 625 : ℝ) * (7938 / 625) :=
    mul_le_mul (by linarith only [hx1.2, hx4.2]) (by linarith only [hx2.2, hx5.2]) (by linarith only
      [hx2.1, hx5.1]) (by norm_num)
  have hprod : (x1 + x4) * (x2 + x5) * (x3 + x6) ≤ 4 * 513 := by
    have hcub : (7938 / 625 : ℝ) * (7938 / 625) * (7938 / 625) ≤ 4 * 513 := by norm_num
    have hp1 : (x1 + x4) * (x2 + x5) * (x3 + x6) ≤ (7938 / 625 : ℝ) * (7938 / 625) * (7938 / 625) :=
      mul_le_mul h12 (by linarith only [hx3.2, hx6.2]) (by linarith only [hx3.1, hx6.1]) (by
        norm_num)
    linarith only [hp1, hcub]
  linarith only [hpos, hid, hprod]

theorem deltaY_le_513_260 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    deltaY y1 y2 y3 (63 / 25) y5 y6 ≤ 513 :=
  deltaX_le_513_box (sq_mem_252' h1) (sq_mem_252' h2) (sq_mem_252' h3) (by norm_num) (sq_mem_252'
    h5) (sq_mem_252' h6)

end Kepler.Nli.Tier1Diet.W64b5b
