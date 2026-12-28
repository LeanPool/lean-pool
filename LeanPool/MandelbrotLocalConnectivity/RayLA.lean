/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Schwarz
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-!
# Holomorphic maps to a half-plane and Harnack's inequality

Only Mathlib is used.
* `schwarz_half`: the Schwarz-Pick inequality at the center of a disk, for maps of the disk to the
  right half-plane;
* `harnack`: Harnack's inequality for a positive harmonic function `u` on the disk of radius `R`:
  `(R - d) u(z) ≤ (R + d) u(a)` and `(R - d) u(a) ≤ (R + d) u(z)` if `|z - a| = d < R`;
* `exists_log`: holomorphic logarithms on simply connected sets;
* `exists_pow_near_one`: a number of absolute value `1` has positive powers arbitrarily near to `1`.
-/

public section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped ComplexConjugate

namespace MLC.RayL

lemma add_conj_ne {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : b + conj a ≠ 0 := fun h => by
  have := congrArg re h; simp at this; linarith

lemma sub_le_add_conj {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : ‖b - a‖ ≤ ‖b + conj a‖ :=
  by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
  nlinarith [mul_pos ha hb]

/--
**Schwarz-Pick at the center**, for a holomorphic map from a disk to the right half-plane.
-/
theorem schwarz_half {F : ℂ → ℂ} {a z : ℂ} {R : ℝ} (hF : DifferentiableOn ℂ F (ball a R))
    (hp : ∀ w ∈ ball a R, 0 < (F w).re) (hz : z ∈ ball a R) :
    ‖F z - F a‖ ≤ ‖z - a‖ / R * ‖F z + conj (F a)‖ :=
  by
  have hR : 0 < R := pos_of_mem_ball hz
  have ha := hp a (mem_ball_self hR)
  let g : ℂ → ℂ := fun w => (F w - F a) / (F w + conj (F a))
  have hg : DifferentiableOn ℂ g (ball a R) :=
    (hF.sub_const _).div (hF.add_const _) fun w hw => add_conj_ne ha (hp w hw)
  have h0 : g a = 0 := by simp [g]
  have hm : MapsTo g (ball a R) (closedBall (g a) 1) := fun w hw =>
    by
    rw [h0, mem_closedBall_zero_iff, norm_div]
    exact div_le_one_of_le₀ (sub_le_add_conj ha (hp w hw)) (norm_nonneg _)
  have h1 := dist_le_div_mul_dist_of_mapsTo_ball hg hm hz
  rw [h0, dist_zero_right, dist_eq_norm, norm_div,
    div_le_iff₀ (norm_pos_iff.2 (add_conj_ne ha (hp z hz)))] at h1
  calc
    _ ≤ _ := h1
    _ = _ := by ring

lemma re_bounds {a b : ℂ} {d R : ℝ} (ha : 0 < a.re) (hb : 0 < b.re) (hd : 0 ≤ d)
    (hdR : d < R) (h : ‖b - a‖ ≤ d / R * ‖b + conj a‖) :
    (R - d) * b.re ≤ (R + d) * a.re ∧ (R - d) * a.re ≤ (R + d) * b.re :=
  by
  have hR : 0 < R := hd.trans_lt hdR
  have h1 : R * ‖b - a‖ ≤ d * ‖b + conj a‖ := by
    calc
      _ ≤ R * (d / R * ‖b + conj a‖) := by gcongr
      _ = _ := by field_simp
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply] at h2
  simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im] at h2
  have h3 : (R * (b.re - a.re)) ^ 2 ≤ (d * (b.re + a.re)) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hdR.le) (by linarith : 0 ≤ R + d))
        (mul_self_nonneg (b.im - a.im))]
  have h4 := sq_le_sq.1 h3
  rw [abs_of_nonneg (by positivity : 0 ≤ d * (b.re + a.re)), abs_le] at h4
  constructor <;> linarith [h4.1, h4.2]

/-- **Harnack's inequality** for positive harmonic functions on a disk. -/
theorem harnack {u : ℂ → ℝ} {a z : ℂ} {R : ℝ} (hu : HarmonicOnNhd u (ball a R))
    (hp : ∀ w ∈ ball a R, 0 < u w) (hz : z ∈ ball a R) :
    (R - ‖z - a‖) * u z ≤ (R + ‖z - a‖) * u a ∧ (R - ‖z - a‖) * u a ≤ (R + ‖z - a‖) * u z :=
  by
  obtain ⟨F, hF, he⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have ha := mem_ball_self (x := a) (pos_of_mem_ball hz)
  have hp' : ∀ w ∈ ball a R, 0 < (F w).re := fun w hw => by
    have : (F w).re = u w := he hw
    rw [this]; exact hp w hw
  have :=
    re_bounds (hp' a ha) (hp' z hz) (norm_nonneg (z - a)) (mem_ball_iff_norm.1 hz)
      (schwarz_half hF.differentiableOn hp' hz)
  rwa [show (F z).re = u z from he hz, show (F a).re = u a from he ha] at this

/-- a number of absolute value `1` has positive powers arbitrarily near to `1` -/
theorem exists_pow_near_one {l : ℂ} (hl : ‖l‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ‖l ^ n - 1‖ < ε :=
  by
  obtain ⟨x, -, φ, hφ, hx⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n : ℕ => l ^ n) fun n => by
      simp [hl]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx.cauchySeq ε hε
  have h1 := hN (N + 1) (by omega) N le_rfl
  have h2 : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  simp only [Function.comp, dist_eq_norm] at h1
  have h3 : l ^ φ (N + 1) - l ^ φ N = l ^ φ N * (l ^ (φ (N + 1) - φ N) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' h2.le, mul_one]
  rwa [h3, norm_mul, norm_pow, hl, one_pow, one_mul] at h1

/-- **Holomorphic logarithm** of a function without zeros on an open simply connected set.
-/
theorem exists_log {U : Set ℂ} (hU : IsOpen U) (hUc : IsSimplyConnected U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (h0 : ∀ z ∈ U, h z ≠ 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ z ∈ U, exp (G z) = h z :=
  by
  obtain ⟨G, hG, he⟩ :=
    exists_continuousOn_eqOn_exp_comp hUc hU hh.continuousOn
      (by rintro ⟨z, hz, e⟩; exact h0 z hz e)
  refine ⟨G, fun z hz => ?_, he⟩
  have hs := hasStrictDerivAt_exp (G z)
  have h1 := hs.hasStrictFDerivAt_equiv (exp_ne_zero _) |>.eventually_left_inverse
  have h2 : ∀ᶠ w in 𝓝 z, hs.localInverse exp _ (G z) (exp_ne_zero _) (h w) = G w :=
    by
    filter_upwards [(hG.continuousAt (hU.mem_nhds hz)).eventually h1, hU.mem_nhds hz] with w
      h3 h4
    rw [← he h4]; exact h3
  have h3 := (hs.to_localInverse (exp_ne_zero _)).hasDerivAt
  have h4 := h3.comp_of_eq z (hh.differentiableAt (hU.mem_nhds hz)).hasDerivAt (he hz)
  exact
    (h4.congr_of_eventuallyEq
        (h2.mono fun w hw => hw.symm)).differentiableAt.differentiableWithinAt

end MLC.RayL
