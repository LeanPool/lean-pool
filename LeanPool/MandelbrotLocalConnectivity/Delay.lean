/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit
public import LeanPool.MandelbrotLocalConnectivity.NearRatio
public import LeanPool.MandelbrotLocalConnectivity.DiskGeom

/-! # The delay along a chain, [Jas26b, Section 8]

At the center `c = ψ 0` of a component of period `n` put `Ω_s = {G_c < 2^{-s}}` (`Om`), let `D_i`
be the immediate basin of
`w_i = f^i(0)` (`basin`), and let `rad` be the conformal radius. Main results, all in `MLC.Delay`:

* `ups_half`: `υ(s+n) ≤ υ(s)/2`; `ups_phase`: `0 ≤ log (rad (Ω_s, w_i)/r_i) ≤ υ(s-n+i)`;
  `ups_decay`: the bound by halving;
* `V_zero`: `V_H(0) = 1/(2A)`; `delay_cardioid`: `A = 1`, `τ = 4` for the main cardioid;
* `lemma_6_1a`: the part `|A| σ_0 < 128` of Lemma 6.1(a), from the common boundary point of two
  basins;
* `lemma_8_3`, `lemma_8_3'`: Lemma 8.3 with (8.2);
* `delay_step`, `delay_step'`: `τ_H ≤ τ₋/k + C (1 + log τ₋ + log L) ≤ 3τ₋/4 + C log L`;
* `lemma_8_1`: `τ_H ≤ C_T log L` along a chain; `lemma_8_2`: (8.1).

All constants are chosen before `p`, the chain, its length, the component, `k`, `n` and the phase
`i`. They depend on `κ` and `C₁`, the
absolute constants of Theorem 2.1 and of (2.2), and on `ε_F` of Lemma 4.1.

Hypotheses.
* ACCEPTED: `Near.Schottky`, `FinOrb.CuspUniformization`, `FinOrb.GaussBonnet` (textbook; the last
  two only for Lemma 4.1),
  `OmegaRiemann` (Riemann mapping theorem for `Ω_s`), `CenterBasins` (Böttcher coordinates of the
  basins at a center), `BlaschkeModel`
  (the critical basin of an attracting cycle), `BoettcherMotion` (Böttcher coordinates near `∞`,
  holomorphic in `c`).
* NEW, in the structure `Sat`: Theorem 2.1, Lemma 5.3(a),(b) in the form (2.2), and the part of
  Lemma 5.2(a) that says that two
  immediate basins at a center have a common boundary point.

Differences in the proofs. (2.8) is obtained from the qualitative Schottky theorem, applied to
roots of `g` (`stepP`); the minimum
principle replaces Rouché's theorem. `sat_two` shows that the component of period two satisfies
`Sat`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Delay
open MLC.Near MLC.FinOrb MLC.Pick

section

/-! ## Transport of functions that omit `0` and `1`, (2.8) -/

/-- Holomorphic logarithm on a disk. -/
lemma exists_log_ball {q : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hq : DifferentiableOn ℂ q (ball a R)) (h0 : ∀ z ∈ ball a R, q z ≠ 0) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball a R) ∧ ∀ z ∈ ball a R, exp (l z) = q z :=
  by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hm : ∀ w ∈ ball (0 : ℂ) 1, a + R * w ∈ ball a R := fun w hw =>
    by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (by simpa using hw)
  have hm' : ∀ z ∈ ball a R, (z - a) / R ∈ ball (0 : ℂ) 1 := fun z hz =>
    by
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
    exact mem_ball_iff_norm.1 hz
  obtain ⟨l, -, hl, hle⟩ :=
    MLC.Koebe.exists_log (q := fun w => q (a + R * w)) (hq.comp (by fun_prop) hm)
      fun w hw => h0 _ (hm w hw)
  refine ⟨fun z => l ((z - a) / R) + log (q a), fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := (hl _ (hm' z hz)).differentiableAt
    exact
      ((h1.comp z (f := fun z => (z - a) / R) (by fun_prop)).add_const
          _).differentiableWithinAt
  · have h1 := hle _ (hm' z hz)
    have h2 : a + R * ((z - a) / R) = z := by field_simp; ring
    have h3 := h0 a (mem_ball_self hR)
    simp only [h2, mul_zero, add_zero] at h1
    rw [exp_add, h1, exp_log h3, div_mul_cancel₀ _ h3]

/-- `1 + |log |g||`, the quantity transported by (2.8). -/
noncomputable def U (z : ℂ) : ℝ := 1 + |Real.log ‖z‖|

lemma one_le_U (z : ℂ) : 1 ≤ U z := by unfold U; linarith [abs_nonneg (Real.log ‖z‖)]

/-- the one-sided quantity `1 + log⁺ |g|` -/
noncomputable def P (z : ℂ) : ℝ := 1 + max 0 (Real.log ‖z‖)

lemma one_le_P (z : ℂ) : 1 ≤ P z := by unfold P; linarith [le_max_left 0 (Real.log ‖z‖)]

lemma log_le_P (z : ℂ) : Real.log ‖z‖ ≤ P z := by unfold P; linarith [le_max_right 0 (Real.log ‖z‖)]

lemma U_eq (z : ℂ) : U z = max (P z) (P z⁻¹) :=
  by
  unfold U P
  rw [norm_inv, Real.log_inv]
  rcases le_total 0 (Real.log ‖z‖) with h | h
  · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (by linarith : -Real.log ‖z‖ ≤ 0),
      max_eq_left (by linarith)]
  · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (by linarith : 0 ≤ -Real.log ‖z‖),
      max_eq_right (by linarith)]

/-- **(2.8)** for one disk, one-sided: `1 + log⁺ |g|` grows at most by an absolute factor on the
disk of half the radius. This
linear form follows from the qualitative Schottky theorem, applied to a root of `g`. -/
lemma stepP (hS : Schottky) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (g : ℂ → ℂ) (a : ℂ) (ρ : ℝ), 0 < ρ →
    DifferentiableOn ℂ g (ball a ρ) → (∀ z ∈ ball a ρ, g z ≠ 0 ∧ g z ≠ 1) →
    ∀ z ∈ ball a (ρ / 2), P (g z) ≤ Λ * P (g a) := by
  obtain ⟨S, h⟩ := hS.disk (Real.exp 1)
  have hS1 : 1 ≤ max S 1 := le_max_right _ _
  have hlS := Real.log_nonneg hS1
  refine ⟨1 + 2 * Real.log (max S 1), by linarith, fun g a ρ hρ hg h01 z hz => ?_⟩
  obtain ⟨l, hl, hle⟩ := exists_log_ball hρ hg fun z hz => (h01 z hz).1
  have hP := one_le_P (g a)
  set m : ℕ := ⌈max 0 (Real.log ‖g a‖)⌉₊ + 1 with hm
  have hm1 : Real.log ‖g a‖ ≤ m := (le_max_right 0 _).trans ((Nat.le_ceil _).trans (by
      rw [hm]; push_cast; linarith))
  have hm2 : (m : ℝ) ≤ 2 * P (g a) := by
    have := (Nat.ceil_lt_add_one (le_max_left 0 (Real.log ‖g a‖))).le
    rw [hm]; push_cast; unfold P; linarith [le_max_left 0 (Real.log ‖g a‖)]
  have hm0 : (0 : ℝ) < m := by rw [hm]; positivity
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  -- the `m`-th root of `g` omits `0` and `1`
  have hpow : ∀ z ∈ ball a ρ, exp (l z / m) ^ m = g z := fun z hz => by
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hmc, hle z hz]
  have hnorm : ∀ z ∈ ball a ρ, Real.log ‖g z‖ = m * Real.log ‖exp (l z / m)‖ := fun z hz => by
    rw [← hpow z hz, norm_pow, Real.log_pow]
  have ha := mem_ball_self (x := a) hρ
  have hz' : z ∈ ball a ρ := ball_subset_ball (by linarith) hz
  have h1 := h (fun z => exp (l z / m)) a ρ hρ (hl.div_const _).cexp (fun z hz => ⟨exp_ne_zero _,
      fun h1 => by
    have := hpow z hz; rw [h1, one_pow] at this; exact (h01 z hz).2 this.symm⟩) (by
      rw [← Real.log_le_iff_le_exp (norm_pos_iff.2 (exp_ne_zero _))]
      rw [hnorm a ha] at hm1
      exact le_of_mul_le_mul_left (by linarith) hm0) z hz
  have h2 : Real.log ‖exp (l z / m)‖ ≤ Real.log (max S 1) :=
    Real.log_le_log (norm_pos_iff.2 (exp_ne_zero _)) (h1.trans (le_max_left _ _))
  have h3 : Real.log ‖g z‖ ≤ 2 * Real.log (max S 1) * P (g a) := by rw [hnorm z hz']; nlinarith
  have h4 : max 0 (Real.log ‖g z‖) ≤ 2 * Real.log (max S 1) * P (g a) := max_le (by positivity) h3
  rw [show P (g z) = 1 + max 0 (Real.log ‖g z‖) from rfl, add_mul, one_mul]; linarith

/--
**(2.8)** for one disk: `1 + |log |g||` changes at most by an absolute factor on the disk of half
the radius.
-/
lemma step (hS : Schottky) :
    ∃ Λ : ℝ,
      1 ≤ Λ ∧
        ∀ (g : ℂ → ℂ) (a : ℂ) (ρ : ℝ),
          0 < ρ →
            DifferentiableOn ℂ g (ball a ρ) →
              (∀ z ∈ ball a ρ, g z ≠ 0 ∧ g z ≠ 1) →
                ∀ z ∈ ball a (ρ / 2), U (g z) ≤ Λ * U (g a) :=
  by
  obtain ⟨Λ, hΛ, h⟩ := stepP hS
  refine ⟨Λ, hΛ, fun g a ρ hρ hg h01 z hz => ?_⟩
  have h1 := h g a ρ hρ hg h01 z hz
  have h2 :=
    h (fun z => (g z)⁻¹) a ρ hρ (hg.inv fun z hz => (h01 z hz).1)
      (fun z hz => ⟨inv_ne_zero (h01 z hz).1, by simpa using (h01 z hz).2⟩) z hz
  rw [U_eq, U_eq]
  exact
    max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)))
      (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)))

/--
(2.8) along a segment of bounded length, at a fixed distance from the boundary; one-sided.
-/
lemma along (hS : Schottky) (ρ ℓ : ℝ) (hρ : 0 < ρ) :
    ∃ Λ : ℝ,
      1 ≤ Λ ∧
        ∀ (g : ℂ → ℂ) (a b : ℂ),
          ‖b - a‖ ≤ ℓ →
            (∀ x ∈ segment ℝ a b,
                DifferentiableOn ℂ g (ball x ρ) ∧ ∀ z ∈ ball x ρ, g z ≠ 0 ∧ g z ≠ 1) →
              P (g b) ≤ Λ * P (g a) :=
  by
  obtain ⟨Λ, hΛ, h⟩ := stepP hS
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ℓ / ρ)
  refine ⟨Λ ^ (N + 1), one_le_pow₀ hΛ, fun g a b hab hg => ?_⟩
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  let x : ℕ → ℂ := fun j => a + ((j : ℝ) / (N + 1) : ℝ) • (b - a)
  have hx : ∀ j ≤ N + 1, x j ∈ segment ℝ a b := fun j hj =>
    by
    rw [segment_eq_image']
    refine ⟨(j : ℝ) / (N + 1), ⟨by positivity, ?_⟩, rfl⟩
    rw [div_le_one hN0]; exact_mod_cast hj
  have hstep : ∀ j, ‖x (j + 1) - x j‖ < ρ / 2 := fun j =>
    by
    have e : x (j + 1) - x j = ((1 : ℝ) / (N + 1) : ℝ) • (b - a) := by
      simp only [x]
      rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
      div_lt_div_iff₀ hN0 (by norm_num)]
    have h2 : 2 * ℓ < N * ρ := by rwa [div_lt_iff₀ hρ] at hN
    nlinarith
  have key : ∀ j ≤ N + 1, P (g (x j)) ≤ Λ ^ j * P (g a) := fun j => by
    induction j with
    | zero => intro _; simp [x]
    | succ j ih =>
      intro hj
      have h1 :=
        h g (x j) ρ hρ (hg _ (hx j (by omega))).1 (hg _ (hx j (by omega))).2 (x (j + 1))
          (by rw [mem_ball_iff_norm]; exact hstep j)
      calc
        _ ≤ Λ * (Λ ^ j * P (g a)) :=
          h1.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith))
        _ = _ := by ring
  have h1 := key (N + 1) le_rfl
  have : x (N + 1) = b := by simp only [x]; push_cast; rw [div_self hN0.ne', one_smul]; ring
  rwa [this] at h1

/--
(2.8) on a punctured disk, along the radius from `ζ/2` to the unit point `ζ`, in both directions.
The factor is a power of
`1/δ`: the segment has hyperbolic length `O(1 + log (1/δ))`. -/
lemma radial (hS : Schottky) :
    ∃ (C : ℝ) (E : ℕ),
      1 ≤ C ∧
        ∀ (δ : ℝ) (g : ℂ → ℂ) (ζ : ℂ),
          0 < δ →
            δ ≤ 1 / 8 →
              ‖ζ‖ = 1 →
                (∀ z : ℂ,
                    z ≠ 0 → ‖z‖ < 1 + δ → DifferentiableAt ℂ g z ∧ g z ≠ 0 ∧ g z ≠ 1) →
                  U (g ζ) ≤ C * (1 / δ) ^ E * U (g (ζ / 2)) ∧
                    U (g (ζ / 2)) ≤ C * (1 / δ) ^ E * U (g ζ) :=
  by
  obtain ⟨Λ, hΛ, h⟩ := step hS
  have hΛ0 : 0 < Λ := by linarith
  have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  obtain ⟨E, hE⟩ := exists_nat_ge (Real.log Λ / Real.log (4 / 3))
  refine
    ⟨Λ, E, hΛ, fun δ g ζ hδ hδ8 hζ hg => ?_⟩
  -- one step between `t` and `t'`
  have hst :
    ∀ t t' : ℝ,
      1 / 2 ≤ t → t ≤ 1 → |t' - t| ≤ (1 + δ - t) / 3 → U (g (t' * ζ)) ≤ Λ * U (g (t * ζ)) :=
    by
    intro t t' ht ht1 htt
    have hsub : ∀ z ∈ ball ((t : ℂ) * ζ) (0.7 * (1 + δ - t)), z ≠ 0 ∧ ‖z‖ < 1 + δ :=
      fun z hz => by
      rw [mem_ball_iff_norm] at hz
      have hn : ‖(t : ℂ) * ζ‖ = t := by
        rw [norm_mul, hζ, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
      constructor
      · rintro rfl
        rw [zero_sub, norm_neg, hn] at hz; linarith
      · have := norm_add_le (z - t * ζ) (t * ζ)
        rw [sub_add_cancel, hn] at this; linarith
    refine
      h g (t * ζ) (0.7 * (1 + δ - t)) (by linarith)
        (fun z hz => (hg z (hsub z hz).1 (hsub z hz).2).1.differentiableWithinAt)
        (fun z hz => (hg z (hsub z hz).1 (hsub z hz).2).2) _ ?_
    rw [mem_ball_iff_norm, ← sub_mul, norm_mul, hζ, mul_one, ← ofReal_sub, norm_real,
      Real.norm_eq_abs]
    linarith
  have key :
    ∀ (i : ℕ) (t : ℝ),
      1 / 2 ≤ t →
        t ≤ 1 →
          (1 / 2 + δ) * (3 / 4) ^ i ≤ 1 + δ - t →
            U (g (t * ζ)) ≤ Λ ^ i * U (g ((1 / 2 : ℝ) * ζ)) ∧
              U (g ((1 / 2 : ℝ) * ζ)) ≤ Λ ^ i * U (g (t * ζ)) :=
    by
    intro i
    induction i with
    | zero =>
      intro t ht _ h1
      have : t = 1 / 2 := by rw [pow_zero, mul_one] at h1; linarith
      subst this; simp
    | succ i ih =>
      intro t ht ht1 h1
      set t' := max (1 / 2) (t - (1 + δ - t) / 3) with ht'
      have h2 : 1 / 2 ≤ t' := le_max_left _ _
      have h3 : t - (1 + δ - t) / 3 ≤ t' := le_max_right _ _
      have h4 : t' ≤ t := max_le ht (by linarith)
      have h5 : (1 / 2 + δ) * (3 / 4) ^ i ≤ 1 + δ - t' :=
        by
        rcases max_cases (1 / 2) (t - (1 + δ - t) / 3) with ⟨h6, -⟩ | ⟨h6, -⟩
        · rw [ht', h6]
          have : (3 / 4 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        · rw [ht', h6]; rw [pow_succ] at h1; linarith
      obtain ⟨a1, a2⟩ := ih t' h2 (h4.trans ht1) h5
      have b1 := hst t' t h2 (h4.trans ht1) (by rw [abs_le]; constructor <;> linarith)
      have b2 := hst t t' ht ht1 (by rw [abs_le]; constructor <;> linarith)
      constructor
      · calc
          _ ≤ Λ * (Λ ^ i * U (g ((1 / 2 : ℝ) * ζ))) :=
            b1.trans (mul_le_mul_of_nonneg_left a1 hΛ0.le)
          _ = _ := by ring
      · calc
          _ ≤ Λ ^ i * (Λ * U (g (t * ζ))) :=
            a2.trans (mul_le_mul_of_nonneg_left b2 (by positivity))
          _ = _ := by
            ring
  -- the number of steps
  set N := ⌈Real.log (1 / δ) / Real.log (4 / 3)⌉₊
  have hlδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hN1 : Real.log (1 / δ) ≤ N * Real.log (4 / 3) := by
    have := Nat.le_ceil (Real.log (1 / δ) / Real.log (4 / 3));
    rwa [div_le_iff₀ hl43] at this
  have hN2 : (N : ℝ) ≤ Real.log (1 / δ) / Real.log (4 / 3) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : 1 / δ ≤ (4 / 3) ^ N := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]; exact hN1
  have h2 : (1 / 2 + δ) * (3 / 4) ^ N ≤ 1 + δ - 1 :=
    by
    have h3 : (3 / 4 : ℝ) ^ N = ((4 / 3) ^ N)⁻¹ := by rw [← inv_pow]; norm_num
    have h4 : (3 / 4 : ℝ) ^ N ≤ δ := by
      rw [h3]; refine inv_le_of_inv_le₀ hδ ?_; rwa [← one_div]
    have : (0 : ℝ) ≤ (3 / 4) ^ N := by positivity
    nlinarith
  have h3 : Λ ^ N ≤ Λ * (1 / δ) ^ E :=
    by
    have hlΛ := Real.log_nonneg hΛ
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul hΛ0.ne' (by positivity), Real.log_pow, Real.log_pow]
    have h5 : Real.log Λ / Real.log (4 / 3) * Real.log (1 / δ) ≤ E * Real.log (1 / δ) :=
      mul_le_mul_of_nonneg_right hE hlδ
    calc
      (N : ℝ) * Real.log Λ ≤ (Real.log (1 / δ) / Real.log (4 / 3) + 1) * Real.log Λ :=
        mul_le_mul_of_nonneg_right hN2 hlΛ
      _ = Real.log Λ + Real.log Λ / Real.log (4 / 3) * Real.log (1 / δ) := by ring
      _ ≤ _ := by linarith
  obtain ⟨a1, a2⟩ := key N 1 (by norm_num) le_rfl h2
  have e1 : ((1 : ℝ) : ℂ) * ζ = ζ := by simp
  have e2 : ((1 / 2 : ℝ) : ℂ) * ζ = ζ / 2 := by push_cast; ring
  rw [e1, e2] at a1 a2
  exact
    ⟨a1.trans (mul_le_mul_of_nonneg_right h3 (by linarith [one_le_U (g (ζ / 2))])),
      a2.trans (mul_le_mul_of_nonneg_right h3 (by linarith [one_le_U (g ζ)]))⟩

/-- A function `q` with `q(0) = 0` that has no other zero and omits `1` is bounded on smaller
disks: the branch of `log (1 - q)`
that vanishes at `0` omits `±2πi`. The bound does not depend on `q`. -/
lemma omit_bound (hS : Schottky) {R' R : ℝ} (hR' : 0 < R') (hR : R' < R) : ∃ C : ℝ,
    0 < C ∧ ∀ q : ℂ → ℂ,
    DifferentiableOn ℂ q (ball 0 R) → q 0 = 0 → (∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → q z ≠ 0)
        → (∀ z ∈ ball (0 : ℂ) R, q z ≠ 1) →
    ∀ z ∈ ball (0 : ℂ) R', ‖q z‖ ≤ C * ‖z‖ := by
  obtain ⟨S, h⟩ := hS.along 1 (R - R') R' (by linarith)
  set K := Real.exp (2 * π * (2 * |S| + 1)) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K / R', by positivity, fun q hq h0 hne h1 => ?_⟩
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (by linarith)
  obtain ⟨l, hl, hle⟩ := exists_log_ball (by linarith : 0 < R) (q := fun z => 1 - q z)
      (hq.const_sub 1)
    fun z hz => sub_ne_zero.2 (h1 z hz).symm
  -- normalize the branch
  have hle0 : exp (l 0) = 1 := by rw [hle 0 h00, h0, sub_zero]
  set L : ℂ → ℂ := fun z => l z - l 0 with hL
  have hLe : ∀ z ∈ ball (0 : ℂ) R, exp (L z) = 1 - q z := fun z hz => by
    rw [hL]; simp only; rw [exp_sub, hle0, div_one, hle z hz]
  have hL0 : L 0 = 0 := sub_self _
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have homit : ∀ z ∈ ball (0 : ℂ) R, ∀ m : ℤ, m ≠ 0 → L z ≠ m * (2 * π * I) := by
    intro z hz m hm he
    have h3 : exp (L z) = 1 := by rw [he]; exact exp_int_mul_two_pi_mul_I m
    have h4 : q z = 0 := by have := hLe z hz; rw [h3] at this; linear_combination this
    have h5 : z = 0 := by by_contra h5; exact hne z hz h5 h4
    rw [h5, hL0] at he
    exact mul_ne_zero (by exact_mod_cast hm) h2pi he.symm
  -- `(L/(2πi) + 1)/2` omits `0` and `1`
  set g : ℂ → ℂ := fun z => (L z / (2 * π * I) + 1) / 2 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 R) := ((((hl.sub_const _).div_const _).add_const
      _).div_const _)
  have hg01 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 ∧ g z ≠ 1 := fun z hz => by
    constructor
    · intro he
      refine homit z hz (-1) (by norm_num) ?_
      have h3 : L z / (2 * π * I) = -1 := by simp only [hg] at he; linear_combination 2 * he
      rw [div_eq_iff h2pi] at h3; rw [h3]; push_cast; ring
    · intro he
      refine homit z hz 1 (by norm_num) ?_
      have h3 : L z / (2 * π * I) = 1 := by simp only [hg] at he; linear_combination 2 * he
      rw [div_eq_iff h2pi] at h3; rw [h3]; push_cast; ring
  have hqb : ∀ z ∈ ball (0 : ℂ) R', ‖q z‖ ≤ K := by
    intro z hz
    have hz1 : ‖z‖ < R' := by simpa using hz
    have h3 := h g 0 z (by simpa using hz1.le) (fun x hx => ?_) (by simp only [hg, hL0]; norm_num)
    · have h4 : L z = (2 * g z - 1) * (2 * π * I) := by simp only [hg]; field_simp; ring
      have h5 : ‖L z‖ ≤ 2 * π * (2 * |S| + 1) := by
        rw [h4, norm_mul]
        have h6 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp
        have h7 : ‖2 * g z - 1‖ ≤ 2 * |S| + 1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_one, Complex.norm_ofNat]; linarith [le_abs_self S]
        rw [h6, mul_comm]; have := Real.pi_pos; gcongr
      have h8 : q z = 1 - exp (L z) := by rw [hLe z (ball_subset_ball hR.le hz)]; ring
      rw [h8, hK, add_comm]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_exp]
      gcongr
      exact (re_le_norm _).trans h5
    · have hx1 : ‖x‖ ≤ ‖z‖ := by
        have := (convex_closedBall (0 : ℂ) ‖z‖).segment_subset (by simp) (by simp) hx
        simpa using this
      have hsub : ball x (R - R') ⊆ ball 0 R := fun w hw => by
        rw [mem_ball_iff_norm] at hw
        have := norm_add_le (w - x) x
        rw [sub_add_cancel] at this
        rw [mem_ball_zero_iff]; linarith
      exact ⟨hgd.mono hsub, fun w hw => hg01 w (hsub hw)⟩
  intro z hz
  have h3 := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K) (hq.mono (ball_subset_ball hR.le))
    (fun w hw => by rw [mem_closedBall, h0, dist_zero_right]; exact hqb w hw) hz
  rwa [h0, dist_zero_right, dist_zero_right] at h3

end

section

/-! ## Conformal radius -/

/--
The conformal radius `rad (U, w)`, as the largest `|h'(0)|` for holomorphic `h : 𝔻 → U` with `h(0)
= w`. If `U` has a
Riemann map this is the usual definition, `RiemannMap.rad_eq`. -/
noncomputable def rad (U : Set ℂ) (w : ℂ) : ℝ :=
  sSup
    {r |
      ∃ h : ℂ → ℂ,
        DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) U ∧ h 0 = w ∧ r = ‖deriv h 0‖}

/-- `φ` is a conformal map of `𝔻` onto `U` with `φ(0) = w`. -/
structure RiemannMap (φ : ℂ → ℂ) (U : Set ℂ) (w : ℂ) : Prop where
  diff : DifferentiableOn ℂ φ (ball 0 1)
  inj : InjOn φ (ball 0 1)
  image : φ '' ball 0 1 = U
  zero : φ 0 = w

namespace RiemannMap
variable {φ : ℂ → ℂ} {U : Set ℂ} {w : ℂ}

lemma maps (H : RiemannMap φ U w) : MapsTo φ (ball 0 1) U := H.image ▸ mapsTo_image _ _

lemma mem (H : RiemannMap φ U w) : w ∈ U := H.zero ▸ H.maps (mem_ball_self one_pos)

lemma pos (H : RiemannMap φ U w) : 0 < ‖deriv φ 0‖ :=
  norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball H.diff H.inj (mem_ball_self one_pos))

/-- a map into `U` factors through the Riemann map -/
lemma lift (H : RiemannMap φ U w) {h : ℂ → ℂ} {R : ℝ} (hh : DifferentiableOn ℂ h (ball 0 R))
    (hm : MapsTo h (ball 0 R) U) (h0 : h 0 = w) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 R) ∧
        MapsTo g (ball 0 R) (ball 0 1) ∧ g 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) R, φ (g z) = h z :=
  by
  have hU : ∀ z ∈ ball (0 : ℂ) R, h z ∈ φ '' ball 0 1 := fun z hz => H.image ▸ hm hz
  set ι := Function.invFunOn φ (ball 0 1)
  have h1 : ∀ z ∈ ball (0 : ℂ) R, φ (ι (h z)) = h z := fun z hz =>
    Function.invFunOn_eq (hU z hz)
  have h2 : ∀ z ∈ ball (0 : ℂ) R, ι (h z) ∈ ball (0 : ℂ) 1 := fun z hz =>
    Function.invFunOn_mem (hU z hz)
  refine ⟨fun z => ι (h z), fun z hz => ?_, h2, ?_, h1⟩
  · have h3 :=
      MLC.Chart.hasDerivAt_invFunOn isOpen_ball H.diff H.inj (h2 z hz)
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball H.diff H.inj (h2 z hz))
    rw [h1 z hz] at h3
    exact h3.differentiableAt.comp_differentiableWithinAt z (hh z hz)
  · change ι (h 0) = 0
    rw [h0, ← H.zero]; exact H.inj.leftInvOn_invFunOn (mem_ball_self one_pos)

/-- Schwarz's lemma -/
lemma deriv_le (H : RiemannMap φ U w) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hm : MapsTo h (ball 0 1) U) (h0 : h 0 = w) : ‖deriv h 0‖ ≤ ‖deriv φ 0‖ :=
  by
  obtain ⟨g, hg, hgm, hg0, hgh⟩ := H.lift hh hm h0
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 : HasDerivAt h (deriv φ 0 * deriv g 0) 0 :=
    by
    have h2 := (H.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    rw [← hg0] at h2
    have h3 := h2.comp 0 (hg.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    rw [hg0] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h00] with z hz using (hgh z hz).symm
  rw [h1.deriv, norm_mul]
  refine
    mul_le_of_le_one_right (norm_nonneg _)
      (norm_deriv_le_one_of_mapsTo_ball hg (fun z hz => ?_) one_pos)
  rw [hg0]; exact ball_subset_closedBall (hgm hz)

lemma isGreatest (H : RiemannMap φ U w) :
    IsGreatest
      {r |
        ∃ h : ℂ → ℂ,
          DifferentiableOn ℂ h (ball 0 1) ∧
            MapsTo h (ball 0 1) U ∧ h 0 = w ∧ r = ‖deriv h 0‖}
      ‖deriv φ 0‖ :=
  ⟨⟨φ, H.diff, H.maps, H.zero, rfl⟩, by rintro _ ⟨h, h1, h2, h3, rfl⟩; exact H.deriv_le h1 h2 h3⟩

/-- the extremal definition agrees with the usual one -/
lemma rad_eq (H : RiemannMap φ U w) : rad U w = ‖deriv φ 0‖ := H.isGreatest.csSup_eq

lemma rad_pos (H : RiemannMap φ U w) : 0 < rad U w := H.rad_eq ▸ H.pos

/-- Schwarz's lemma for maps between domains -/
lemma rad_mul_le {V : Set ℂ} {χ : ℂ → ℂ} {w' : ℂ} (H : RiemannMap φ U w)
    (H' : RiemannMap χ V w') {F : ℂ → ℂ} {d : ℂ} (hF : Differentiable ℂ F)
    (hm : MapsTo F U V) (h0 : F w = w') (hd : HasDerivAt F d w) :
    ‖d‖ * rad U w ≤ rad V w' :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [H.rad_eq, H'.rad_eq]
  have h1 :=
    H'.deriv_le (h := F ∘ φ) (hF.comp_differentiableOn H.diff) (hm.comp H.maps)
      (by rw [Function.comp_apply, H.zero, h0])
  rw [← H.zero] at hd
  rwa [(hd.comp 0 (H.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt).deriv,
    norm_mul] at h1

/-- monotonicity -/
lemma rad_mono {V : Set ℂ} {χ : ℂ → ℂ} (H : RiemannMap φ U w) (H' : RiemannMap χ V w)
    (h : U ⊆ V) : rad U w ≤ rad V w :=
  by
  have := H.rad_mul_le H' (F := id) differentiable_id h rfl (hasDerivAt_id w)
  simpa using this

/-- Schwarz's lemma for a map with a double zero -/
lemma double (H : RiemannMap φ U w) {h : ℂ → ℂ} {A : ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hm : MapsTo h (ball 0 1) U) (h0 : h 0 = w) (hA : Tendsto (fun z => (h z - w) / z ^ 2) (𝓝[≠]
        0) (𝓝 A)) :
    ‖A‖ ≤ ‖deriv φ 0‖ := by
  obtain ⟨g, hg, hgm, hg0, hgh⟩ := H.lift hh hm h0
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ∈ ball (0 : ℂ) 1 :=
    (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (isOpen_ball.mem_nhds h00)))
  -- `h' (0) = 0`, so `g' (0) = 0`
  have hd0 : HasDerivAt h 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 : Tendsto (fun z : ℂ => (h z - w) / z ^ 2 * z) (𝓝[≠] 0) (𝓝 (A * 0)) :=
      hA.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with z hz
    have := hz.1
    rw [slope_def_field, h0, sub_zero]; field_simp
  have hgd := (hg.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hg' : deriv g 0 = 0 := by
    have h2 := (H.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    rw [← hg0] at h2
    have h3 := h2.comp 0 hgd
    have h4 : HasDerivAt h (deriv φ (g 0) * deriv g 0) 0 := by
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h00] with z hz using (hgh z hz).symm
    have h5 := h4.unique hd0
    rw [hg0] at h5
    exact (mul_eq_zero.1 h5).resolve_left (norm_pos_iff.1 H.pos)
  have hg2 : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ ‖z‖ ^ 2 := fun z hz => by
    have h1 := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) (R₂ := 1) hg
      (fun z hz => by rw [hg0]; exact ball_subset_closedBall (hgm hz)) (by
        have := hgd.isLittleO
        rw [hg'] at this
        simp only [smul_zero, sub_zero] at this
        simpa using this.norm_right) hz
    simpa [hg0] using h1
  -- compare with the growth theorem
  have hlim : Tendsto (fun z : ℂ => ‖deriv φ 0‖ / (1 - ‖z‖ ^ 2) ^ 2) (𝓝[≠] 0) (𝓝 ‖deriv φ 0‖) := by
    have h1 : Tendsto (fun z : ℂ => ‖deriv φ 0‖ / (1 - ‖z‖ ^ 2) ^ 2) (𝓝 0) (𝓝 (‖deriv φ 0‖ / (1 -
        ‖(0 : ℂ)‖ ^ 2) ^ 2)) :=
      tendsto_const_nhds.div ((by fun_prop : Continuous fun z : ℂ => (1 - ‖z‖ ^ 2) ^ 2).tendsto 0)
          (by simp)
    simpa using h1.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine le_of_tendsto_of_tendsto hA.norm hlim ?_
  filter_upwards [hne] with z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz.2
  have h1 := MLC.Koebe.growth H.diff H.inj (z := g z) (by simpa using hgm hz.2)
  rw [hgh z hz.2, H.zero] at h1
  have h2 := hg2 z hz.2
  have h3 : 0 < ‖z‖ := norm_pos_iff.2 hz.1
  have h4 : ‖z‖ ^ 2 < 1 := by nlinarith
  have h5 := H.pos
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
  calc _ ≤ ‖deriv φ 0‖ * ‖g z‖ / (1 - ‖g z‖) ^ 2 := h1
    _ ≤ ‖deriv φ 0‖ * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
        have : 0 < 1 - ‖z‖ ^ 2 := by linarith
        gcongr
    _ = _ := by ring

/-- a disk in `U` -/
lemma le_rad (H : RiemannMap φ U w) {R : ℝ} (hR : 0 < R) (h : ball w R ⊆ U) : R ≤ rad U w := by
  rw [H.rad_eq]
  have h1 := H.deriv_le (h := fun z => w + R * z) (by fun_prop) (fun z hz => h (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (by simpa using hz))) (by simp)
  have h2 : HasDerivAt (fun z : ℂ => w + R * z) R 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)).const_add w
  rwa [h2.deriv, norm_real, Real.norm_of_nonneg hR.le] at h1

/-- Koebe's quarter theorem -/
lemma rad_le (H : RiemannMap φ U w) {y : ℂ} (hy : y ∉ U) : rad U w ≤ 4 * ‖y - w‖ := by
  rw [H.rad_eq]
  by_contra! h1
  refine hy (H.image ▸ MLC.Chart.Koebe.quarter_unit MLC.koebe H.diff H.inj ?_)
  rw [mem_ball_iff_norm, H.zero]; linarith

end RiemannMap

end

section

/-! ## The domains `Ω_s` and the basins at a center -/

/-- `Ω_s = {G_c < 2^{-s}}` -/
def Om (c : ℂ) (s : ℝ) : Set ℂ := {z | Gr c z < (2 : ℝ) ^ (-s)}

lemma mem_Om {c z : ℂ} {s : ℝ} : z ∈ Om c s ↔ Gr c z < (2 : ℝ) ^ (-s) := Iff.rfl

/--
`D_i`, the immediate basin of `w_i = f^i(0)` at a center: the component of the interior of `K_c`
that contains `w_i`.
-/
noncomputable def basin (c : ℂ) (i : ℕ) : Set ℂ :=
  connectedComponentIn (interior {z | Gr c z = 0}) ((f c)^[i] 0)

/--
**PROVED** (`CoverFacts.omegaRiemann`; textbook: maximum principle for `G_c`, Riemann mapping
theorem). If `0 ∈ K_c`, then
`Ω_s` is a simply connected bounded domain (a Jordan domain), so it has a Riemann map based at any
of its points.
-/
def OmegaRiemann : Prop :=
  ∀ (c : ℂ), Gr c 0 = 0 → ∀ (s : ℝ), ∀ w ∈ Om c s, ∃ φ, RiemannMap φ (Om c s) w

/--
**PROVED** (`CoverFacts.centerBasins`; Böttcher's theorem for a superattracting cycle, [Mil90,
Theorem 6.7]; Douady-Hubbard). If `0` is
periodic of period `n`, the immediate basins `D_i` have conformal coordinates `b_i`, with inverses
`B_i`, in which `f : D_i → D_{i+1}`
is `b ↦ b` for `i ≠ 0` and `b ↦ b²` for `i = 0`. This is Lemma 5.1(a) of the paper at a center.
-/
def CenterBasins : Prop :=
  ∀ (c : ℂ) (n : ℕ),
    IsCycle c n 0 0 →
      ∃ B : ℕ → ℂ → ℂ,
        ∀ i < n,
          RiemannMap (B i) (basin c i) ((f c)^[i] 0) ∧
            ∀ z ∈ ball (0 : ℂ) 1, f c (B i z) = B ((i + 1) % n) (if i = 0 then z ^ 2 else z)

/-- `υ(s) = log (rad (Ω_s, 0) / r_0)` -/
noncomputable def ups (c : ℂ) (s : ℝ) : ℝ := Real.log (rad (Om c s) 0 / rad (basin c 0) 0)

/-- the delay `τ_H`: the least integer `τ ≥ 4` with `υ(τ n) ≤ log 2` -/
noncomputable def delay (c : ℂ) (n : ℕ) : ℕ := sInf {t : ℕ | 4 ≤ t ∧ ups c (t * n) ≤ Real.log 2}

/-- the coefficient `A` in `F(z) = A z² + …`, see `lead_lim` -/
noncomputable def lead (c : ℂ) (n : ℕ) : ℂ := deriv (f c)^[n - 1] c

lemma Gr_continuous (c : ℂ) : Continuous (Gr c) :=
  by
  have h1 : ∀ j : ℕ, Continuous fun z => Lp ((f c)^[j] z) / 2 ^ j := fun j =>
    by
    unfold Lp
    refine
      Continuous.div_const
        (Continuous.log ?_ fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne') _
    exact continuous_const.max ((differentiable_f c).continuous.iterate j).norm
  refine
    TendstoUniformly.continuous (F := fun (j : ℕ) z => Lp ((f c)^[j] z) / 2 ^ j) (p :=
      atTop) ?_ (Frequently.of_forall h1)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h2 : Tendsto (fun j : ℕ => Real.log (1 + ‖c‖) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [h2.eventually_lt_const hε] with j hj z
  have := dist_le_of_le_geometric_two_of_tendsto (Gr_dist c z) (Gr_tendsto c z) j
  rw [dist_comm]; exact this.trans_lt hj

lemma isOpen_Om (c : ℂ) (s : ℝ) : IsOpen (Om c s) := isOpen_lt (Gr_continuous c) continuous_const

variable {c : ℂ} {n : ℕ}

lemma iter_zero_ne (hc : IsCycle c n 0 0) {j : ℕ} (h0 : 0 < j) (hj : j < n) :
    (f c)^[j] 0 ≠ 0 := fun h =>
  by
  have h1 : Function.IsPeriodicPt (f c) j 0 := h
  have := h1.minimalPeriod_le h0
  rw [hc.per] at this; omega

lemma orbit_bdd (hc : IsCycle c n 0 0) : Gr c 0 = 0 :=
  Gr_eq_zero ((cyc c n 0).finite_toSet.isBounded.subset (by rintro _ ⟨j, rfl⟩; exact hc.mem j))

lemma orbit_Gr (hc : IsCycle c n 0 0) (i : ℕ) : Gr c ((f c)^[i] 0) = 0 := by
  rw [Gr_iter, orbit_bdd hc, mul_zero]

lemma iter_pred (hn : 0 < n) (z : ℂ) : (f c)^[n] z = (f c)^[n - 1] (z ^ 2 + c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Function.iterate_succ_apply]; rfl

lemma lead_ne (hc : IsCycle c n 0 0) : lead c n ≠ 0 := by
  rw [lead, (iter_deriv c c _).deriv, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  have h1 := iter_zero_ne hc (j := j + 1) (by omega) (by omega)
  rw [Function.iterate_succ_apply] at h1
  have h2 : f c 0 = c := by simp [f]
  rw [h2] at h1
  exact mul_ne_zero two_ne_zero h1

/-- `F(z) = A z² + o(z²)` -/
lemma lead_lim (hc : IsCycle c n 0 0) :
    Tendsto (fun z => (f c)^[n] z / z ^ 2) (𝓝[≠] 0) (𝓝 (lead c n)) :=
  by
  have h1 : HasDerivAt (f c)^[n - 1] (lead c n) c :=
    (((differentiable_f c).iterate (n - 1)) c).hasDerivAt
  have h2 := hasDerivAt_iff_tendsto_slope.1 h1
  have h3 : Tendsto (fun z : ℂ => z ^ 2 + c) (𝓝[≠] 0) (𝓝[≠] c) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun z : ℂ => z ^ 2 + c := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  refine (h2.comp h3).congr fun z => ?_
  have h4 : (f c)^[n - 1] c = 0 :=
    by
    have := iter_pred (c := c) hc.pos 0
    rw [hc.fix] at this; simpa using this.symm
  rw [Function.comp_apply, slope_def_field, h4, sub_zero, add_sub_cancel_right, ←
    iter_pred hc.pos]

lemma maps_Om (c : ℂ) (j : ℕ) (s : ℝ) : MapsTo (f c)^[j] (Om c s) (Om c (s - j)) := fun z hz => by
  rw [mem_Om] at hz ⊢
  rw [Gr_iter, neg_sub, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_natCast]
  exact mul_lt_mul_of_pos_left hz (by positivity)

lemma zero_mem_Om (hc : IsCycle c n 0 0) (i : ℕ) (s : ℝ) : (f c)^[i] 0 ∈ Om c s := by
  rw [mem_Om, orbit_Gr hc]; positivity

lemma basin_sub_Om (c : ℂ) (i : ℕ) (s : ℝ) : basin c i ⊆ Om c s := fun z hz => by
  have h1 : Gr c z = 0 := interior_subset (connectedComponentIn_subset _ _ hz)
  rw [mem_Om, h1]; positivity

/-- the derivative of `f^{n-i}` at `w_i` -/
noncomputable def dd (c : ℂ) (n i : ℕ) : ℂ := deriv (f c)^[n - i] ((f c)^[i] 0)

/-- iterating the conjugacy of `CenterBasins` -/
lemma basins_iter (hB : CenterBasins) (hc : IsCycle c n 0 0) :
    ∃ B : ℕ → ℂ → ℂ,
      (∀ i < n, RiemannMap (B i) (basin c i) ((f c)^[i] 0)) ∧
        (∀ i, 0 < i → i < n → ∀ z ∈ ball (0 : ℂ) 1, (f c)^[n - i] (B i z) = B 0 z) ∧
          ∀ z ∈ ball (0 : ℂ) 1, (f c)^[n] (B 0 z) = B 0 (z ^ 2) :=
  by
  obtain ⟨B, h⟩ := hB c n hc
  have hn := hc.pos
  have hit :
    ∀ i,
      0 < i →
        ∀ j,
          i + j ≤ n → i < n → ∀ z ∈ ball (0 : ℂ) 1, (f c)^[j] (B i z) = B ((i + j) % n) z :=
    by
    intro i hi j
    induction j with
    | zero => intro _ hin z _; simp [Nat.mod_eq_of_lt hin]
    | succ j ih =>
      intro hj hin z hz
      rw [Function.iterate_succ_apply', ih (by omega) hin z hz,
        Nat.mod_eq_of_lt (by omega : i + j < n), (h (i + j) (by omega)).2 z hz,
        ite_eq_right (by omega), add_assoc]
  refine ⟨B, fun i hi => (h i hi).1, fun i hi hin z hz => ?_, fun z hz => ?_⟩
  · rw [hit i hi (n - i) (by omega) hin z hz, Nat.add_sub_cancel' hin.le, Nat.mod_self]
  · have hz2 : z ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _)
          hz two_ne_zero
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply, (h 0 hn).2 z hz, ite_eq_left rfl]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · rw [zero_add, Nat.mod_eq_of_lt (by omega),
        hit 1 one_pos m (by omega) (by omega) _ hz2]
      simp [Nat.add_comm]

/-- the conformal radii at a center: `r_0 = 1/|A|` and `|(f^{n-i})'(w_i)| r_i = r_0` -/
lemma radii (hB : CenterBasins) (hc : IsCycle c n 0 0) :
    ‖lead c n‖ * rad (basin c 0) 0 = 1 ∧
      0 < rad (basin c 0) 0 ∧
        (∃ φ, RiemannMap φ (basin c 0) 0) ∧
          ∀ i,
            0 < i →
              i < n →
                ‖dd c n i‖ * rad (basin c i) ((f c)^[i] 0) = rad (basin c 0) 0 ∧
                  ∃ φ, RiemannMap φ (basin c i) ((f c)^[i] 0) :=
  by
  obtain ⟨B, h, hit, hF⟩ := basins_iter hB hc
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn := hc.pos
  have H0 := h 0 hn
  have hz0 : B 0 0 = 0 := H0.zero
  have hne := norm_pos_iff.1 H0.pos
  refine ⟨?_, H0.rad_pos, ⟨_, H0⟩, fun i hi hin => ⟨?_, _, h i hin⟩⟩
  · -- compare the coefficients of `z²`
    set b := deriv (B 0) 0
    have hd : HasDerivAt (B 0) b 0 :=
      (H0.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have hs : Tendsto (fun z => B 0 z / z) (𝓝[≠] 0) (𝓝 b) :=
      by
      refine (hasDerivAt_iff_tendsto_slope.1 hd).congr fun z => ?_
      rw [slope_def_field, hz0, sub_zero, sub_zero]
    have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ∈ ball (0 : ℂ) 1 :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (isOpen_ball.mem_nhds h00))
    have ht : Tendsto (B 0) (𝓝[≠] 0) (𝓝[≠] 0) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hd.continuousAt.tendsto; rw [hz0] at this;
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [hev] with z hz h1
        exact hz.1 (H0.inj hz.2 h00 (h1.trans hz0.symm))
    have hsq : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun z : ℂ => z ^ 2 := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz; simpa using hz
    have e1 :
      Tendsto (fun z => (f c)^[n] (B 0 z) / z ^ 2) (𝓝[≠] 0) (𝓝 (lead c n * b ^ 2)) :=
      by
      refine (((lead_lim hc).comp ht).mul (hs.pow 2)).congr' ?_
      filter_upwards [hev, ht.eventually self_mem_nhdsWithin] with z hz h1
      have h2 : B 0 z ≠ 0 := h1
      have := hz.1
      simp only [Function.comp_apply]; field_simp
    have e2 : Tendsto (fun z => (f c)^[n] (B 0 z) / z ^ 2) (𝓝[≠] 0) (𝓝 b) :=
      by
      refine (hs.comp hsq).congr' ?_
      filter_upwards [hev] with z hz
      rw [Function.comp_apply, hF z hz.2]
    have e3 := tendsto_nhds_unique e1 e2
    have e4 : lead c n * b = 1 := by
      refine mul_right_cancel₀ hne ?_; rw [one_mul]; linear_combination e3
    rw [show rad (basin c 0) 0 = ‖b‖ from H0.rad_eq, ← norm_mul, e4, norm_one]
  · have H1 := h i hin
    have hd := (H1.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have h1 : HasDerivAt (f c)^[n - i] (dd c n i) (B i 0) := by
      rw [H1.zero]
      exact (((differentiable_f c).iterate (n - i)) _).hasDerivAt
    have h2 : HasDerivAt (B 0) (dd c n i * deriv (B i) 0) 0 :=
      by
      refine (h1.comp 0 hd).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h00] with z hz
      exact (hit i hi hin z hz).symm
    have e1 : rad (basin c 0) 0 = ‖deriv (B 0) 0‖ := H0.rad_eq
    rw [H1.rad_eq, e1, h2.deriv, norm_mul]

section halving
variable (hΩ : OmegaRiemann) (hB : CenterBasins) (hc : IsCycle c n 0 0)
include hΩ hB hc

lemma ups_nonneg (s : ℝ) : 0 ≤ ups c s := by
  obtain ⟨-, h1, ⟨φ, H⟩, -⟩ := radii hB hc
  obtain ⟨χ, H'⟩ := hΩ c (orbit_bdd hc) s 0 (zero_mem_Om hc 0 s)
  exact Real.log_nonneg ((one_le_div h1).2 (H.rad_mono H' (basin_sub_Om c 0 s)))

lemma ups_anti {s t : ℝ} (h : s ≤ t) : ups c t ≤ ups c s :=
  by
  obtain ⟨-, h1, -, -⟩ := radii hB hc
  obtain ⟨χ, H⟩ := hΩ c (orbit_bdd hc) t 0 (zero_mem_Om hc 0 t)
  obtain ⟨χ', H'⟩ := hΩ c (orbit_bdd hc) s 0 (zero_mem_Om hc 0 s)
  have h2 : Om c t ⊆ Om c s := fun z hz =>
    lt_of_lt_of_le hz (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h))
  have h3 := H.rad_pos
  exact
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (H.rad_mono H' h2) h1.le)

/-- **halving**: `υ(s + n) ≤ υ(s)/2` -/
theorem ups_half (s : ℝ) : ups c (s + n) ≤ ups c s / 2 :=
  by
  obtain ⟨h0, h1, -, -⟩ := radii hB hc
  obtain ⟨φ, H⟩ := hΩ c (orbit_bdd hc) (s + n) 0 (zero_mem_Om hc 0 _)
  obtain ⟨χ, H'⟩ := hΩ c (orbit_bdd hc) s 0 (zero_mem_Om hc 0 _)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd := (H.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hz0 := H.zero
  have hlim :
    Tendsto (fun z => ((f c)^[n] (φ z) - 0) / z ^ 2) (𝓝[≠] 0)
      (𝓝 (lead c n * deriv φ 0 ^ 2)) :=
    by
    have hs : Tendsto (fun z => φ z / z) (𝓝[≠] 0) (𝓝 (deriv φ 0)) :=
      by
      refine (hasDerivAt_iff_tendsto_slope.1 hd).congr fun z => ?_
      rw [slope_def_field, hz0, sub_zero, sub_zero]
    have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ∈ ball (0 : ℂ) 1 :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (isOpen_ball.mem_nhds h00))
    have ht : Tendsto φ (𝓝[≠] 0) (𝓝[≠] 0) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hd.continuousAt.tendsto; rw [hz0] at this;
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [hev] with z hz h1
        exact hz.1 (H.inj hz.2 h00 (h1.trans hz0.symm))
    refine (((lead_lim hc).comp ht).mul (hs.pow 2)).congr' ?_
    filter_upwards [hev, ht.eventually self_mem_nhdsWithin] with z hz h1
    have h2 : φ z ≠ 0 := h1
    have := hz.1
    simp only [Function.comp_apply, sub_zero]; field_simp
  have h2 :=
    H'.double (h := fun z => (f c)^[n] (φ z))
      (((differentiable_f c).iterate n).comp_differentiableOn H.diff)
      (fun z hz => by have := maps_Om c n (s + n) (H.maps hz); rwa [add_sub_cancel_right] at this)
      (by simp only [hz0]; exact hc.fix) hlim
  rw [norm_mul, norm_pow] at h2
  have e1 : rad (Om c (s + n)) 0 = ‖deriv φ 0‖ := H.rad_eq
  have e2 : rad (Om c s) 0 = ‖deriv χ 0‖ := H'.rad_eq
  rw [← e1, ← e2] at h2
  have p1 : 0 < rad (Om c (s + n)) 0 := H.rad_pos
  have p2 : 0 < rad (Om c s) 0 := H'.rad_pos
  set r := rad (basin c 0) 0
  have h3 : (rad (Om c (s + n)) 0 / r) ^ 2 ≤ rad (Om c s) 0 / r :=
    by
    have : ‖lead c n‖ = 1 / r := by rw [eq_div_iff h1.ne']; exact h0
    rw [this] at h2
    calc
      _ = 1 / r * rad (Om c (s + n)) 0 ^ 2 / r := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h2 h1.le
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  unfold ups; push_cast at h4; linarith

/-- **the other phases**: `log (rad (Ω_s, w_i)/r_i) ≤ υ(s - n + i)` -/
theorem ups_phase {i : ℕ} (hi : 0 < i) (hin : i < n) (s : ℝ) :
    0 ≤ Real.log (rad (Om c s) ((f c)^[i] 0) / rad (basin c i) ((f c)^[i] 0)) ∧
      Real.log (rad (Om c s) ((f c)^[i] 0) / rad (basin c i) ((f c)^[i] 0)) ≤
        ups c (s - n + i) :=
  by
  obtain ⟨-, h1, -, h⟩ := radii hB hc
  obtain ⟨h2, ψ, Hi⟩ := h i hi hin
  obtain ⟨φ, H⟩ := hΩ c (orbit_bdd hc) s _ (zero_mem_Om hc i s)
  obtain ⟨χ, H'⟩ := hΩ c (orbit_bdd hc) (s - n + i) 0 (zero_mem_Om hc 0 _)
  have p1 := Hi.rad_pos
  have p2 := H.rad_pos
  refine ⟨Real.log_nonneg ((one_le_div p1).2 (Hi.rad_mono H (basin_sub_Om c i s))), ?_⟩
  have h3 :=
    H.rad_mul_le H' (F := (f c)^[n - i]) (d := dd c n i) ((differentiable_f c).iterate _)
      (fun z hz => by
        have := maps_Om c (n - i) s hz
        rwa [Nat.cast_sub hin.le, show s - ((n : ℝ) - i) = s - n + i by ring] at this)
      (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hin.le]; exact hc.fix)
      (((differentiable_f c).iterate (n - i)) _).hasDerivAt
  refine Real.log_le_log (by positivity) ?_
  have hd : 0 < ‖dd c n i‖ :=
    by
    rcases (norm_nonneg (dd c n i)).eq_or_lt with h4 | h4
    · rw [← h4, zero_mul] at h2; exact absurd h2 h1.ne
    · exact h4
  rw [← h2, div_le_div_iff₀ p1 (by positivity)]
  nlinarith

lemma ups_iter (s : ℝ) (m : ℕ) : ups c (s + m * n) ≤ ups c s / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ups_half hΩ hB hc (s + m * n)
    rw [show s + ((m + 1 : ℕ) : ℝ) * n = s + m * n + n by push_cast; ring]
    refine h1.trans ?_
    rw [pow_succ, ← div_div]; linarith

/-- the delay exists -/
lemma delay_spec : 4 ≤ delay c n ∧ ups c (delay c n * n) ≤ Real.log 2 := by
  have hne : {t : ℕ | 4 ≤ t ∧ ups c (t * n) ≤ Real.log 2}.Nonempty := by
    have hl2 := Real.log_pos one_lt_two
    have h1 : Tendsto (fun m : ℕ => ups c 0 / 2 ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨m, hm4, hm⟩ := ((eventually_ge_atTop 4).and (h1.eventually_lt_const hl2)).exists
    have := ups_iter hΩ hB hc 0 m
    rw [zero_add] at this
    exact ⟨m, hm4, this.trans hm.le⟩
  exact Nat.sInf_mem hne

omit hΩ hB hc in
lemma delay_le {t : ℕ} (h4 : 4 ≤ t) (h : ups c (t * n) ≤ Real.log 2) : delay c n ≤ t :=
  Nat.sInf_le ⟨h4, h⟩

/-- **By halving**, `υ(s) ≤ 2^{τ_H + 1} 2^{-s/n} log 2` for `s ≥ τ_H n`. -/
theorem ups_decay {s : ℝ} (hs : delay c n * n ≤ s) :
    ups c s ≤ 2 ^ (delay c n + 1) * (2 : ℝ) ^ (-(s / n)) * Real.log 2 :=
  by
  have hn : (0 : ℝ) < n := by exact_mod_cast hc.pos
  have hl2 := Real.log_pos one_lt_two
  set τ := delay c n
  have h1 : (τ : ℝ) ≤ s / n := by rwa [le_div_iff₀ hn]
  have h2 : τ ≤ ⌊s / n⌋₊ := Nat.le_floor h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
  have h3 : ((τ : ℝ) + m) ≤ s / n := by
    have := Nat.floor_le ((Nat.cast_nonneg τ).trans h1); rw [hm] at this; exact_mod_cast this
  have h4 : s / n < τ + m + 1 := by
    have := Nat.lt_floor_add_one (s / n); rw [hm] at this
    exact_mod_cast this
  rw [le_div_iff₀ hn] at h3
  have h5 := ups_iter hΩ hB hc (τ * n) m
  have h6 := (delay_spec hΩ hB hc).2
  have h7 : ups c s ≤ Real.log 2 / 2 ^ m :=
    (ups_anti hΩ hB hc (by linarith : (τ : ℝ) * n + m * n ≤ s)).trans (h5.trans (by gcongr))
  refine h7.trans ?_
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ hl2.le
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ←
    Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast; linarith

end halving

end

section

/-! ## The critical basin of an attracting cycle -/

/-- **PROVED** (`CoverFacts.blaschkeModel`; textbook: an immediate basin of an attracting cycle of
`z² + c` is simply connected and the return map on it is
proper of degree two, so it is conjugate to a Blaschke product of degree two with the fixed point
`0` of multiplier `u`; different
immediate basins are disjoint. [Mil90, Theorem 6.6, Section 15]; 6.6 gives only that the basin
contains a critical point; Douady-Hubbard. The paper uses it as (5.2).) `G` is the inverse of
the conformal coordinate of the immediate basin that contains the critical point `0 = G(b₀)`. -/
def BlaschkeModel : Prop := ∀ (c : ℂ) (m : ℕ) (z u : ℂ), IsCycle c m z u → 0 < ‖u‖ → ‖u‖ < 1 →
  ∃ (G : ℂ → ℂ) (a e b₀ : ℂ), DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧ ‖e‖ =
      1 ∧ ‖a‖ = ‖u‖ ∧
    (∀ b ∈ ball (0 : ℂ) 1, (f c)^[m] (G b) = G (e * b * ((b - a) / (1 - conj a * b)))) ∧
    b₀ ∈ ball (0 : ℂ) 1 ∧ G b₀ = 0 ∧ ∀ i, ¬ m ∣ i → (f c)^[i] 0 ∉ G '' ball 0 1

/--
the critical point `b₀` of the Blaschke product, and its image: moduli `x` with `|a| (1 + x²) =
2x`, and `x²`
-/
lemma blaschke_crit {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (h : 2 * b - conj a * b ^ 2 - a = 0) : ‖a‖ * (1 + ‖b‖ ^ 2) = 2 * ‖b‖ ∧ φ a b = -b :=
  by
  have hn : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have h1 : 2 * conj b - a * conj b ^ 2 - conj a = 0 :=
    by
    have := congrArg conj h
    simpa only [map_sub, map_mul, map_pow, conj_conj, map_zero, map_ofNat] using this
  have hx : 0 < 1 - ‖b‖ ^ 2 := pos hb
  have hxc : (1 - ((‖b‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact_mod_cast hx.ne'
  have h2 : a * (1 + ((‖b‖ ^ 2 : ℝ) : ℂ)) = 2 * b :=
    by
    refine mul_right_cancel₀ hxc ?_
    rw [← hn]; linear_combination (-1 : ℂ) * h + b ^ 2 * h1
  have hyc : (1 + ((‖b‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add]
    exact_mod_cast (by positivity : (1 : ℝ) + ‖b‖ ^ 2 ≠ 0)
  refine ⟨?_, ?_⟩
  · have h3 := congrArg norm h2
    rwa [norm_mul, norm_mul, ← ofReal_one, ← ofReal_add, norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_ofNat] at h3
  · rw [φ, div_eq_iff (den_ne ha hb)]
    linear_combination h

/--
the lower bound for the pseudohyperbolic distance from the critical point to a positive return
-/
lemma dist_lower {b w : ℂ} (hb : ‖b‖ < 1) (hx : 1 / 2 ≤ ‖b‖) (hw : ‖w‖ ≤ ‖b‖ ^ 2) :
    1 / 6 ≤ ‖φ b w‖ := by
  set x := ‖b‖
  set t := ‖w‖
  have ht0 : 0 ≤ t := norm_nonneg w
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hw1 : t < 1 := hw.trans_lt hx2
  have h1 := den_ne hb hw1
  rw [φ, norm_div, le_div_iff₀ (norm_pos_iff.2 h1)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, sq_one_sub]
  have h2 : x - t ≤ ‖w - b‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le b w
  have hxt : 0 ≤ x - t := by nlinarith
  have h3 : (x - t) ^ 2 ≤ ‖w - b‖ ^ 2 := by gcongr
  have h4 : (1 - x * t) ≤ 6 * (x - t) :=
    by
    have h5 : t * (6 - x) ≤ x ^ 2 * (6 - x) := by gcongr; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hb.le) (by nlinarith : (0 : ℝ) ≤ 5 * x - 1 - x ^ 2)]
  have h6 : 0 ≤ 1 - x * t := by nlinarith
  have h7 : (1 - x * t) ^ 2 ≤ 36 * (x - t) ^ 2 := by nlinarith
  have h8 : (1 - x * t) ^ 2 = (x - t) ^ 2 + (1 - t ^ 2) * (1 - x ^ 2) := by ring
  nlinarith

/--
the upper bound for the pseudohyperbolic distance from the critical point to the critical value
-/
lemma dist_upper {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ = ‖b‖ ^ 2) :
    (1 - ‖b‖) ^ 2 / 8 ≤ 1 - ‖φ b w‖ :=
  by
  have hx0 := norm_nonneg b
  have hx2 : ‖b‖ ^ 2 < 1 := by nlinarith
  have hw1 : ‖w‖ < 1 := hw.trans_lt hx2
  have h1 := φ_sq hb hw1
  have h2 := φ_lt hb hw1
  have h3 := norm_nonneg (φ b w)
  have hd := norm_pos_iff.2 (den_ne hb hw1)
  have h4 : ‖1 - conj b * w‖ ≤ 2 :=
    by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg w]
  set x := ‖b‖
  have h5 : (1 - x) ^ 2 / 4 ≤ 1 - ‖φ b w‖ ^ 2 :=
    by
    rw [h1, hw, le_div_iff₀ (by positivity)]
    have h6 : ‖1 - conj b * w‖ ^ 2 ≤ 4 := by nlinarith
    have h7 : (1 - x) ≤ 1 - x ^ 2 := by nlinarith
    have h8 : (1 - x) ≤ 1 - (x ^ 2) ^ 2 := by nlinarith
    have h9 : 0 < 1 - x := by linarith
    calc
      (1 - x) ^ 2 / 4 * ‖1 - conj b * w‖ ^ 2 ≤ (1 - x) ^ 2 / 4 * 4 := by gcongr
      _ = (1 - x) * (1 - x) := by ring
      _ ≤ _ := by gcongr; linarith
  nlinarith

/-- **The estimate at the parameter where the parent cycle attracts with multiplier of modulus `1
- e₁/k²`** (proof of Lemma 8.3):
`|z_{n₋}| ≤ C k⁴ ρ₀` and `|z_i| ≥ ρ₀/C`, with the conformal radius `ρ₀` of the critical basin at
`0`. -/
lemma basin_ratio (hBl : BlaschkeModel) {e₁ : ℝ} (he : 0 < e₁) (he1 : e₁ ≤ 1 / 2) : ∃ C : ℝ, 0 < C ∧
    ∀ (c : ℂ) (m : ℕ) (z u : ℂ) (k : ℕ), IsCycle c m z u → 2 ≤ k → 1 - ‖u‖ = e₁ / k ^ 2 →
      ∀ i, 0 < i → ‖(f c)^[m] 0‖ ≤ C * k ^ 4 * ‖(f c)^[i] 0‖ := by
  refine ⟨64 / e₁ ^ 2 * 24, by positivity, fun c m z u k hz hk hu i hi => ?_⟩
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk1 : e₁ / (k : ℝ) ^ 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hkp : 0 < e₁ / (k : ℝ) ^ 2 := by positivity
  obtain ⟨G, a, e, b₀, hGd, hGi, he0, hau, hconj, hb₀, hGb, hout⟩ := hBl c m z u hz (by linarith)
      (by linarith)
  have hb : ‖b₀‖ < 1 := by simpa using hb₀
  have ha : ‖a‖ < 1 := by rw [hau]; linarith
  set B : ℂ → ℂ := fun b => e * b * ((b - a) / (1 - conj a * b)) with hBdef
  have hBn : ∀ b : ℂ, ‖B b‖ = ‖b‖ * ‖φ a b‖ := fun b => by simp only [hBdef, φ]; rw [norm_mul,
      norm_mul, he0, one_mul]
  have hBm : ∀ b ∈ ball (0 : ℂ) 1, B b ∈ ball (0 : ℂ) 1 := fun b hb => by
    rw [mem_ball_zero_iff] at hb ⊢; rw [hBn]
    have := φ_lt ha hb; nlinarith [norm_nonneg b, norm_nonneg (φ a b)]
  -- `b₀` is critical
  have hcrit : 2 * b₀ - conj a * b₀ ^ 2 - a = 0 := by
    have hden := den_ne ha hb
    have h1 : HasDerivAt B (e * ((b₀ - a) / (1 - conj a * b₀)) +
        e * b₀ * ((1 * (1 - conj a * b₀) - (b₀ - a) * -(conj a)) / (1 - conj a * b₀) ^ 2)) b₀ := by
      have h2 : HasDerivAt (fun b : ℂ => 1 - conj a * b) (-(conj a)) b₀ := by
        simpa using ((hasDerivAt_id b₀).const_mul (conj a)).const_sub 1
      have h3 : HasDerivAt (fun b : ℂ => e * b) e b₀ :=
        by simpa using (hasDerivAt_id b₀).const_mul e
      exact h3.mul (((hasDerivAt_id b₀).sub_const a).div h2 hden)
    have h4 := (hGd.differentiableAt (isOpen_ball.mem_nhds (hBm b₀ hb₀))).hasDerivAt.comp b₀ h1
    have h5 := (hGd.differentiableAt (isOpen_ball.mem_nhds hb₀)).hasDerivAt
    have h6 : HasDerivAt (f c)^[m] 0 (G b₀) := by
      have h7 := iter_deriv c (G b₀) m
      rwa [Finset.prod_eq_zero (Finset.mem_range.2 hz.pos) (by simp [hGb])] at h7
    have h7 := (h6.comp b₀ h5).congr_of_eventuallyEq (f₁ := G ∘ B) (by
      filter_upwards [isOpen_ball.mem_nhds hb₀] with b hb using (hconj b hb).symm)
    have h8 := h4.unique h7
    rw [zero_mul] at h8
    have h9 := (mul_eq_zero.1 h8).resolve_left (Koebe.deriv_ne_zero_of_injOn isOpen_ball hGd hGi
        (hBm b₀ hb₀))
    have he00 : e ≠ 0 := norm_pos_iff.1 (by rw [he0]; exact one_pos)
    have h10 : e * (2 * b₀ - conj a * b₀ ^ 2 - a) = 0 := by
      have h11 : (e * ((b₀ - a) / (1 - conj a * b₀)) +
        e * b₀ * ((1 * (1 - conj a * b₀) - (b₀ - a) * -(conj a)) / (1 - conj a * b₀) ^ 2))
            * (1 - conj a * b₀) ^ 2 =
          e * (2 * b₀ - conj a * b₀ ^ 2 - a) := by
        have h12 : ∀ D : ℂ, D ≠ 0 → (e * ((b₀ - a) / D) + e * b₀ * ((1 * D - (b₀ - a) * -(conj a))
            / D ^ 2)) * D ^ 2 =
            e * ((b₀ - a) * D + b₀ * (D + (b₀ - a) * conj a)) := fun D hD => by field_simp; ring
        rw [h12 _ hden]; ring
      rw [← h11, h9, zero_mul]
    exact (mul_eq_zero.1 h10).resolve_left he00
  obtain ⟨hx1, hφb⟩ := blaschke_crit ha hb hcrit
  set x := ‖b₀‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx2 : (1 - x) ^ 2 = e₁ / k ^ 2 * (1 + x ^ 2) := by rw [← hu, ← hau]; linear_combination hx1
  have hx3 : e₁ / k ^ 2 ≤ (1 - x) ^ 2 := by rw [hx2]; nlinarith [sq_nonneg x]
  have hx4 : 1 / 2 ≤ x := by
    have : (1 - x) ^ 2 ≤ 1 / 4 := by rw [hx2]; nlinarith
    nlinarith
  -- the orbit of `b₀`
  have hB0 : ‖B b₀‖ = x ^ 2 := by rw [hBn, hφb, norm_neg]; ring
  have horb : ∀ j : ℕ, B^[j + 1] b₀ ∈ ball (0 : ℂ) 1 ∧ ‖B^[j + 1] b₀‖ ≤ x ^ 2 ∧ (f c)^[m * (j +
      1)] 0 = G (B^[j + 1] b₀) := by
    intro j
    induction j with
    | zero => exact ⟨hBm _ hb₀, hB0.le, by rw [zero_add, mul_one, ← hGb]; exact hconj b₀ hb₀⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply' B (j + 1)]
      refine ⟨hBm _ h1, ?_, ?_⟩
      · rw [hBn]
        exact (mul_le_of_le_one_right (norm_nonneg _) (φ_lt ha (by simpa using h1)).le).trans h2
      · rw [show m * (j + 1 + 1) = m + m * (j + 1) by ring, Function.iterate_add_apply,
          h3]; exact hconj _ h1
  -- the Riemann map based at `0`
  have hb' : ‖-b₀‖ < 1 := by rwa [norm_neg]
  have h00 : φ (-b₀) 0 = b₀ := by simp [φ]
  have hmaps : MapsTo (φ (-b₀)) (ball 0 1) (ball 0 1) := fun w hw => by simpa using φ_lt hb' (by
      simpa using hw)
  have hφi : ∀ w ∈ ball (0 : ℂ) 1, φ b₀ (φ (-b₀) w) = w := fun w hw => by
    have := φ_neg hb' (z := w) (by simpa using hw); rwa [neg_neg] at this
  set K : ℂ → ℂ := fun w => G (φ (-b₀) w) with hK
  have hKd : DifferentiableOn ℂ K (ball 0 1) := hGd.comp (φ_diff hb') hmaps
  have hKi : InjOn K (ball 0 1) := fun v hv w hw h => by
    have h1 := hGi (hmaps hv) (hmaps hw) h
    rw [← hφi v hv, h1, hφi w hw]
  have hK0 : K 0 = 0 := by simp only [hK, h00, hGb]
  have hKG : ∀ b ∈ ball (0 : ℂ) 1, K (φ b₀ b) = G b := fun b hb1 => by
    simp only [hK]; rw [φ_neg hb (by simpa using hb1)]
  set ρ := ‖deriv K 0‖
  have hρ : 0 < ρ := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hKd hKi
      (mem_ball_self one_pos))
  -- upper bound for `z_{n₋}`
  have hup : ‖(f c)^[m] 0‖ ≤ ρ * (64 / e₁ ^ 2 * k ^ 4) := by
    obtain ⟨h1, -, h3⟩ := horb 0
    rw [zero_add, mul_one, Function.iterate_one] at h3
    rw [zero_add, Function.iterate_one] at h1
    have h4 := dist_upper hb hB0
    have h5 := φ_lt hb (by simpa using h1 : ‖B b₀‖ < 1)
    have h6 := MLC.Koebe.growth hKd hKi h5
    rw [hKG _ h1, ← h3, hK0, sub_zero] at h6
    refine h6.trans ?_
    have h7 : e₁ / k ^ 2 / 8 ≤ 1 - ‖φ b₀ (B b₀)‖ := (div_le_div_of_nonneg_right hx3 (by
        norm_num)).trans h4
    rw [div_le_iff₀ (by positivity)]
    have h8 : (e₁ / k ^ 2 / 8) ^ 2 ≤ (1 - ‖φ b₀ (B b₀)‖) ^ 2 := by gcongr
    calc ρ * ‖φ b₀ (B b₀)‖ ≤ ρ * 1 := by gcongr
      _ = ρ * (64 / e₁ ^ 2 * k ^ 4) * (e₁ / k ^ 2 / 8) ^ 2 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  -- lower bound for `z_i`
  have hlow : ρ / 24 ≤ ‖(f c)^[i] 0‖ := by
    have hsub : ball (0 : ℂ) (1 / 6) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
    have hq := MLC.Chart.Koebe.quarter MLC.koebe (by norm_num : (0 : ℝ) < 1 / 6) (hKd.mono hsub)
        (hKi.mono hsub)
    rw [hK0] at hq
    by_contra! hlt
    obtain ⟨w, hw, hwe⟩ := hq (show (f c)^[i] 0 ∈ _ by
      rw [mem_ball_zero_iff]
      exact hlt.trans_eq (by ring))
    by_cases hd : m ∣ i
    · obtain ⟨j, rfl⟩ := hd
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by rintro rfl; simp at hi)
      obtain ⟨h1, h2, h3⟩ := horb j
      have h4 := dist_lower hb hx4 h2
      rw [Nat.succ_eq_add_one, h3, ← hKG _ h1] at hwe
      have h5 := hKi (hsub hw) (by simpa using φ_lt hb (by simpa using h1)) hwe
      rw [← h5] at h4
      rw [mem_ball_zero_iff] at hw; linarith
    · exact hout i hd ⟨_, hmaps (hsub hw), hwe⟩
  calc _ ≤ ρ * (64 / e₁ ^ 2 * k ^ 4) := hup
    _ = 64 / e₁ ^ 2 * 24 * k ^ 4 * (ρ / 24) := by ring
    _ ≤ _ := by gcongr

end

section

/-! ## The first return along the chart, Section 8.1 -/

/-- `z_j = f_c^j(0)` at the parameter `c = ψ(μ)` -/
noncomputable def zz (ψ : ℂ → ℂ) (j : ℕ) (μ : ℂ) : ℂ := (f (ψ μ))^[j] 0

/-- `V_H(μ) = z_n/μ`, extended to `μ = 0` by the derivative of `z_n` -/
noncomputable def V (ψ : ℂ → ℂ) (n : ℕ) : ℂ → ℂ := dslope (zz ψ n) 0

variable {κ : ℝ} {ψ : ℂ → ℂ} {n : ℕ}

lemma zz_diff (h : Comp κ ψ n) (j : ℕ) {μ : ℂ} (hμ : ‖μ‖ < 1 + κ) :
    DifferentiableAt ℂ (zz ψ j) μ :=
  by
  have h1 := (contDiff_iter j).differentiable (by simp) (ψ μ, 0)
  exact
    h1.comp μ (f := fun μ => (ψ μ, (0 : ℂ)))
      ((h.analytic hμ).differentiableAt.prodMk (differentiableAt_const _))

/-- at the center the critical point is periodic of period `n` -/
lemma center_cycle (h : Comp κ ψ n) : IsCycle (ψ 0) n 0 0 := by
  obtain ⟨z, hz⟩ := h.att 0 (by simp)
  have h1 := hz.mult_eq_zero.1 rfl
  obtain ⟨i, hi⟩ := IsCycle.exists_of_mem h1
  have hp : Function.minimalPeriod (f (ψ 0)) 0 = n := by
    have h2 := Function.minimalPeriod_apply_iterate (f := f (ψ 0)) (x := z) ⟨n, hz.pos, hz.fix⟩ i
    rwa [hi, hz.per] at h2
  refine ⟨hz.pos, hp, ?_⟩
  rw [(iter_deriv _ _ n).deriv]
  exact Finset.prod_eq_zero (Finset.mem_range.2 hz.pos) (by simp)

lemma zz_zero (h : Comp κ ψ n) : zz ψ n 0 = 0 := (center_cycle h).fix

lemma V_of_ne (h : Comp κ ψ n) {μ : ℂ} (hμ : μ ≠ 0) : V ψ n μ = zz ψ n μ / μ := by
  rw [V, dslope_of_ne _ hμ, slope_def_field, zz_zero h, sub_zero, sub_zero]

/-- "It extends to `μ = 0` with the value `1/(2A)`" -/
theorem V_zero (h : Comp κ ψ n) (hκ : 0 < κ) : V ψ n 0 = 1 / (2 * lead (ψ 0) n) := by
  have h0 : ‖(0 : ℂ)‖ < 1 + κ := by simp; linarith
  have hC := center_cycle h
  have hn := hC.pos
  obtain ⟨w, hw, hc⟩ := h.continues hκ h0 (by simp)
  obtain ⟨i, hi⟩ := IsCycle.exists_of_mem (hc.self_of_nhds.mult_eq_zero.1 rfl)
  have hψ : DifferentiableAt ℂ ψ 0 := (h.analytic h0).differentiableAt
  have hjoint : ∀ (j : ℕ) (v : ℂ → ℂ), DifferentiableAt ℂ v 0 → DifferentiableAt ℂ (fun μ => (f (ψ
      μ))^[j] (v μ)) 0 :=
    fun j v hv => ((contDiff_iter j).differentiable (by simp) (ψ 0, v 0)).comp (0 : ℂ) (f :=
        fun μ => (ψ μ, v μ)) (hψ.prodMk hv)
  -- the point of the cycle near `0`
  set v : ℂ → ℂ := fun μ => (f (ψ μ))^[i] (w μ) with hv
  have hvd : DifferentiableAt ℂ v 0 := hjoint i w hw.differentiableAt
  have hv0 : v 0 = 0 := hi
  have hvfix : ∀ᶠ μ in 𝓝 (0 : ℂ), (f (ψ μ))^[n] (v μ) = v μ := by
    filter_upwards [hc] with μ hμ using hμ.fix_of_mem (hμ.mem i)
  have hvm : ∀ᶠ μ in 𝓝 (0 : ℂ), ∏ j ∈ Finset.range n, 2 * (f (ψ μ))^[j] (v μ) = μ := by
    filter_upwards [hc] with μ hμ
    by_cases hm : μ = 0
    · subst hm; exact Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp [hv0])
    · exact (iter_deriv _ _ n).unique (hμ.hasDerivAt hm (hμ.mem i))
  -- `2 v'(0) A = 1`
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set Q : ℂ → ℂ := fun μ => ∏ j ∈ Finset.range m, 2 * (f (ψ μ))^[j + 1] (v μ) with hQ
  have hQ0 : Q 0 = lead (ψ 0) (m + 1) := by
    rw [lead, Nat.add_sub_cancel, (iter_deriv _ _ m).deriv]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hv0, Function.iterate_succ_apply]; simp [f]
  have hQd : DifferentiableAt ℂ Q 0 := by
    have : ∀ j ∈ Finset.range m, DifferentiableAt ℂ (fun μ => 2 * (f (ψ μ))^[j + 1] (v μ)) 0 :=
        fun j _ => (hjoint _ v hvd).const_mul 2
    exact DifferentiableAt.fun_finsetProd this
  have e1 : 2 * deriv v 0 * lead (ψ 0) (m + 1) = 1 := by
    have h1 : HasDerivAt (fun μ => 2 * v μ * Q μ) (2 * deriv v 0 * Q 0 + 2 * v 0 * deriv Q 0) 0 :=
      (hvd.hasDerivAt.const_mul 2).mul hQd.hasDerivAt
    have h2 : HasDerivAt (fun μ => 2 * v μ * Q μ) 1 0 := by
      refine (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hvm] with μ hμ
      rw [Finset.prod_range_succ'] at hμ
      simp only [Function.iterate_zero, id] at hμ ⊢
      calc 2 * v μ * Q μ = Q μ * (2 * v μ) := by ring
        _ = μ := hμ
    have h3 := h1.unique h2
    rwa [hv0, mul_zero, zero_mul, add_zero, hQ0] at h3
  -- `z_n'(0) = v'(0)`
  have e2 : HasDerivAt (zz ψ (m + 1)) (deriv v 0) 0 := by
    set L := fderiv ℂ (fun u : ℂ × ℂ => (f u.1)^[m + 1] u.2) (ψ 0, 0)
    have hL : HasFDerivAt (fun u : ℂ × ℂ => (f u.1)^[m + 1] u.2) L (ψ 0, 0) :=
      ((contDiff_iter (m + 1)).differentiable (by simp) (ψ 0, 0)).hasFDerivAt
    have hψ' := hψ.hasDerivAt
    have a1 : HasDerivAt (zz ψ (m + 1)) (L (deriv ψ 0, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun μ => (ψ μ, (0 : ℂ))) (0 : ℂ) hL (hψ'.prodMk
          (hasDerivAt_const (0 : ℂ) (0 : ℂ)))
    have a2 : HasDerivAt (fun μ => (f (ψ μ))^[m + 1] (v μ)) (L (deriv ψ 0, deriv v 0)) 0 := by
      have hL' : HasFDerivAt (fun u : ℂ × ℂ => (f u.1)^[m + 1] u.2) L (ψ 0, v 0) :=
          by rw [hv0]; exact hL
      exact HasFDerivAt.comp_hasDerivAt (f := fun μ => (ψ μ, v μ)) (0 : ℂ) hL' (hψ'.prodMk
          hvd.hasDerivAt)
    have a3 : HasDerivAt (fun z => (f (ψ 0))^[m + 1] z) (L (0, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun z => (ψ 0, z)) (0 : ℂ) hL ((hasDerivAt_const (0 : ℂ)
          (ψ 0)).prodMk (hasDerivAt_id (0 : ℂ)))
    have a4 : L (0, 1) = 0 := by
      refine a3.unique ?_
      have := iter_deriv (ψ 0) 0 (m + 1)
      rwa [Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp)] at this
    have a5 : L (deriv ψ 0, deriv v 0) = deriv v 0 := a2.unique
        (hvd.hasDerivAt.congr_of_eventuallyEq hvfix)
    have a6 : L (deriv ψ 0, deriv v 0) = L (deriv ψ 0, 0) + deriv v 0 • L (0, 1) := by
      rw [← map_smul, ← map_add]; simp
    rw [a4, smul_zero, add_zero, a5] at a6
    rwa [← a6] at a1
  have h3 : V ψ (m + 1) 0 = deriv v 0 := by rw [V, dslope_same, e2.deriv]
  have h4 := lead_ne hC
  rw [Nat.succ_eq_add_one] at h4 ⊢
  rw [h3, eq_div_iff (by simpa using h4)]
  linear_combination e1

/-- `|V_H(0)| = r_0/2` -/
lemma norm_V_zero (hB : CenterBasins) (h : Comp κ ψ n) (hκ : 0 < κ) :
    ‖V ψ n 0‖ = rad (basin (ψ 0) 0) 0 / 2 :=
  by
  have h1 := (radii hB (center_cycle h)).1
  have h2 := norm_pos_iff.2 (lead_ne (center_cycle h))
  rw [V_zero h hκ, norm_div, norm_one, norm_mul, Complex.norm_ofNat]
  field_simp
  linarith

/-- Lemma 4.1(a),(b) for the constant `ε_F`, proved in `MLC/FiniteOrbit.lean` -/
def L41 (κ εF : ℝ) : Prop :=
  ∀ (ψ : ℂ → ℂ) (n : ℕ),
    Comp κ ψ n →
      ∀ (j : ℕ) (μ : ℂ),
        2 ≤ j →
          ‖μ‖ < 1 + εF / j ^ 2 →
            Gr (ψ μ) 0 < ((2 : ℝ) ^ (j * n))⁻¹ ∧
              (μ ≠ 0 → InjOn (fun i : ℕ => (f (ψ μ))^[i] 0) (Iic (j * n)))

lemma exists_L41 (hU : CuspUniformization) (hGB : GaussBonnet) {κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ εF : ℝ, 0 < εF ∧ εF ≤ κ / 2 ∧ L41 κ εF :=
  by
  obtain ⟨εF, _, h1, h2, -, -, h⟩ := section_4 hU hGB hκ
  exact
    ⟨εF, h1, h2, fun ψ n hψ j μ hj hμ =>
      ⟨((h ψ n hψ).1 j μ hj hμ).1, ((h ψ n hψ).1 j μ hj hμ).2.1⟩⟩

section
variable {εF : ℝ} (hF0 : 0 < εF) (hFκ : εF ≤ κ / 2) (h41 : L41 κ εF)
include hF0 hFκ h41

omit hF0 hFκ in
/--
`z_0, …, z_{n-1}` are distinct for `|μ| < 1 + ε_F/4`, and `z_n` differs from them, except from
`z_0` at the center.
-/
lemma zz_ne (h : Comp κ ψ n) {μ : ℂ} (hμ : ‖μ‖ < 1 + εF / 4) {i j : ℕ} (hi : i ≤ n)
    (hj : j ≤ n) (hij : i ≠ j) (h0 : μ = 0 → i < n ∧ j < n) : zz ψ i μ ≠ zz ψ j μ :=
  by
  intro he
  by_cases hm : μ = 0
  · subst hm
    obtain ⟨h1, h2⟩ := h0 rfl
    have hC := center_cycle h
    have h3 := Function.iterate_injOn_Iio_minimalPeriod (f := f (ψ 0)) (x := 0)
    rw [hC.per] at h3
    exact hij (h3 h1 h2 he)
  · exact
      hij
        (((h41 ψ n h 2 μ le_rfl (by norm_num; exact hμ)).2 hm) (by rw [mem_Iic]; omega)
          (by rw [mem_Iic]; omega) he)

lemma V_ne (h : Comp κ ψ n) {μ : ℂ} (hμ : ‖μ‖ < 1 + εF / 4) : V ψ n μ ≠ 0 :=
  by
  have hn := h.n_pos
  by_cases hm : μ = 0
  · subst hm
    rw [V_zero h (by linarith)]
    exact one_div_ne_zero (mul_ne_zero two_ne_zero (lead_ne (center_cycle h)))
  · rw [V_of_ne h hm]
    exact
      div_ne_zero
        (zz_ne h41 h hμ (i := n) (j := 0) le_rfl hn.le hn.ne' (fun h => absurd h hm)) hm

omit h41 in
lemma V_diff (h : Comp κ ψ n) : DifferentiableOn ℂ (V ψ n) (ball 0 (1 + εF / 4)) :=
  by
  refine
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).2
      fun μ hμ => ?_
  exact
    (zz_diff h n
        (by
          have : ‖μ‖ < 1 + εF / 4 := by simpa using hμ
          linarith)).differentiableWithinAt

end

end

section

/-- **A satellite component** `H` with chart `ψ`, attached to its parent `H⁻` with chart `ψp` of
period `nm`, with last
denominator `k`; its period is `n = k nm`.

* `par`, `comp`: the charts, see `FinOrb.Comp`: the extension to `D(0, 1+κ)` is [Jas26b, Theorem
  2.1], NEW; the
  attracting cycles for `|μ| < 1` are ACCEPTED (Douady-Hubbard).
* `att`: see `Chart.Attached`; its fields are [Jas26b, Theorem 2.1 and Lemma 5.3(a),(b)] in the
  form (2.2), NEW, and ACCEPTED facts on
  the parent cycle in the wake ([Mil00b, Corollary 9.2]).
* `touch`: the part of [Jas26b, Lemma 5.2(a)] used in the proof of Lemma 6.1(a), NEW (stated in
  the paper; for satellite components
  it is the classical fact that `k ≥ 2` immediate basins share the parent's periodic point): at
  the center, the closure of `D_0` meets
  the closure of another immediate basin of the cycle.
PROVED where used (`SatAll.exists_delaySat`); the labels give the origin. -/
structure Sat (κ C₁ : ℝ) (ψp ψ : ℂ → ℂ) (nm k : ℕ) : Prop where
  par : Comp κ ψp nm
  comp : Comp κ ψ (k * nm)
  att : ∃ (ξ : ℂ) (Z m : ℂ → ℂ) (W : Set ℂ), Chart.Attached κ C₁ ψp ψ k ξ Z m W
  touch : ∃ i, 0 < i ∧ i < k * nm ∧ (closure (basin (ψ 0) 0) ∩ closure (basin (ψ 0) i)).Nonempty

variable {κ C₁ : ℝ} {ψp ψ : ℂ → ℂ} {nm k : ℕ}

lemma Sat.two_le (S : Sat κ C₁ ψp ψ nm k) : 2 ≤ k := by
  obtain ⟨_, _, _, _, A⟩ := S.att; exact A.two_le

lemma Sat.lt (S : Sat κ C₁ ψp ψ nm k) : 0 < nm ∧ nm < k * nm := by
  have h1 := S.par.n_pos; have h2 := S.two_le
  exact ⟨h1, by nlinarith⟩

/-- the equation `Z(μ) = w` near `μ = 1` (Rouché's theorem in the paper) -/
lemma exists_Z {ξ : ℂ} {Z m : ℂ → ℂ} {W : Set ℂ} (hC : 0 < C₁)
    (A : Chart.Attached κ C₁ ψp ψ k ξ Z m W) {r : ℝ} (hr : 0 < r) (hr1 : r * C₁ ≤ 1 / 4)
    {w : ℂ} (hw : ‖w‖ < r / 4) : ∃ μ : ℂ, ‖μ - 1‖ ≤ r ∧ Z μ = w :=
  by
  have hrC : r < 1 / C₁ := by rw [lt_div_iff₀ hC]; linarith
  have hd : DiffContOnCl ℂ Z (ball 1 r) :=
    by
    refine A.Z_diff.diffContOnCl_ball fun μ hμ => ?_
    rw [mem_closedBall_iff_norm] at hμ
    have := norm_add_le (μ - 1) 1
    rw [sub_add_cancel, norm_one] at this
    rw [mem_ball_zero_iff]; linarith
  have hlow : ∀ μ : ℂ, ‖μ - 1‖ ≤ r → ‖μ - 1‖ / 2 ≤ ‖Z μ - Z 1‖ := fun μ hμ =>
    by
    have h1 := A.Z_near μ (by linarith)
    have h2 := norm_sub_norm_le (1 - μ) (1 - μ - Z μ)
    rw [sub_sub_cancel, norm_sub_rev (1 - μ) (Z μ), norm_sub_rev 1 μ] at h2
    rw [norm_sub_rev 1 μ] at h1
    rw [A.Z_one, sub_zero]
    have h3 : C₁ * ‖μ - 1‖ ^ 2 ≤ 1 / 4 * ‖μ - 1‖ := by nlinarith [norm_nonneg (μ - 1)]
    linarith [norm_nonneg (μ - 1)]
  have h1 :=
    hd.ball_subset_image_closedBall hr (ε := r / 2)
      (fun μ hμ => by
        rw [mem_sphere_iff_norm] at hμ
        have := hlow μ hμ.le; rwa [hμ] at this)
      (by
        refine
          Eventually.frequently (f := 𝓝[≠] (1 : ℂ)) ?_ |>.filter_mono nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (closedBall_mem_nhds (1 : ℂ) hr)] with μ h1 h2 h3
        have h4 := hlow μ (mem_closedBall_iff_norm.1 h2)
        rw [h3, sub_self, norm_zero] at h4
        have h5 : 0 < ‖μ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
        linarith)
  obtain ⟨μ, hμ, he⟩ := h1 (show w ∈ _ by rw [A.Z_one, mem_ball_zero_iff]; linarith)
  exact ⟨μ, mem_closedBall_iff_norm.1 hμ, he⟩

lemma abs_log_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : |Real.log (1 - x)| ≤ 2 * x := by
  have h2 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - x)
  have h3 := Real.log_nonpos (by linarith : 0 ≤ 1 - x) (by linarith)
  rw [abs_of_nonpos h3]
  have h4 : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  linarith

/--
**The parameter near the root** in the proof of Lemma 8.3: the multiplier of the parent cycle is
`(1 - e₁/k²) ξ`, and there
`|z_{n₋}| ≤ C k⁴ |z_i|` for all `i ≥ 1`. -/
lemma near_root (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 0 < C₁) (hBl : BlaschkeModel) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ),
          Sat κ C₁ ψp ψ nm k →
            ∃ μ : ℂ, ‖μ - 1‖ ≤ ε ∧ ∀ i, 0 < i → ‖zz ψ nm μ‖ ≤ C * k ^ 4 * ‖zz ψ i μ‖ :=
  by
  have hr1 := Chart.r₁_pos hκ.1 hC
  obtain ⟨a1, a2⟩ := Chart.r₁_le κ C₁
  set r := min (Chart.r₁ κ C₁ / 2) ε with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ≤ Chart.r₁ κ C₁ / 2 := min_le_left _ _
  have hr3 : r * C₁ ≤ 1 / 4 :=
    by
    have h1 : r ≤ 1 / 4 * (1 / C₁) := by linarith
    calc
      r * C₁ ≤ 1 / 4 * (1 / C₁) * C₁ := by gcongr
      _ = 1 / 4 := by field_simp
  have hr4 : r ≤ 1 / 4 := by linarith [hκ.2]
  obtain ⟨C, hC0, h⟩ := basin_ratio hBl (e₁ := r / 9) (by positivity) (by linarith)
  refine ⟨C, hC0, fun ψp ψ nm k S => ?_⟩
  obtain ⟨ξ, Z, m, W, A⟩ := S.att
  have hk := S.two_le
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  set x : ℝ := r / 9 / k ^ 2 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨μ, hμ, hZ⟩ :=
    exists_Z hC A hr0 hr3 (w := (k : ℂ) ^ 2 * (Real.log (1 - x) : ℝ))
      (by
        rw [norm_mul, norm_pow, norm_natCast, norm_real, Real.norm_eq_abs]
        calc
          (k : ℝ) ^ 2 * |Real.log (1 - x)| ≤ k ^ 2 * (2 * x) :=
            by gcongr; exact abs_log_le hx0.le hx1
          _ = 2 * r / 9 := by rw [hx]; field_simp
          _ < r / 4 := by linarith)
  have h24 := A.eq_2_4 hκ hC (μ := μ) (by linarith)
  rw [hZ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hkc), ← ofReal_exp,
    Real.exp_log (by linarith)] at h24
  set u : ℂ := ξ * ((1 - x : ℝ) : ℂ) with hu
  have hun : ‖u‖ = 1 - x := by
    rw [hu, norm_mul, A.norm_xi, one_mul, norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨z, hz⟩ := S.par.att u (by rw [hun]; linarith)
  rw [h24] at hz
  exact ⟨μ, hμ.trans (min_le_right _ _), h _ nm z u k hz hk (by rw [hun]; ring)⟩

/-- **Transport to the center**: `σ_0 ≥ k^{-C} |z_{n₋}|` at `c_H`. -/
lemma sigma_low (hS : Schottky) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 0 < C₁)
    (hBl : BlaschkeModel) {εF : ℝ} (hF0 : 0 < εF) (hFκ : εF ≤ κ / 2) (h41 : L41 κ εF) :
    ∃ (C : ℝ) (E : ℕ),
      0 < C ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ),
          Sat κ C₁ ψp ψ nm k →
            ∀ i, 0 < i → i < k * nm → ‖zz ψ nm 0‖ ≤ C * k ^ E * ‖zz ψ i 0‖ :=
  by
  obtain ⟨C, hC0, h⟩ := near_root hκ hC hBl (ε := εF / 8) (by positivity)
  obtain ⟨Λ, hΛ, hal⟩ := along hS (εF / 8) 2 (by positivity)
  obtain ⟨E, hE⟩ := exists_nat_ge (Λ * 4)
  refine
    ⟨Real.exp (Λ * (1 + max 0 (Real.log C))), E, by positivity, fun ψp ψ nm k S i hi hin =>
      ?_⟩
  obtain ⟨μ, hμ, hr⟩ := h ψp ψ nm k S
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast S.two_le
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  obtain ⟨hnm, hnn⟩ := S.lt
  have hin' : ∀ i, 0 < i → i < k * nm → ∀ μ : ℂ, ‖μ‖ < 1 + εF / 4 → zz ψ i μ ≠ 0 :=
    fun i hi hin μ hμ =>
    zz_ne h41 S.comp hμ (i := i) (j := 0) hin.le (Nat.zero_le _) hi.ne' fun _ =>
      ⟨hin, by omega⟩
  have hz0 := hin' i hi hin 0 (by simp; linarith)
  have hE1 : (1 : ℝ) ≤ (k : ℝ) ^ E := one_le_pow₀ (by linarith)
  by_cases hie : i = nm
  · subst hie
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    have : 1 ≤ Real.exp (Λ * (1 + max 0 (Real.log C))) := Real.one_le_exp (by positivity)
    nlinarith
  have hμn : ‖μ‖ ≤ 1 + εF / 8 := by
    have := norm_add_le (μ - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  -- the ratio
  set g : ℂ → ℂ := fun μ => zz ψ nm μ / zz ψ i μ with hg
  have h1 := hal g μ 0 (by rw [zero_sub, norm_neg]; linarith [hκ.2]) (fun x hx => ?_)
  · have h2 : Real.log ‖g μ‖ ≤ max 0 (Real.log C) + 4 * Real.log k :=
      by
      have h3 := hr i hi
      have h4 := hin' i hi hin μ (by linarith)
      have h5 := hin' nm hnm hnn μ (by linarith)
      have h6 : ‖g μ‖ ≤ C * k ^ 4 := by
        simp only [hg]
        rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h4)]; exact h3
      have h7 := Real.log_le_log (norm_pos_iff.2 (div_ne_zero h5 h4)) h6
      rw [Real.log_mul hC0.ne' (by positivity), Real.log_pow] at h7
      have := le_max_right 0 (Real.log C)
      push_cast at h7; linarith
    have h3 : P (g μ) ≤ 1 + max 0 (Real.log C) + 4 * Real.log k :=
      by
      unfold P
      have := max_le (by positivity : (0 : ℝ) ≤ max 0 (Real.log C) + 4 * Real.log k) h2
      linarith
    have h4 : Real.log ‖g 0‖ ≤ Λ * (1 + max 0 (Real.log C)) + E * Real.log k :=
      by
      refine (log_le_P _).trans (h1.trans ?_)
      calc
        Λ * P (g μ) ≤ Λ * (1 + max 0 (Real.log C) + 4 * Real.log k) := by gcongr
        _ = Λ * (1 + max 0 (Real.log C)) + Λ * 4 * Real.log k := by ring
        _ ≤ _ := by gcongr
    have h5 : 0 < ‖g 0‖ :=
      norm_pos_iff.2 (div_ne_zero (hin' nm hnm hnn 0 (by simp; linarith)) hz0)
    rw [Real.log_le_iff_le_exp h5, Real.exp_add, ← Real.log_pow,
      Real.exp_log (by positivity)] at h4
    simp only [hg] at h4
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 hz0)] at h4
  · have hx1 : ‖x‖ ≤ 1 + εF / 8 :=
      by
      have :=
        (convex_closedBall (0 : ℂ) (1 + εF / 8)).segment_subset (by simpa using hμn)
          (by simp only [mem_closedBall, dist_self]; positivity) hx
      simpa using this
    have hsub : ∀ z ∈ ball x (εF / 8), ‖z‖ < 1 + εF / 4 := fun z hz =>
      by
      rw [mem_ball_iff_norm] at hz
      have := norm_add_le (z - x) x; rw [sub_add_cancel] at this; linarith
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h1 := hsub z hz
      exact
        ((zz_diff S.comp nm (by linarith)).div (zz_diff S.comp i (by linarith))
            (hin' i hi hin z h1)).differentiableWithinAt
    · have h1 := hsub z hz
      have h2 := hin' i hi hin z h1
      refine ⟨div_ne_zero (hin' nm hnm hnn z h1) h2, fun h3 => ?_⟩
      simp only [hg] at h3
      rw [div_eq_one_iff_eq h2] at h3
      exact zz_ne h41 S.comp h1 hnn.le hin.le (fun h => hie h.symm) (fun _ => ⟨hnn, hin⟩) h3

end

section

/-! ## Lemma 6.1(a), the upper bound for `σ_0` -/

/-- the growth theorem on a disk of radius `R` -/
lemma growth_R {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hi : InjOn g (ball 0 R)) {z : ℂ} {q : ℝ} (hq : q < 1) (hz : ‖z‖ ≤ q * R) :
    ‖g z - g 0‖ ≤ ‖deriv g 0‖ * (q * R) / (1 - q) ^ 2 :=
  by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hzn : ‖z / R‖ ≤ q := by
    rwa [norm_div, norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
  have h1 :=
    MLC.Koebe.growth (Chart.scale_diff hR hg) (Chart.scale_inj hR hi) (z := z / R)
      (hzn.trans_lt hq)
  rw [Chart.scale_deriv hR hg (mem_ball_self one_pos)] at h1
  simp only [mul_zero, add_zero, zero_add, mul_div_cancel₀ _ hR', norm_mul, norm_real,
    Real.norm_of_nonneg hR.le] at h1
  refine h1.trans ?_
  have h0 := norm_nonneg (deriv g 0)
  have h2 : 0 < 1 - q := by linarith
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hzn
  calc
    _ ≤ R * ‖deriv g 0‖ * q / (1 - q) ^ 2 := by gcongr
    _ = _ := by ring

variable {c : ℂ} {n : ℕ}

/-- two lifts under `f^j` that agree at `0` agree -/
lemma same_lift {j : ℕ} {a b : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (ha : DifferentiableOn ℂ a (ball 0 t)) (hb : DifferentiableOn ℂ b (ball 0 t))
    (h0 : a 0 = b 0) (hd : deriv (f c)^[j] (a 0) ≠ 0)
    (h : ∀ z ∈ ball (0 : ℂ) t, (f c)^[j] (a z) = (f c)^[j] (b z)) :
    ∀ z ∈ ball (0 : ℂ) t, a z = b z :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) t := mem_ball_self ht
  have hs : HasStrictDerivAt (f c)^[j] (deriv (f c)^[j] (a 0)) (a 0) :=
    (((differentiable_f c).iterate j).analyticAt (a 0)).hasStrictDerivAt
  have hinv := (hs.hasStrictFDerivAt_equiv hd).eventually_left_inverse
  have ha0 : Tendsto a (𝓝 0) (𝓝 (a 0)) :=
    (ha.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
  have hb0 : Tendsto b (𝓝 0) (𝓝 (a 0)) := by
    rw [h0]; exact (hb.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
  refine
    (ha.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hb.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected h00 ?_
  filter_upwards [ha0.eventually hinv, hb0.eventually hinv, isOpen_ball.mem_nhds h00] with z
    h1 h2 h3
  rw [← h1, ← h2, h z h3]

/-- the branches of `f^{-(n-i)}` with `0 ↦ w_i` on the disk of radius `σ_0` -/
lemma branch (hc : IsCycle c n 0 0) {R : ℝ} (hR : 0 < R)
    (hσ : ∀ i, 0 < i → i < n → R ≤ ‖(f c)^[i] 0‖) :
    ∀ j < n,
      ∃ g : ℂ → ℂ,
        DifferentiableOn ℂ g (ball 0 R) ∧
          g 0 = (f c)^[n - j] 0 ∧ ∀ z ∈ ball (0 : ℂ) R, (f c)^[j] (g z) = z :=
  by
  intro j
  induction j with
  | zero => intro _; exact ⟨id, differentiableOn_id, by simpa using hc.fix.symm, fun z _ => rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨g, hg, hg0, hgi⟩ := ih (by omega)
    have hf0 : f c 0 = c := by simp [f]
    obtain ⟨l, hl, hle⟩ :=
      exists_log_ball hR (q := fun z => g z - c) (hg.sub_const _) fun z hz h =>
        by
        have h1 : (f c)^[j + 1] 0 = z :=
          by
          have h1 := hgi z hz
          rw [Function.iterate_succ_apply, hf0]; rwa [sub_eq_zero.1 h] at h1
        have h2 := hσ (j + 1) (by omega) hj
        rw [h1] at h2
        rw [mem_ball_zero_iff] at hz; linarith
    set w := (f c)^[n - (j + 1)] 0 with hw
    have hw2 : g 0 = w ^ 2 + c := by
      rw [hg0, show n - j = n - (j + 1) + 1 by omega, Function.iterate_succ_apply']; rfl
    have hsq : ∀ z ∈ ball (0 : ℂ) R, exp (l z / 2) ^ 2 = g z - c := fun z hz => by
      rw [← hle z hz, ← exp_natCast_mul]; congr 1; push_cast; ring
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
    have hs0 : exp (l 0 / 2) = w ∨ exp (l 0 / 2) = -w := by
      refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_; rw [hsq 0 h00, hw2]; ring
    have hes : DifferentiableOn ℂ (fun z => exp (l z / 2)) (ball 0 R) :=
      (hl.div_const _).cexp
    have hfin :
      ∀ (s : ℂ → ℂ),
        (∀ z ∈ ball (0 : ℂ) R, s z ^ 2 = g z - c) →
          ∀ z ∈ ball (0 : ℂ) R, (f c)^[j + 1] (s z) = z :=
      by
      intro s hs z hz
      rw [Function.iterate_succ_apply,
        show f c (s z) = g z by simp only [f]; rw [hs z hz]; ring]
      exact hgi z hz
    rcases hs0 with h | h
    · exact ⟨_, hes, h, hfin _ hsq⟩
    · exact
        ⟨fun z => -exp (l z / 2), hes.neg, by simp only [h, neg_neg],
          hfin _ fun z hz => by rw [neg_sq]; exact hsq z hz⟩

/-- **[Jas26b, Lemma 6.1(a)]**, the part `|A| σ_0 < 128`, from the common boundary point of `D_0`
and another basin. -/
theorem lemma_6_1a (hB : CenterBasins) (hc : IsCycle c n 0 0)
    (ht : ∃ i, 0 < i ∧ i < n ∧ (closure (basin c 0) ∩ closure (basin c i)).Nonempty) :
    ∃ i, 0 < i ∧ i < n ∧ ‖(f c)^[i] 0‖ < 128 * rad (basin c 0) 0 := by
  by_contra! hσ
  obtain ⟨hA, hr, -, -⟩ := radii hB hc
  obtain ⟨B, hBi, hit, hF⟩ := basins_iter hB hc
  set r := rad (basin c 0) 0 with hrdef
  have hn := hc.pos
  have H0 := hBi 0 hn
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hB00 : B 0 0 = 0 := H0.zero
  have hR : 0 < 128 * r := by positivity
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) (128 * r) := mem_ball_self hR
  have hbr := branch hc hR hσ
  obtain ⟨i, hi, hin, y, hy0, hyi⟩ := ht
  have hr0 : ‖deriv (B 0) 0‖ = r := H0.rad_eq.symm
  -- facts about a branch
  have hbf : ∀ (j : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 (128 * r))
      → (∀ z ∈ ball (0 : ℂ) (128 * r), (f c)^[j] (g z) = z) →
      InjOn g (ball 0 (128 * r)) ∧ deriv (f c)^[j] (g 0) * deriv g 0 = 1 := fun j g hg h => by
    refine ⟨fun u hu v hv he => by rw [← h u hu, he, h v hv], ?_⟩
    have h1 := (((differentiable_f c).iterate j) (g 0)).hasDerivAt.comp 0
        (hg.differentiableAt (isOpen_ball.mem_nhds h0R)).hasDerivAt
    refine h1.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds h0R] with z hz using h z hz
  -- `D_0` is contained in the disk of radius `2.1 r`
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → (∀ z : ℂ, ‖z‖ < t ^ 2 → ‖B 0 z‖ ≤ 4 * r)
      → ∀ z : ℂ, ‖z‖ < t → ‖B 0 z‖ ≤ 2.1 * r := by
    intro t ht0 ht1 hP z hz
    obtain ⟨g, hg, hg0, hgi⟩ := hbr (n - 1) (by omega)
    obtain ⟨hginj, hgd⟩ := hbf _ g hg hgi
    have hg0' : g 0 = c := by rw [hg0, show n - (n - 1) = 1 by omega]; simp [f]
    have hsub : ball (0 : ℂ) t ⊆ ball 0 1 := ball_subset_ball ht1
    have hsq : ∀ z ∈ ball (0 : ℂ) t, ‖z ^ 2‖ < t ^ 2 := fun z hz => by
      rw [norm_pow]; rw [mem_ball_zero_iff] at hz; gcongr
    have hsq1 : ∀ z ∈ ball (0 : ℂ) t, z ^ 2 ∈ ball (0 : ℂ) 1 := fun z hz => by
      rw [mem_ball_zero_iff]; exact (hsq z hz).trans_le (pow_le_one₀ ht0.le ht1)
    have hBR : ∀ z ∈ ball (0 : ℂ) t, B 0 (z ^ 2) ∈ ball (0 : ℂ) (128 * r) := fun z hz => by
      rw [mem_ball_zero_iff]; linarith [hP _ (hsq z hz)]
    have h1 := same_lift (c := c) (j := n - 1) (a := fun z => f c (B 0 z)) (b :=
        fun z => g (B 0 (z ^ 2))) ht0
      ((differentiable_f c).comp_differentiableOn (H0.diff.mono hsub))
      (hg.comp ((H0.diff.comp (by fun_prop) hsq1)) hBR)
      (by simp only [hB00, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hg0']; simp [f])
      (by simp only [hB00]
          rw [show f c 0 = g 0 by rw [hg0']; simp [f]]
          exact left_ne_zero_of_mul (hgd ▸ one_ne_zero))
      (fun z hz => by
        rw [hgi _ (hBR z hz), ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hn]
        exact hF z (hsub hz)) z (by simpa using hz)
    simp only [f] at h1
    have hz' : z ∈ ball (0 : ℂ) t := by simpa using hz
    have h2 := growth_R hR hg hginj (z := B 0 (z ^ 2)) (q := 1 / 32) (by norm_num)
        (by linarith [hP _ (hsq z hz')])
    rw [← h1, hg0', add_sub_cancel_right, norm_pow] at h2
    have h3 : ‖deriv g 0‖ = r := by
      have h4 := congrArg norm hgd
      rw [hg0', norm_mul, norm_one] at h4
      have h5 : ‖lead c n‖ * ‖deriv g 0‖ = ‖lead c n‖ * r := by rw [hA]; exact h4
      exact mul_left_cancel₀ (norm_pos_iff.2 (lead_ne hc)).ne' h5
    rw [h3] at h2
    refine le_of_sq_le_sq (h2.trans ?_) (by positivity)
    rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg r]
  have hall : ∀ m : ℕ, ∀ t : ℝ, 0 < t → t < 1 → t ^ (2 ^ m) ≤ 1 / 2 → ∀ z : ℂ,
      ‖z‖ < t → ‖B 0 z‖ ≤ 4 * r := by
    intro m
    induction m with
    | zero =>
      intro t _ _ ht2 z hz
      rw [pow_zero, pow_one] at ht2
      have h1 := MLC.Koebe.growth H0.diff H0.inj (z := z) (by linarith)
      rw [hB00, sub_zero, hr0] at h1
      refine h1.trans ?_
      have h2 := norm_nonneg z
      rw [div_le_iff₀ (by nlinarith)]
      have h3 : ‖z‖ ≤ 4 * (1 - ‖z‖) ^ 2 := by nlinarith
      nlinarith
    | succ m ih =>
      intro t h0 h1 h2 z hz
      have h3 := hstep t h0 h1.le (fun w hw => ih (t ^ 2) (by positivity)
          (pow_lt_one₀ h0.le h1 two_ne_zero)
        (by rw [← pow_mul, ← pow_succ']; exact h2) w hw) z hz
      linarith
  have hD0 : ∀ z : ℂ, ‖z‖ < 1 → ‖B 0 z‖ ≤ 2.1 * r := by
    intro z hz
    obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hz one_half_lt_one)
    have ht0 : 0 < t := lt_of_lt_of_le one_half_pos ((le_max_right _ _).trans ht1.le)
    obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht2).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_le_const one_half_pos).exists
    refine hstep t ht0 ht2.le (fun w hw => hall m t ht0 ht2 hm w (hw.trans_le ?_))
        z ((le_max_left _ _).trans_lt ht1)
    nlinarith
  have hcl0 : closure (basin c 0) ⊆ closedBall 0 (2.1 * r) := by
    refine closure_minimal ?_ isClosed_closedBall
    rw [← H0.image]; rintro _ ⟨z, hz, rfl⟩
    simpa using hD0 z (by simpa using hz)
  -- `D_i` is far away
  obtain ⟨g, hg, hg0, hgi⟩ := hbr (n - i) (by omega)
  obtain ⟨hginj, hgd⟩ := hbf _ g hg hgi
  rw [show n - (n - i) = i by omega] at hg0
  have hwi := hσ i hi hin
  have hq : 128 * r * ‖deriv g 0‖ / 4 ≤ ‖(f c)^[i] 0‖ := by
    by_contra! h1
    obtain ⟨z, hz, hz0⟩ := MLC.Chart.Koebe.quarter MLC.koebe hR hg hginj (show (0 : ℂ) ∈ _ by
      rw [mem_ball_iff_norm, hg0, zero_sub, norm_neg]; exact h1)
    have h2 := hgi z hz
    rw [hz0] at h2
    have h3 := hσ (n - i) (by omega) (by omega)
    rw [h2] at h3
    rw [mem_ball_zero_iff] at hz; linarith
  have hBR : MapsTo (B 0) (ball 0 1) (ball 0 (128 * r)) := fun z hz => by
    rw [mem_ball_zero_iff]; linarith [hD0 z (by simpa using hz)]
  have hBg := same_lift (c := c) (j := n - i) (a := B i) (b := fun z => g (B 0 z))
      one_pos (hBi i hin).diff (hg.comp H0.diff hBR)
    (by simp only [hB00, hg0]; exact (hBi i hin).zero)
    (by rw [(hBi i hin).zero, ← hg0]; exact left_ne_zero_of_mul (hgd ▸ one_ne_zero))
    (fun z hz => by rw [hit i hi hin z hz, hgi _ (hBR hz)])
  have hcli : closure (basin c i) ⊆ {y | 100 * r ≤ ‖y‖} := by
    refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm)
    rw [← (hBi i hin).image]; rintro _ ⟨z, hz, rfl⟩
    rw [mem_ofPred_eq, hBg z hz]
    have h1 := growth_R hR hg hginj (z := B 0 z) (q := 1 / 32) (by norm_num)
        (by linarith [hD0 z (by simpa using hz)])
    have h2 := norm_sub_norm_le (g 0) (g (B 0 z))
    rw [norm_sub_rev, hg0] at h2
    rw [hg0] at h1
    have h3 : ‖deriv g 0‖ * (1 / 32 * (128 * r)) / (1 - 1 / 32) ^ 2 ≤ 0.15 * ‖(f c)^[i] 0‖ := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    linarith
  have h1 := hcl0 hy0
  have h2 : 100 * r ≤ ‖y‖ := hcli hyi
  rw [mem_closedBall_zero_iff] at h1
  linarith

end

section

/-- Harnack's inequality for `log |M/W|`, with a constant that depends on the radii only -/
lemma harnack_log {R ρ : ℝ} (hR : 0 < R) (hρ : ρ < R) :
    ∃ T : ℝ,
      0 < T ∧
        ∀ (W : ℂ → ℂ) (M : ℝ),
          0 < M →
            DifferentiableOn ℂ W (ball 0 R) →
              (∀ z ∈ ball (0 : ℂ) R, W z ≠ 0 ∧ ‖W z‖ < M) →
                ∀ u v : ℂ,
                  ‖u‖ ≤ ρ →
                    ‖v‖ ≤ ρ →
                      u = 0 ∨ v = 0 → Real.log (M / ‖W u‖) ≤ T * Real.log (M / ‖W v‖) :=
  by
  have hθ : ρ / R < 1 := by rwa [div_lt_one hR]
  have hT0 : 0 < 2 / (1 - ρ / R) := div_pos two_pos (by linarith)
  refine ⟨2 / (1 - ρ / R), hT0, fun W M hM hW hW0 u v hu hv huv => ?_⟩
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  obtain ⟨l, hl, hle⟩ :=
    exists_log_ball hR (q := fun z => M / W z)
      ((differentiableOn_const _).div hW fun z hz => (hW0 z hz).1) fun z hz =>
      div_ne_zero hMc (hW0 z hz).1
  have hre : ∀ z ∈ ball (0 : ℂ) R, (l z).re = Real.log (M / ‖W z‖) := fun z hz =>
    by
    have h1 := congrArg norm (hle z hz)
    rw [norm_exp, norm_div, norm_real, Real.norm_of_nonneg hM.le] at h1
    rw [← h1, Real.log_exp]
  have hm : ∀ w : ℂ, ‖w‖ < 1 → (R : ℂ) * w ∈ ball (0 : ℂ) R := fun w hw => by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le];
    exact mul_lt_of_lt_one_right hR hw
  have hs : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖w / R‖ ≤ ρ / R := fun w hw => by
    rw [norm_div, norm_real, Real.norm_of_nonneg hR.le]; gcongr
  have hpos : ∀ w : ℂ, ‖w‖ < 1 → 0 < (l (R * w)).re := fun w hw =>
    by
    rw [hre _ (hm w hw)]
    refine Real.log_pos ?_
    rw [one_lt_div (norm_pos_iff.2 (hW0 _ (hm w hw)).1)]
    exact (hW0 _ (hm w hw)).2
  have hu1 := hs u hu
  have hv1 := hs v hv
  have hh :=
    (harnack (h := fun w => l (R * w))
        (hl.comp (by fun_prop) fun w hw => hm w (by simpa using hw)) hpos (u := u / R) (v :=
        v / R) (hu1.trans_lt hθ) (hv1.trans_lt hθ)).1
  have hφ : ‖φ (v / R) (u / R)‖ ≤ ρ / R :=
    by
    rcases huv with rfl | rfl
    · simpa [φ] using hv1
    · simpa [φ] using hu1
  have hp := hpos (v / R) (hv1.trans_lt hθ)
  simp only [mul_div_cancel₀ _ hRc] at hh hp
  rw [← hre u (by rw [mem_ball_zero_iff]; linarith), ←
    hre v (by rw [mem_ball_zero_iff]; linarith)]
  refine hh.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  have := norm_nonneg (φ (v / R) (u / R))
  gcongr; linarith

section
variable {κ C₁ εF : ℝ}

/-- `V_H/z_{n₋}` -/
noncomputable def WW (ψ : ℂ → ℂ) (nm k : ℕ) (μ : ℂ) : ℂ := V ψ (k * nm) μ / zz ψ nm μ

lemma zn_ne (h41 : L41 κ εF) {ψp ψ : ℂ → ℂ} {nm k : ℕ} (S : Sat κ C₁ ψp ψ nm k) {μ : ℂ}
    (hμ : ‖μ‖ < 1 + εF / 4) : zz ψ nm μ ≠ 0 :=
  zz_ne h41 S.comp hμ (i := nm) (j := 0) S.lt.2.le (Nat.zero_le _) S.lt.1.ne' fun _ =>
    ⟨S.lt.2, by have := S.lt; omega⟩

lemma WW_facts (hF0 : 0 < εF) (hFκ : εF ≤ κ / 2) (h41 : L41 κ εF) {ψp ψ : ℂ → ℂ} {nm k : ℕ}
    (S : Sat κ C₁ ψp ψ nm k) :
    DifferentiableOn ℂ (WW ψ nm k) (ball 0 (1 + εF / 4)) ∧
      ∀ μ : ℂ, ‖μ‖ < 1 + εF / 4 → WW ψ nm k μ ≠ 0 :=
  by
  constructor
  · refine
      (V_diff hF0 hFκ S.comp).div (fun μ hμ => ?_) fun μ hμ =>
        zn_ne h41 S (by simpa using hμ)
    exact
      (zz_diff S.comp nm (by rw [mem_ball_zero_iff] at hμ; linarith)).differentiableWithinAt
  · exact fun μ hμ => div_ne_zero (V_ne hF0 hFκ h41 S.comp hμ) (zn_ne h41 S hμ)

/-- the upper bound in (8.2) -/
lemma WW_upper (hS : Schottky) (hF0 : 0 < εF) (hFκ : εF ≤ κ / 2) (h41 : L41 κ εF) :
    ∃ C₀ : ℝ,
      0 < C₀ ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ),
          Sat κ C₁ ψp ψ nm k → ∀ μ : ℂ, ‖μ‖ < 1 + 3 * εF / 16 → ‖WW ψ nm k μ‖ ≤ C₀ :=
  by
  obtain ⟨C₀, hC₀, hom⟩ :=
    omit_bound hS (R' := 1 + 3 * εF / 16) (R := 1 + εF / 4) (by positivity) (by linarith)
  refine ⟨C₀, hC₀, fun ψp ψ nm k S => ?_⟩
  obtain ⟨hnm, hnn⟩ := S.lt
  have hzd : ∀ j, DifferentiableOn ℂ (zz ψ j) (ball 0 (1 + εF / 4)) := fun j μ hμ =>
    (zz_diff S.comp j (by rw [mem_ball_zero_iff] at hμ; linarith)).differentiableWithinAt
  have hzne : ∀ μ ∈ ball (0 : ℂ) (1 + εF / 4), zz ψ nm μ ≠ 0 := fun μ hμ =>
    zn_ne h41 S (by simpa using hμ)
  have hq :=
    hom (fun μ => zz ψ (k * nm) μ / zz ψ nm μ) ((hzd _).div (hzd nm) hzne)
      (by simp only [zz_zero S.comp, zero_div])
      (fun μ hμ h0 =>
        div_ne_zero
          (zz_ne h41 S.comp (by simpa using hμ) (i := k * nm) (j := 0) le_rfl
            (Nat.zero_le _) (by omega) fun h => absurd h h0)
          (hzne μ hμ))
      (fun μ hμ h1 => by
        have hμ' := hzne μ hμ
        rw [mem_ball_zero_iff] at hμ
        by_cases h0 : μ = 0
        · subst h0; simp [zz_zero S.comp] at h1
        · rw [div_eq_one_iff_eq hμ'] at h1
          exact
            zz_ne h41 S.comp hμ (i := k * nm) (j := nm) le_rfl hnn.le hnn.ne'
              (fun h => absurd h h0) h1)
  have hup1 : ∀ μ : ℂ, μ ≠ 0 → ‖μ‖ < 1 + 3 * εF / 16 → ‖WW ψ nm k μ‖ ≤ C₀ := fun μ h0 hμ =>
    by
    have h1 := hq μ (by simpa using hμ)
    have h2 := norm_pos_iff.2 h0
    have h3 : WW ψ nm k μ = zz ψ (k * nm) μ / zz ψ nm μ / μ := by
      rw [WW, V_of_ne S.comp h0]; ring
    rw [h3, norm_div, div_le_iff₀ h2]; exact h1
  intro μ hμ
  by_cases h0 : μ = 0
  · subst h0
    have h1 : Tendsto (fun μ => ‖WW ψ nm k μ‖) (𝓝[≠] 0) (𝓝 ‖WW ψ nm k 0‖) :=
      (((WW_facts hF0 hFκ h41 S).1.differentiableAt
              (isOpen_ball.mem_nhds
                (mem_ball_self (by linarith)))).continuousAt.norm.tendsto).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by positivity : 0 < 1 + 3 * εF / 16))] with
      μ h2 h3
    exact hup1 μ h2 (by simpa using h3)
  · exact hup1 μ h0 hμ

/-- the lower bound in (8.2) at the center -/
lemma WW_center (hS : Schottky) (hBl : BlaschkeModel) (hB : CenterBasins)
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 0 < C₁) (hF0 : 0 < εF) (hFκ : εF ≤ κ / 2)
    (h41 : L41 κ εF) :
    ∃ (C₂ : ℝ) (E : ℕ),
      0 < C₂ ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ), Sat κ C₁ ψp ψ nm k → 1 ≤ C₂ * k ^ E * ‖WW ψ nm k 0‖ :=
  by
  obtain ⟨C₂, E, hC₂, hσ⟩ := sigma_low hS hκ hC hBl hF0 hFκ h41
  refine ⟨256 * C₂, E, by positivity, fun ψp ψ nm k S => ?_⟩
  obtain ⟨i, hi, hin, h6⟩ := lemma_6_1a hB (center_cycle S.comp) S.touch
  have h7 := hσ ψp ψ nm k S i hi hin
  have h8 := norm_V_zero hB S.comp hκ.1
  have h9 := norm_pos_iff.2 (zn_ne h41 S (μ := 0) (by simp; linarith))
  have h6' : ‖zz ψ i 0‖ ≤ 256 * ‖V ψ (k * nm) 0‖ := by rw [h8]; exact h6.le.trans_eq (by ring)
  rw [WW, norm_div, mul_div_assoc', le_div_iff₀ h9, one_mul]
  calc
    _ ≤ C₂ * k ^ E * (256 * ‖V ψ (k * nm) 0‖) := h7.trans (by gcongr)
    _ = _ := by ring

/--
**[Jas26b, Lemma 8.3]** with `ε_D = ε_F/8`. The constants depend on `κ`, `C₁`, `ε_F` only.
-/
theorem lemma_8_3 (hS : Schottky) (hBl : BlaschkeModel) (hB : CenterBasins)
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 0 < C₁) (hF0 : 0 < εF) (hFκ : εF ≤ κ / 2)
    (h41 : L41 κ εF) :
    ∃ εD C : ℝ,
      0 < εD ∧
        εD ≤ εF / 8 ∧
          1 ≤ C ∧
            ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ),
              Sat κ C₁ ψp ψ nm k →
                DifferentiableOn ℂ (fun μ => V ψ (k * nm) μ / zz ψ nm μ)
                    (ball 0 (1 + 2 * εD)) ∧
                  (∀ μ : ℂ, ‖μ‖ < 1 + 2 * εD → V ψ (k * nm) μ / zz ψ nm μ ≠ 0) ∧
                    ∀ μ : ℂ,
                      ‖μ‖ < 1 + εD →
                        (k : ℝ) ^ (-C) ≤ ‖V ψ (k * nm) μ / zz ψ nm μ‖ ∧
                          ‖V ψ (k * nm) μ / zz ψ nm μ‖ ≤ C :=
  by
  obtain ⟨C₀, hC₀, hup⟩ := WW_upper (C₁ := C₁) hS hF0 hFκ h41
  obtain ⟨C₂, E, hC₂, hcen⟩ := WW_center hS hBl hB hκ hC hF0 hFκ h41
  obtain ⟨T, hT, hha⟩ :=
    harnack_log (R := 1 + 3 * εF / 16) (ρ := 1 + εF / 8) (by positivity) (by linarith)
  have hl2 := Real.log_pos one_lt_two
  set M := C₀ + 1 with hM
  have hM0 : 0 < M := by positivity
  set A := max 0 (Real.log (M * C₂)) / Real.log 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine
    ⟨εF / 8, max (max C₀ (T * (A + E))) 1, by positivity, le_rfl, le_max_right _ _,
      fun ψp ψ nm k S => ?_⟩
  have e2 : 1 + 2 * (εF / 8) = 1 + εF / 4 := by ring
  rw [e2]
  obtain ⟨hWd, hW0⟩ := WW_facts hF0 hFκ h41 S
  refine ⟨hWd, hW0, fun μ hμ => ?_⟩
  have hu := hup ψp ψ nm k S
  refine ⟨?_, (hu μ (by linarith)).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  change _ ≤ ‖WW ψ nm k μ‖
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast S.two_le
  have hkp : (0 : ℝ) < k := by linarith
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log two_pos hk0
  have hW00 := norm_pos_iff.2 (hW0 0 (by simp; linarith))
  have hWμ := norm_pos_iff.2 (hW0 μ (by linarith))
  have h1 :=
    hha (WW ψ nm k) M hM0 (hWd.mono (ball_subset_ball (by linarith)))
      (fun z hz => by
        rw [mem_ball_zero_iff] at hz
        exact ⟨hW0 z (by linarith), (hu z hz).trans_lt (by rw [hM]; linarith)⟩)
      μ 0 hμ.le (by rw [norm_zero]; positivity) (.inr rfl)
  have h2 : Real.log (M / ‖WW ψ nm k 0‖) ≤ (A + E) * Real.log k :=
    by
    have h12 : M / ‖WW ψ nm k 0‖ ≤ M * C₂ * k ^ E :=
      by
      rw [div_le_iff₀ hW00]
      calc
        M = M * 1 := (mul_one _).symm
        _ ≤ M * (C₂ * k ^ E * ‖WW ψ nm k 0‖) := by gcongr; exact hcen ψp ψ nm k S
        _ = _ := by ring
    have h13 := Real.log_le_log (div_pos hM0 hW00) h12
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h13
    have h14 : Real.log (M * C₂) ≤ A * Real.log k := by
      calc
        _ ≤ max 0 (Real.log (M * C₂)) := le_max_right _ _
        _ = A * Real.log 2 := by rw [hA]; field_simp
        _ ≤ _ := by gcongr
    linarith
  have h3 : Real.log (M / ‖WW ψ nm k μ‖) ≤ max (max C₀ (T * (A + E))) 1 * Real.log k := by
    calc
      _ ≤ T * ((A + E) * Real.log k) := h1.trans (by gcongr)
      _ = T * (A + E) * Real.log k := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
          (by linarith)
  rw [Real.rpow_def_of_pos hkp, ← Real.le_log_iff_exp_le hWμ]
  rw [Real.log_div hM0.ne' hWμ.ne'] at h3
  linarith [Real.log_nonneg (show 1 ≤ M by rw [hM]; linarith)]

end

end

section

/-! ## The delay, Section 8.2 -/

/--
**PROVED where used** (`ParamFacts.motion_of_boe`; Böttcher coordinates near `∞` and their
dependence on the parameter: Douady-Hubbard; [Mil90, 6.7, 17.3 and Section 18]). `Y w c` is
the point with Böttcher coordinate `w` for `f_c`. It is defined and holomorphic in `c` as long as
the critical point lies below
it, `G_c(0) < log |w|`, its height is `log |w|`, and every point above the critical point is of
this form.
-/
def BoettcherMotion : Prop :=
  ∃ Y : ℂ → ℂ → ℂ,
    (∀ w : ℂ,
        1 < ‖w‖ →
          ∀ c : ℂ,
            Gr c 0 < Real.log ‖w‖ →
              DifferentiableAt ℂ (Y w) c ∧ Gr c (Y w c) = Real.log ‖w‖) ∧
      ∀ c z : ℂ, Gr c 0 < Gr c z → ∃ w : ℂ, 1 < ‖w‖ ∧ Real.log ‖w‖ = Gr c z ∧ Y w c = z

lemma U_two (z : ℂ) (hz : z ≠ 0) : U (2 * z) ≤ 2 * U z ∧ U z ≤ 2 * U (2 * z) := by
  have hl2 := Real.log_pos one_lt_two
  have hl2' := Real.log_two_lt_d9
  have h1 : Real.log ‖2 * z‖ = Real.log 2 + Real.log ‖z‖ := by
    rw [norm_mul, Complex.norm_ofNat, Real.log_mul two_ne_zero (norm_ne_zero_iff.2 hz)]
  unfold U
  rw [h1]
  have h2 := abs_add_le (Real.log 2) (Real.log ‖z‖)
  have h3 := abs_add_le (Real.log 2 + Real.log ‖z‖) (-Real.log 2)
  rw [add_neg_cancel_comm, abs_neg] at h3
  rw [abs_of_pos hl2] at h2 h3
  constructor <;> linarith [abs_nonneg (Real.log ‖z‖), abs_nonneg (Real.log 2 + Real.log ‖z‖)]

/--
a function that omits `0` and the value `μ`: comparison between `0` and the points of modulus
`1/2`, and a lower bound at `0`
-/
lemma omit_id (hS : Schottky) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ g : ℂ → ℂ,
          DifferentiableOn ℂ g (ball 0 1) →
            (∀ μ ∈ ball (0 : ℂ) 1, g μ ≠ 0 ∧ g μ ≠ μ) →
              1 ≤ C * ‖g 0‖ ∧
                ∀ v : ℂ, ‖v‖ = 1 / 2 → U (g v) ≤ C * U (g 0) ∧ U (g 0) ≤ C * U (g v) :=
  by
  obtain ⟨C₀, hC₀, hom⟩ := omit_bound hS (R' := 3 / 4) (R := 1) (by norm_num) (by norm_num)
  obtain ⟨T, hT, hha⟩ := harnack_log (R := 3 / 4) (ρ := 1 / 2) (by norm_num) (by norm_num)
  set M := C₀ + 1 with hM
  have hM1 : 1 ≤ M := by linarith
  have hlM := Real.log_nonneg hM1
  have hK : 1 ≤ (1 + Real.log M) * (1 + T) := by nlinarith [mul_nonneg hlM hT.le]
  refine ⟨M + (1 + Real.log M) * (1 + T), by linarith, fun g hg hg0 => ?_⟩
  have hgi : DifferentiableOn ℂ (fun μ => (g μ)⁻¹) (ball 0 1) :=
    hg.inv fun μ hμ => (hg0 μ hμ).1
  have h1 :=
    hom (fun μ => μ * (g μ)⁻¹) (differentiableOn_id.mul hgi) (by simp)
      (fun μ hμ h => mul_ne_zero h (inv_ne_zero (hg0 μ hμ).1))
      (fun μ hμ h => by rw [mul_inv_eq_one₀ (hg0 μ hμ).1] at h; exact (hg0 μ hμ).2 h.symm)
  have h2 : ∀ μ : ℂ, μ ≠ 0 → ‖μ‖ < 3 / 4 → ‖(g μ)⁻¹‖ ≤ C₀ := fun μ h0 hμ =>
    by
    have h3 := h1 μ (by simpa using hμ)
    rw [norm_mul, mul_comm] at h3
    exact le_of_mul_le_mul_right h3 (norm_pos_iff.2 h0)
  have h3 : ∀ μ : ℂ, ‖μ‖ < 3 / 4 → ‖(g μ)⁻¹‖ ≤ C₀ := fun μ hμ =>
    by
    by_cases h0 : μ = 0
    · subst h0
      have h4 : Tendsto (fun μ => ‖(g μ)⁻¹‖) (𝓝[≠] 0) (𝓝 ‖(g 0)⁻¹‖) :=
        ((hgi.differentiableAt
                (isOpen_ball.mem_nhds
                  (mem_ball_self one_pos))).continuousAt.norm.tendsto).mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto h4 ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 3 / 4))] with μ
        h5 h6
      exact h2 μ h5 (by simpa using h6)
    · exact h2 μ h0 hμ
  have hne : ∀ μ : ℂ, ‖μ‖ < 3 / 4 → g μ ≠ 0 := fun μ hμ =>
    (hg0 μ (by rw [mem_ball_zero_iff]; linarith)).1
  have key :
    ∀ u v : ℂ,
      ‖u‖ ≤ 1 / 2 →
        ‖v‖ ≤ 1 / 2 → u = 0 ∨ v = 0 → U (g u) ≤ (1 + Real.log M) * (1 + T) * U (g v) :=
    by
    intro u v hu hv huv
    have h4 :=
      hha (fun μ => (g μ)⁻¹) M (by linarith) (hgi.mono (ball_subset_ball (by norm_num)))
        (fun z hz => by
          rw [mem_ball_zero_iff] at hz
          exact ⟨inv_ne_zero (hne z hz), (h3 z hz).trans_lt (by linarith)⟩)
        u v hu hv huv
    have h5 :
      ∀ w : ℂ,
        ‖w‖ ≤ 1 / 2 →
          Real.log (M / ‖(g w)⁻¹‖) = Real.log M + Real.log ‖g w‖ ∧
            0 ≤ Real.log M + Real.log ‖g w‖ :=
      by
      intro w hw
      have h6 := norm_pos_iff.2 (hne w (by linarith))
      have h7 : Real.log (M / ‖(g w)⁻¹‖) = Real.log M + Real.log ‖g w‖ := by
        rw [norm_inv, div_inv_eq_mul, Real.log_mul (by linarith) h6.ne']
      refine ⟨h7, h7 ▸ Real.log_nonneg ?_⟩
      rw [one_le_div (by rw [norm_inv]; positivity)]; linarith [h3 w (by linarith)]
    obtain ⟨a1, a2⟩ := h5 u hu
    obtain ⟨b1, b2⟩ := h5 v hv
    rw [a1, b1] at h4
    have h8 := abs_nonneg (Real.log ‖g v‖)
    have h9 : |Real.log ‖g u‖| ≤ Real.log M + (Real.log M + Real.log ‖g u‖) :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h10 := le_abs_self (Real.log ‖g v‖)
    have h11 : T * (Real.log M + Real.log ‖g v‖) ≤ T * (Real.log M + |Real.log ‖g v‖|) := by
      gcongr
    have h12 :
      (1 + Real.log M) * (1 + T) * (1 + |Real.log ‖g v‖|) =
        1 + Real.log M + T * (Real.log M + |Real.log ‖g v‖|) + T +
            (1 + Real.log M) * |Real.log ‖g v‖| +
          T * Real.log M * |Real.log ‖g v‖| :=
      by ring
    have h13 : 0 ≤ T * Real.log M * |Real.log ‖g v‖| := by positivity
    have h14 : 0 ≤ (1 + Real.log M) * |Real.log ‖g v‖| := by positivity
    unfold U
    rw [h12]; linarith
  have hn0 := norm_pos_iff.2 (hne 0 (by simp))
  constructor
  · have h4 := h3 0 (by simp)
    rw [norm_inv, inv_le_iff_one_le_mul₀ hn0] at h4
    nlinarith
  · intro v hv
    have a := key v 0 hv.le (by simp) (.inr rfl)
    have b := key 0 v (by simp) hv.le (.inl rfl)
    have := one_le_U (g 0); have := one_le_U (g v)
    constructor <;> nlinarith

/--
**The comparison between the center and a unit point** in the proof of Lemma 8.1: `1 + |log |g||`
changes at most by the factor
`C j^E`, with constants that do not depend on the component, on `j` and on the point `y`. -/
lemma compare (hS : Schottky) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hF0 : 0 < εF)
    (hFκ : εF ≤ κ / 2) (h41 : L41 κ εF) {Y : ℂ → ℂ → ℂ}
    (hY :
      ∀ w : ℂ,
        1 < ‖w‖ →
          ∀ c : ℂ,
            Gr c 0 < Real.log ‖w‖ →
              DifferentiableAt ℂ (Y w) c ∧ Gr c (Y w c) = Real.log ‖w‖) :
    ∃ (C : ℝ) (E : ℕ),
      1 ≤ C ∧
        ∀ (ψ : ℂ → ℂ) (n : ℕ),
          Comp κ ψ n →
            ∀ (j : ℕ) (w ζ : ℂ),
              2 ≤ j →
                1 < ‖w‖ →
                  ((2 : ℝ) ^ ((j - 1) * n))⁻¹ ≤ Real.log ‖w‖ →
                    ‖ζ‖ = 1 →
                      1 ≤ C * ‖Y w (ψ 0) / V ψ n 0‖ ∧
                        U (Y w (ψ ζ) / V ψ n ζ) ≤ C * j ^ E * U (Y w (ψ 0) / V ψ n 0) ∧
                          U (Y w (ψ 0) / V ψ n 0) ≤ C * j ^ E * U (Y w (ψ ζ) / V ψ n ζ) :=
  by
  obtain ⟨C₁, hC₁, h1⟩ := omit_id hS
  obtain ⟨C₂, E, hC₂, h2⟩ := radial hS
  have hεi : 1 ≤ 1 / εF := by rw [le_div_iff₀ hF0]; linarith [hκ.2]
  have hεE : 1 ≤ (1 / εF) ^ E := one_le_pow₀ hεi
  refine
    ⟨2 * (C₁ * C₂ * (1 / εF) ^ E), 2 * E, by
      nlinarith [mul_le_mul hC₁ hC₂ zero_le_one (by linarith)],
      fun ψ n hψ j w ζ hj hw hjw hζ => ?_⟩
  have hj0 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj2 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  set δ := εF / (j : ℝ) ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ ≤ εF / 4 := by rw [hδ]; gcongr
  have hδ8 : δ ≤ 1 / 8 := by
    linarith [hκ.2]
      -- the heights
  have hh :
    ∀ μ : ℂ,
      ‖μ‖ < 1 + δ → Gr (ψ μ) 0 < Real.log ‖w‖ ∧ (2 : ℝ) ^ n * Gr (ψ μ) 0 < Real.log ‖w‖ :=
    fun μ hμ => by
    have h3 := (h41 ψ n hψ j μ hj hμ).1
    have h4 : (2 : ℝ) ^ n * Gr (ψ μ) 0 < Real.log ‖w‖ :=
      by
      refine lt_of_lt_of_le ?_ hjw
      have e : ((2 : ℝ) ^ ((j - 1) * n))⁻¹ = 2 ^ n * ((2 : ℝ) ^ (j * n))⁻¹ :=
        by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
        rw [Nat.add_sub_cancel, add_mul, one_mul, pow_add]; field_simp
      rw [e]; gcongr
    refine
      ⟨lt_of_le_of_lt (le_mul_of_one_le_left (Gr_nonneg _ _) (one_le_pow₀ one_le_two)) h4,
        h4⟩
  set g : ℂ → ℂ := fun μ => Y w (ψ μ) / V ψ n μ with hg
  have hVn : ∀ μ : ℂ, ‖μ‖ < 1 + δ → V ψ n μ ≠ 0 := fun μ hμ =>
    V_ne hF0 hFκ h41 hψ (by linarith)
  have hgd : ∀ μ : ℂ, ‖μ‖ < 1 + δ → DifferentiableAt ℂ g μ := fun μ hμ =>
    by
    have h3 :=
      (hY w hw _ (hh μ hμ).1).1.comp μ (hψ.analytic (by linarith [hκ.1])).differentiableAt
    exact
      h3.div
        ((V_diff hF0 hFκ hψ).differentiableAt
          (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)))
        (hVn μ hμ)
  have hg0 : ∀ μ : ℂ, ‖μ‖ < 1 + δ → g μ ≠ 0 := fun μ hμ =>
    by
    refine div_ne_zero (fun h3 => ?_) (hVn μ hμ)
    have h4 := (hY w hw _ (hh μ hμ).1).2
    rw [h3] at h4; exact (hh μ hμ).1.ne h4
  have hgμ : ∀ μ : ℂ, ‖μ‖ < 1 + δ → g μ ≠ μ := fun μ hμ h3 =>
    by
    by_cases h0 : μ = 0
    · subst h0; exact hg0 0 hμ h3
    · simp only [hg] at h3
      rw [div_eq_iff (hVn μ hμ), V_of_ne hψ h0, mul_div_cancel₀ _ h0] at h3
      have h4 := (hY w hw _ (hh μ hμ).1).2
      rw [h3, zz, Gr_iter] at h4
      exact (hh μ hμ).2.ne h4
  obtain ⟨a0, a1⟩ :=
    h1 g
      (fun μ hμ =>
        (hgd μ (by rw [mem_ball_zero_iff] at hμ; linarith)).differentiableWithinAt)
      (fun μ hμ => by
        rw [mem_ball_zero_iff] at hμ
        exact ⟨hg0 μ (by linarith), hgμ μ (by linarith)⟩)
  obtain ⟨a2, a3⟩ := a1 (ζ / 2) (by rw [norm_div, hζ, Complex.norm_ofNat])
  obtain ⟨b1, b2⟩ :=
    h2 δ (fun μ => g μ / μ) ζ hδ0 hδ8 hζ fun μ h0 hμ =>
      ⟨(hgd μ hμ).div differentiableAt_id h0, div_ne_zero (hg0 μ hμ) h0, fun h3 =>
        hgμ μ hμ ((div_eq_one_iff_eq h0).1 h3)⟩
  have hζ0 : ζ ≠ 0 :=
    norm_pos_iff.1
      (by rw [hζ]; exact one_pos)
        -- `g/μ` against `g`
  have e1 : U (g ζ / ζ) = U (g ζ) := by unfold U; rw [norm_div, hζ, div_one]
  have e2' : ∀ x : ℂ, ‖x / (ζ / 2)‖ = ‖2 * x‖ := fun x => by
    rw [norm_div, norm_div, hζ, norm_mul, Complex.norm_ofNat]; ring
  have e2 : U (g (ζ / 2) / (ζ / 2)) = U (2 * g (ζ / 2)) := by unfold U; rw [e2']
  simp only [e1, e2] at b1 b2
  obtain ⟨c1, c2⟩ :=
    U_two (g (ζ / 2)) (hg0 _ (by rw [norm_div, hζ, Complex.norm_ofNat]; linarith))
  have e3 : (1 / δ) ^ E = (1 / εF) ^ E * (j : ℝ) ^ (2 * E) := by
    rw [hδ, one_div_div, div_pow, one_div, inv_pow, ← pow_mul]; ring
  rw [e3] at b1 b2
  set X := C₂ * ((1 / εF) ^ E * (j : ℝ) ^ (2 * E)) with hX
  have hX0 : 0 < X := by positivity
  have e4 : 2 * (C₁ * C₂ * (1 / εF) ^ E) * (j : ℝ) ^ (2 * E) = 2 * C₁ * X := by rw [hX]; ring
  change 1 ≤ _ * ‖g 0‖ ∧ U (g ζ) ≤ _ * U (g 0) ∧ U (g 0) ≤ _ * U (g ζ)
  rw [e4]
  refine ⟨a0.trans ?_, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : 1 ≤ C₂ * (1 / εF) ^ E := one_le_mul_of_one_le_of_one_le hC₂ hεE
    calc
      C₁ = C₁ * 1 := (mul_one _).symm
      _ ≤ C₁ * (C₂ * (1 / εF) ^ E) := by gcongr
      _ ≤ _ := by
        nlinarith [mul_pos (by linarith : 0 < C₁) (by linarith : 0 < C₂ * (1 / εF) ^ E)]
  · calc
      U (g ζ) ≤ X * U (2 * g (ζ / 2)) := b1
      _ ≤ X * (2 * (C₁ * U (g 0))) := by gcongr; exact c1.trans (by gcongr)
      _ = _ := by ring
  · calc
      U (g 0) ≤ C₁ * U (g (ζ / 2)) := a3
      _ ≤ C₁ * (2 * (X * U (g ζ))) := by gcongr; exact c2.trans (by gcongr)
      _ = _ := by ring

end

section

/--
**The exterior point** `y` at the depth `τ n`, `G(y) = 2^{-τ n}`, with `|y| ≤ 3 r_0` (the paper
has `2 r_0`, by compactness)
-/
lemma exists_exterior (hΩ : OmegaRiemann) (hB : CenterBasins) {c : ℂ} {n : ℕ}
    (hc : IsCycle c n 0 0) :
    ∃ y : ℂ, Gr c y = (2 : ℝ) ^ (-((delay c n : ℝ) * n)) ∧ ‖y‖ ≤ 3 * rad (basin c 0) 0 :=
  by
  obtain ⟨-, hr, -, -⟩ := radii hB hc
  set s : ℝ := (delay c n : ℝ) * n with hs
  obtain ⟨φ, H⟩ := hΩ c (orbit_bdd hc) s 0 (zero_mem_Om hc 0 s)
  have hl2 := Real.log_pos one_lt_two
  have h1 : rad (Om c s) 0 ≤ 2 * rad (basin c 0) 0 :=
    by
    have h2 := (delay_spec hΩ hB hc).2
    rw [ups, Real.log_le_log_iff (div_pos H.rad_pos hr) two_pos, div_le_iff₀ hr] at h2
    exact h2
  have h2 : ¬ball (0 : ℂ) (3 * rad (basin c 0) 0) ⊆ Om c s := fun h => by
    have := H.le_rad (by positivity) h; linarith
  obtain ⟨y₁, hy1, hy2⟩ := not_subset.1 h2
  rw [mem_Om, not_lt] at hy2
  have hcont : ContinuousOn (fun t : ℝ => Gr c (t * y₁)) (Icc 0 1) :=
    ((Gr_continuous c).comp
        (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * y₁)).continuousOn
  obtain ⟨t, ht, hty⟩ :=
    intermediate_value_Icc zero_le_one hcont
      (show (2 : ℝ) ^ (-s) ∈ _
        by
        simp only [ofReal_zero, zero_mul, ofReal_one, one_mul]
        exact ⟨by rw [orbit_bdd hc]; positivity, hy2⟩)
  refine ⟨t * y₁, hty, ?_⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
  rw [mem_ball_zero_iff] at hy1
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy1.le

/-- **`υ_H(τ₋ n₋) ≤ C τ₋^C log (2k)`** -/
lemma ups_transfer (hS : Schottky) (hBl : BlaschkeModel) (hB : CenterBasins)
    (hΩ : OmegaRiemann) (hBm : BoettcherMotion) {κ C₁ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hC : 0 < C₁) (hF0 : 0 < εF) (hFκ : εF ≤ κ / 2) (h41 : L41 κ εF) :
    ∃ (C : ℝ) (E : ℕ),
      1 ≤ C ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ),
          Sat κ C₁ ψp ψ nm k →
            ups (ψ 0) ((delay (ψp 0) nm : ℝ) * nm) ≤
              C * ((delay (ψp 0) nm : ℝ) + 2) ^ E * (1 + Real.log k) :=
  by
  obtain ⟨Y, hY, hYs⟩ := hBm
  obtain ⟨C, E, hC1, hcmp⟩ := compare hS hκ hF0 hFκ h41 hY
  obtain ⟨εD, C₈, hD0, -, hC₈, h83⟩ := lemma_8_3 hS hBl hB hκ hC hF0 hFκ h41
  have hlC := Real.log_nonneg hC1
  refine
    ⟨1 + C * (C * (7 + Real.log C) + C₈), 2 * E, by
      nlinarith [mul_nonneg (by linarith : 0 ≤ C)
          (by positivity : 0 ≤ C * (7 + Real.log C) + C₈)],
      fun ψp ψ nm k S => ?_⟩
  set τ := delay (ψp 0) nm with hτ
  have hCp := center_cycle S.par
  have hCc := center_cycle S.comp
  obtain ⟨hnm, hnn⟩ := S.lt
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast S.two_le
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  obtain ⟨y, hy, hyn⟩ := exists_exterior hΩ hB hCp
  obtain ⟨w, hw, hwh, hwy⟩ := hYs (ψp 0) y (by rw [hy, orbit_bdd hCp]; positivity)
  rw [hy, ← hτ] at hwh
  have hwh' : Real.log ‖w‖ = ((2 : ℝ) ^ (τ * nm))⁻¹ := by
    rw [hwh, Real.rpow_neg two_pos.le]; congr 1; rw [← Real.rpow_natCast]; push_cast; rfl
  obtain ⟨ξ, Z, m, W, A⟩ := S.att
  have hξ := A.norm_xi
  have hj1 : (2 : ℝ) ^ (τ * nm) ≤ 2 ^ ((τ + 2 - 1) * nm) :=
    pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))
  have hj2 : (2 : ℝ) ^ (τ * nm) ≤ 2 ^ ((τ + 2 - 1) * (k * nm)) :=
    pow_le_pow_right₀ one_le_two
      (Nat.mul_le_mul (by omega) hnn.le)
        -- on the chart of the parent, and on the chart of `H`
  obtain ⟨p0, p1, -⟩ := hcmp ψp nm S.par (τ + 2) w ξ (by omega) hw (by rw [hwh']; gcongr) hξ
  obtain ⟨-, -, q1⟩ :=
    hcmp ψ (k * nm) S.comp (τ + 2) w 1 (by omega) hw (by rw [hwh']; gcongr) norm_one
  set J : ℝ := ((τ + 2 : ℕ) : ℝ) ^ E with hJ
  have hJ1 : 1 ≤ J :=
    one_le_pow₀
      (by push_cast; linarith [(Nat.cast_nonneg τ : (0 : ℝ) ≤ τ)])
        -- the center of the parent
  have hUp : U (Y w (ψp 0) / V ψp nm 0) ≤ 7 + Real.log C :=
    by
    have hr := (radii hB hCp).2.1
    have h1 : ‖Y w (ψp 0) / V ψp nm 0‖ ≤ 6 := by
      rw [norm_div, norm_V_zero hB S.par hκ.1, hwy, div_le_iff₀ (by positivity)]; linarith
    set x := ‖Y w (ψp 0) / V ψp nm 0‖ with hx
    have hx0 : 0 < x := by by_contra! h; nlinarith
    have h2 : Real.log x ≤ 6 := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have h3 : 0 ≤ Real.log C + Real.log x := by rw [←
            Real.log_mul (by linarith) hx0.ne']; exact Real.log_nonneg p0
    unfold U
    have : |Real.log x| ≤ 6 + Real.log C := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
      -- the common root
  have hroot :
    U (Y w (ψ 1) / V ψ (k * nm) 1) ≤ U (Y w (ψp ξ) / V ψp nm ξ) + C₈ * (1 + Real.log k) :=
    by
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (by rw [hξ]; exact one_pos)
    have hVp : V ψp nm ξ = zz ψ nm 1 / ξ := by rw [V_of_ne S.par hξ0, zz, zz, A.root]
    obtain ⟨-, a1, a2⟩ := h83 ψp ψ nm k S
    have h1 := a1 1 (by rw [norm_one]; linarith)
    obtain ⟨h2, h3⟩ := a2 1 (by rw [norm_one]; linarith)
    set v := V ψ (k * nm) 1 / zz ψ nm 1 with hv
    have hv0 := norm_pos_iff.2 h1
    have hz : zz ψ nm 1 ≠ 0 := zn_ne h41 S (by rw [norm_one]; linarith)
    have hV1 : V ψ (k * nm) 1 ≠ 0 := by intro h; rw [hv, h, zero_div] at h1; exact h1 rfl
    have e : Y w (ψ 1) / V ψ (k * nm) 1 = Y w (ψp ξ) / V ψp nm ξ / (v * ξ) := by
      rw [hVp, hv, A.root]; field_simp
    have hyy : Y w (ψp ξ) / V ψp nm ξ ≠ 0 ∨ Y w (ψp ξ) / V ψp nm ξ = 0 := ne_or_eq _ _
    have h4 : |Real.log ‖v‖| ≤ C₈ * (1 + Real.log k) :=
      by
      have h5 := Real.log_le_log (by positivity) h2
      rw [Real.log_rpow (by linarith)] at h5
      have h6 := (Real.log_le_sub_one_of_pos hv0)
      have h7 : 0 ≤ C₈ * Real.log k := by positivity
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [e]
    rcases hyy with hyy | hyy
    · unfold U
      rw [norm_div, norm_mul, hξ, mul_one, Real.log_div (norm_ne_zero_iff.2 hyy) hv0.ne']
      linarith [abs_sub (Real.log ‖Y w (ψp ξ) / V ψp nm ξ‖) (Real.log ‖v‖)]
    · rw [hyy, zero_div];
      linarith [(abs_nonneg _).trans h4]
        -- the center of `H`
  have hfin :
    U (Y w (ψ 0) / V ψ (k * nm) 0) ≤
      C * (C * (7 + Real.log C) + C₈) * J ^ 2 * (1 + Real.log k) :=
    by
    have h1 : U (Y w (ψp ξ) / V ψp nm ξ) ≤ C * J * (7 + Real.log C) := p1.trans (by gcongr)
    have h2 : 1 ≤ 1 + Real.log k := by linarith
    calc
      _ ≤ C * J * (C * J * (7 + Real.log C) + C₈ * (1 + Real.log k)) :=
        q1.trans (by gcongr; exact hroot.trans (by linarith))
      _ ≤
          C * J *
            (C * J * (7 + Real.log C) * (1 + Real.log k) + C₈ * J * (1 + Real.log k)) :=
        by
        have a1 : C * J * (7 + Real.log C) ≤ C * J * (7 + Real.log C) * (1 + Real.log k) :=
          le_mul_of_one_le_right (by positivity) h2
        have a2 : C₈ * 1 * (1 + Real.log k) ≤ C₈ * J * (1 + Real.log k) := by gcongr
        rw [mul_one] at a2
        exact mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity)
      _ = _ := by
        ring
          -- Koebe
  obtain ⟨φ, H⟩ := hΩ (ψ 0) (orbit_bdd hCc) ((τ : ℝ) * nm) 0 (zero_mem_Om hCc 0 _)
  have hr := (radii hB hCc).2.1
  have hYh := (hY w hw (ψ 0) (by rw [orbit_bdd hCc, hwh]; positivity)).2
  have h1 := H.rad_le (y := Y w (ψ 0)) (by rw [mem_Om, hYh, hwh]; exact lt_irrefl _)
  have h2 : ‖Y w (ψ 0)‖ = ‖Y w (ψ 0) / V ψ (k * nm) 0‖ * (rad (basin (ψ 0) 0) 0 / 2) := by
    rw [norm_div, norm_V_zero hB S.comp hκ.1]; field_simp
  rw [sub_zero, h2] at h1
  have hx0 : 0 < ‖Y w (ψ 0) / V ψ (k * nm) 0‖ := by
    have := H.rad_pos; by_contra! h
    nlinarith
  have h3 : ups (ψ 0) ((τ : ℝ) * nm) ≤ 1 + Real.log ‖Y w (ψ 0) / V ψ (k * nm) 0‖ :=
    by
    have h4 :
      rad (Om (ψ 0) ((τ : ℝ) * nm)) 0 / rad (basin (ψ 0) 0) 0 ≤
        2 * ‖Y w (ψ 0) / V ψ (k * nm) 0‖ :=
      by rw [div_le_iff₀ hr]; linarith
    have h5 := Real.log_le_log (div_pos H.rad_pos hr) h4
    rw [Real.log_mul two_ne_zero hx0.ne'] at h5
    have := Real.log_two_lt_d9
    unfold ups; linarith
  have h4 : 1 + Real.log ‖Y w (ψ 0) / V ψ (k * nm) 0‖ ≤ U (Y w (ψ 0) / V ψ (k * nm) 0) := by
    unfold U; linarith [le_abs_self (Real.log ‖Y w (ψ 0) / V ψ (k * nm) 0‖)]
  have e1 : ((τ : ℝ) + 2) ^ (2 * E) = J ^ 2 := by
    rw [hJ, ← pow_mul, mul_comm]
    push_cast
    rfl
  rw [e1]
  calc
    _ ≤ C * (C * (7 + Real.log C) + C₈) * J ^ 2 * (1 + Real.log k) :=
      h3.trans (h4.trans hfin)
    _ ≤ _ := by
      have : 0 ≤ J ^ 2 * (1 + Real.log k) := by positivity
      nlinarith

lemma log_le_eps {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 0 < x) : Real.log x ≤ ε * x + |Real.log ε| := by
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hε hx)
  rw [Real.log_mul hε.ne' hx.ne'] at h1
  linarith [neg_abs_le (Real.log ε)]

/--
**The recursion for the delay**: `τ_H ≤ τ₋/k + C (1 + log τ₋ + log L)` for every `L ≥ 1 + log k`.
(`τ₋ + 2` for `τ₋` in the
logarithm; `τ₋ ≥ 4`.) -/
theorem delay_step (hS : Schottky) (hBl : BlaschkeModel) (hB : CenterBasins)
    (hΩ : OmegaRiemann) (hBm : BoettcherMotion) {κ C₁ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hC : 0 < C₁) (hF0 : 0 < εF) (hFκ : εF ≤ κ / 2) (h41 : L41 κ εF) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ),
          Sat κ C₁ ψp ψ nm k →
            ∀ L : ℝ,
              1 + Real.log k ≤ L →
                (delay (ψ 0) (k * nm) : ℝ) ≤
                  (delay (ψp 0) nm : ℝ) / k +
                    C * (1 + Real.log ((delay (ψp 0) nm : ℝ) + 2) + Real.log L) :=
  by
  obtain ⟨C, E, hC1, hup⟩ := ups_transfer hS hBl hB hΩ hBm hκ hC hF0 hFκ h41
  have hl2 := Real.log_pos one_lt_two
  have hlC := Real.log_nonneg hC1
  set D := 1 / Real.log 2 with hD
  have hD0 : 0 < D := by positivity
  set A := 6 + D * (Real.log C + |Real.log (Real.log 2)|) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A + D * E + D, by positivity, fun ψp ψ nm k S L hL => ?_⟩
  set τ := delay (ψp 0) nm
  have hCc := center_cycle S.comp
  obtain ⟨hnm, hnn⟩ := S.lt
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast S.two_le
  have hkp : (0 : ℝ) < k := by linarith
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ L := by linarith
  have hlL := Real.log_nonneg hL1
  have hτ2 : (1 : ℝ) ≤ (τ : ℝ) + 2 := by linarith [(Nat.cast_nonneg τ : (0 : ℝ) ≤ τ)]
  have hlτ := Real.log_nonneg hτ2
  have h1 := hup ψp ψ nm k S
  set X := C * ((τ : ℝ) + 2) ^ E * L with hX
  have hX1 : 0 < X := by positivity
  have h2 : ups (ψ 0) ((τ : ℝ) * nm) ≤ X := h1.trans (by rw [hX]; gcongr)
  have hlX : Real.log X = Real.log C + E * Real.log ((τ : ℝ) + 2) + Real.log L := by
    rw [hX, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
      -- the number of halvings
  set m := ⌈max 0 (D * (Real.log X - Real.log (Real.log 2)))⌉₊ with hm
  have hm1 : D * (Real.log X - Real.log (Real.log 2)) ≤ m :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hm2 : (m : ℝ) ≤ max 0 (D * (Real.log X - Real.log (Real.log 2))) + 1 :=
    (Nat.ceil_lt_add_one (le_max_left _ _)).le
  have h3 : X / 2 ^ m ≤ Real.log 2 :=
    by
    rw [div_le_iff₀ (by positivity), ← Real.log_le_log_iff hX1 (by positivity),
      Real.log_mul hl2.ne' (by positivity), Real.log_pow]
    have h4 :
      D * (Real.log X - Real.log (Real.log 2)) * Real.log 2 =
        Real.log X - Real.log (Real.log 2) :=
      by rw [hD]; field_simp
    have := mul_le_mul_of_nonneg_right hm1 hl2.le
    linarith
  set a := ⌈(τ : ℝ) / k⌉₊ with ha
  have ha1 : (τ : ℝ) / k ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) ≤ τ / k + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h4 : ups (ψ 0) (((a + m + 4 : ℕ) : ℝ) * ((k * nm : ℕ) : ℝ)) ≤ Real.log 2 :=
    by
    refine
      (ups_anti hΩ hB hCc (s := (τ : ℝ) * nm + m * ((k * nm : ℕ) : ℝ)) ?_).trans
        ((ups_iter hΩ hB hCc _ m).trans
          ((div_le_div_of_nonneg_right h2 (by positivity)).trans h3))
    rw [div_le_iff₀ hkp] at ha1
    push_cast
    have h5 : (τ : ℝ) * nm ≤ a * k * nm := by gcongr
    have h6 : (0 : ℝ) ≤ 4 * (k * nm) := by positivity
    nlinarith
  have h5 := delay_le (c := ψ 0) (n := k * nm) (t := a + m + 4) (by omega) h4
  have h6 : (delay (ψ 0) (k * nm) : ℝ) ≤ a + m + 4 := by exact_mod_cast h5
  have h7 :
    max 0 (D * (Real.log X - Real.log (Real.log 2))) ≤
      D *
        (Real.log C + |Real.log (Real.log 2)| + E * Real.log ((τ : ℝ) + 2) + Real.log L) :=
    by
    refine max_le (by positivity) ?_
    gcongr
    rw [hlX]; linarith [neg_abs_le (Real.log (Real.log 2))]
  have h8 :
    (delay (ψ 0) (k * nm) : ℝ) ≤
      τ / k + A + D * E * Real.log ((τ : ℝ) + 2) + D * Real.log L :=
    by rw [hA]; nlinarith
  have hE0 : (0 : ℝ) ≤ D * E := by positivity
  nlinarith [mul_nonneg hA0.le hlτ, mul_nonneg hA0.le hlL, mul_nonneg hE0 hlL,
    mul_nonneg hD0.le hlτ]

/-- `τ_H ≤ 3 τ₋/4 + C log L`, with `C` independent of the component -/
theorem delay_step' (hS : Schottky) (hBl : BlaschkeModel) (hB : CenterBasins)
    (hΩ : OmegaRiemann) (hBm : BoettcherMotion) {κ C₁ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hC : 0 < C₁) (hF0 : 0 < εF) (hFκ : εF ≤ κ / 2) (h41 : L41 κ εF) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ),
          Sat κ C₁ ψp ψ nm k →
            ∀ L : ℝ,
              1 + Real.log k ≤ L →
                1 ≤ Real.log L →
                  (delay (ψ 0) (k * nm) : ℝ) ≤
                    3 / 4 * (delay (ψp 0) nm : ℝ) + C * Real.log L :=
  by
  obtain ⟨C, hC0, h⟩ := delay_step hS hBl hB hΩ hBm hκ hC hF0 hFκ h41
  refine
    ⟨C * (2 + |Real.log (1 / (4 * C))|) + 1, by positivity, fun ψp ψ nm k S L hL hL1 => ?_⟩
  have h1 := h ψp ψ nm k S L hL
  set τ : ℝ := ((delay (ψp 0) nm : ℕ) : ℝ)
  have hτ0 : 0 ≤ τ := Nat.cast_nonneg _
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast S.two_le
  have h2 : τ / k ≤ τ / 2 := by gcongr
  have h3 := log_le_eps (ε := 1 / (4 * C)) (by positivity) (by linarith : 0 < τ + 2)
  have h4 : C * Real.log (τ + 2) ≤ (τ + 2) / 4 + C * |Real.log (1 / (4 * C))| := by
    calc
      _ ≤ C * (1 / (4 * C) * (τ + 2) + |Real.log (1 / (4 * C))|) := by gcongr
      _ = _ := by field_simp
  have h5 : C * |Real.log (1 / (4 * C))| ≤ C * |Real.log (1 / (4 * C))| * Real.log L :=
    le_mul_of_one_le_right (by positivity) hL1
  nlinarith

/-! ## The chain -/

/--
`H` (chart `ψ`, period `n`) is in a chain whose denominators are all at most `p`: it arises from
the main cardioid by
finitely many satellite steps `Sat`. -/
inductive Chain (κ C₁ : ℝ) (p : ℕ) : (ℂ → ℂ) → ℕ → Prop
  | cardioid : Chain κ C₁ p Chart.cardioid 1
  |
  sat {ψp ψ : ℂ → ℂ} {nm k : ℕ} :
    Chain κ C₁ p ψp nm → Sat κ C₁ ψp ψ nm k → k ≤ p → Chain κ C₁ p ψ (k * nm)

lemma Chain.comp {κ C₁ : ℝ} {p : ℕ} {ψ : ℂ → ℂ} {n : ℕ} (h : Chain κ C₁ p ψ n) : Comp κ ψ n := by
  cases h with
  | cardioid => exact comp_cardioid κ
  | sat _ S _ => exact S.comp

/-- `L = log (10 p)` of Section 7 -/
noncomputable def LL (p : ℕ) : ℝ := Real.log (10 * p)

lemma LL_facts {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ Real.log (LL p) ∧ ∀ k : ℕ, 2 ≤ k → k ≤ p → 1 + Real.log k ≤ LL p :=
  by
  have hp0 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have he := Real.exp_one_lt_d9
  have h2 := Real.log_two_gt_d9
  have h10 : 1 ≤ Real.log 10 := by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith
  constructor
  · rw [Real.le_log_iff_exp_le (show 0 < LL p from Real.log_pos (by linarith))]
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have : Real.log 16 ≤ LL p := Real.log_le_log (by norm_num) (by linarith)
    linarith
  · intro k hk hkp
    have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [LL, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log k ≤ Real.log p := Real.log_le_log (by linarith) (by exact_mod_cast hkp)
    linarith

/-! ## The main cardioid -/

lemma Gr_zero (z : ℂ) : Gr 0 z = Lp z := by
  have h1 : ∀ j : ℕ, (f 0)^[j] z = z ^ 2 ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, f, add_zero, ← pow_mul, pow_succ]
  refine tendsto_nhds_unique (Gr_tendsto 0 z) (tendsto_const_nhds.congr fun j => ?_)
  rw [h1, Lp, Lp, norm_pow]
  have h2 : max 1 (‖z‖ ^ 2 ^ j) = max 1 ‖z‖ ^ 2 ^ j := by
    rcases le_total ‖z‖ 1 with h | h
    · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg _) h), one_pow]
    · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  rw [h2, Real.log_pow]; push_cast; field_simp

lemma Om_zero (s : ℝ) : Om 0 s = ball 0 (Real.exp ((2 : ℝ) ^ (-s))) := by
  ext z
  have h0 : (0 : ℝ) < 2 ^ (-s) := by positivity
  rw [mem_Om, Gr_zero, Lp, Real.log_lt_iff_lt_exp (by positivity), max_lt_iff, mem_ball_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨Real.one_lt_exp_iff.2 h0, h⟩⟩

/-- the Riemann map of `Ω_s` for `c = 0` -/
lemma riemann_zero (s : ℝ) :
    RiemannMap (fun z => (Real.exp ((2 : ℝ) ^ (-s)) : ℂ) * z) (Om 0 s) 0 :=
  by
  set R := Real.exp ((2 : ℝ) ^ (-s)) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  refine ⟨by fun_prop, fun x _ y _ h => mul_left_cancel₀ hRc h, ?_, mul_zero _⟩
  rw [Om_zero]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hR0.le];
    exact mul_lt_of_lt_one_right hR0 hw
  · intro hz
    refine ⟨z / R, ?_, mul_div_cancel₀ _ hRc⟩
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_div, norm_real, Real.norm_of_nonneg hR0.le, div_lt_one hR0]

lemma cycle_zero : IsCycle 0 1 0 0 := by
  have h := center_cycle (comp_cardioid 1)
  rwa [show Chart.cardioid 0 = 0 by simp [Chart.cardioid]] at h

/-- `υ(s) = 2^{-s}` for the main cardioid -/
lemma ups_zero (hB : CenterBasins) (s : ℝ) : ups 0 s = (2 : ℝ) ^ (-s) :=
  by
  have h1 := (radii hB cycle_zero).1
  have h2 : lead 0 1 = 1 := by simp [lead]
  rw [h2, norm_one, one_mul] at h1
  have h3 :
    HasDerivAt (fun z => (Real.exp ((2 : ℝ) ^ (-s)) : ℂ) * z)
      (Real.exp ((2 : ℝ) ^ (-s)) : ℂ) 0 :=
    by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.exp ((2 : ℝ) ^ (-s)) : ℂ)
  rw [ups, h1, (riemann_zero s).rad_eq, h3.deriv, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, div_one, Real.log_exp]

/-- "For the main cardioid `A = 1` and `τ_H = 4`" -/
theorem delay_cardioid (hB : CenterBasins) :
    lead (Chart.cardioid 0) 1 = 1 ∧ delay (Chart.cardioid 0) 1 = 4 :=
  by
  rw [show Chart.cardioid 0 = 0 by simp [Chart.cardioid]]
  refine ⟨by simp [lead], le_antisymm (delay_le le_rfl ?_) ?_⟩
  · rw [ups_zero hB]
    have := Real.log_two_gt_d9
    have h : (2 : ℝ) ^ (-(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) = 1 / 16 := by
      rw [show -(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = -((4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg two_pos.le, Real.rpow_natCast];
      norm_num
    rw [h]; linarith
  · refine le_csInf ⟨4, le_rfl, ?_⟩ fun t ht => ht.1
    rw [ups_zero hB]
    have := Real.log_two_gt_d9
    have h : (2 : ℝ) ^ (-(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) = 1 / 16 := by
      rw [show -(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = -((4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg two_pos.le, Real.rpow_natCast];
      norm_num
    rw [h]; linarith

/-! ## The main statements -/

section main
variable (hS : Schottky) (hU : CuspUniformization) (hGB : GaussBonnet) (hBl : BlaschkeModel)
  (hB : CenterBasins) (hΩ : OmegaRiemann) (hBm : BoettcherMotion) {κ C₁ : ℝ}
  (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 0 < C₁)
include hS hU hGB hBl hB hΩ hBm hκ hC

/--
**[Jas26b, Lemma 8.1]**: `τ_H ≤ C_T log L` for every component in a chain, the main cardioid
included. `C_T` is chosen before
`p`, the chain, its length and the component. -/
theorem lemma_8_1 :
    ∃ CT : ℝ,
      0 < CT ∧
        ∀ p : ℕ,
          2 ≤ p →
            ∀ (ψ : ℂ → ℂ) (n : ℕ),
              Chain κ C₁ p ψ n → (delay (ψ 0) n : ℝ) ≤ CT * Real.log (LL p) :=
  by
  obtain ⟨εF, hF0, hFκ, h41⟩ := exists_L41 hU hGB hκ
  obtain ⟨C, hC0, h⟩ := delay_step' hS hBl hB hΩ hBm hκ hC hF0 hFκ h41
  refine ⟨4 + 4 * C, by positivity, fun p hp ψ n hch => ?_⟩
  obtain ⟨hL1, hLk⟩ := LL_facts hp
  induction hch with
  | cardioid => rw [(delay_cardioid hB).2]; push_cast; nlinarith
  | @sat ψp ψ nm k _ S hkp
    ih =>
    have h1 := h ψp ψ nm k S (LL p) (hLk k S.two_le hkp) hL1
    nlinarith

omit hΩ hBm in
/-- **[Jas26b, Lemma 8.3]** with the constant `ε_F` of Lemma 4.1. -/
theorem lemma_8_3' :
    ∃ εF εD C : ℝ,
      0 < εF ∧
        εF ≤ κ / 2 ∧
          L41 κ εF ∧
            0 < εD ∧
              εD ≤ εF / 8 ∧
                1 ≤ C ∧
                  ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ),
                    Sat κ C₁ ψp ψ nm k →
                      DifferentiableOn ℂ (fun μ => V ψ (k * nm) μ / zz ψ nm μ)
                          (ball 0 (1 + 2 * εD)) ∧
                        (∀ μ : ℂ, ‖μ‖ < 1 + 2 * εD → V ψ (k * nm) μ / zz ψ nm μ ≠ 0) ∧
                          ∀ μ : ℂ,
                            ‖μ‖ < 1 + εD →
                              (k : ℝ) ^ (-C) ≤ ‖V ψ (k * nm) μ / zz ψ nm μ‖ ∧
                                ‖V ψ (k * nm) μ / zz ψ nm μ‖ ≤ C :=
  by
  obtain ⟨εF, hF0, hFκ, h41⟩ := exists_L41 hU hGB hκ
  obtain ⟨εD, C, h1, h2, h3, h4⟩ := lemma_8_3 hS hBl hB hκ hC hF0 hFκ h41
  exact ⟨εF, εD, C, hF0, hFκ, h41, h1, h2, h3, h4⟩

/--
**[Jas26b, Lemma 8.2]**: (8.1) holds at the center of every component in a chain, for every phase
`i`:
`0 ≤ log (rad (Ω_s, w_i)/r_i) ≤ L^C 2^{-s/n}` when `s/n ≥ C log L`. -/
theorem lemma_8_2 :
    ∃ C : ℝ,
      0 < C ∧
        ∀ p : ℕ,
          2 ≤ p →
            ∀ (ψ : ℂ → ℂ) (n : ℕ),
              Chain κ C₁ p ψ n →
                ∀ i < n,
                  ∀ s : ℝ,
                    0 < s →
                      C * Real.log (LL p) ≤ s / n →
                        0 ≤
                            Real.log
                              (rad (Om (ψ 0) s) ((f (ψ 0))^[i] 0) /
                                rad (basin (ψ 0) i) ((f (ψ 0))^[i] 0)) ∧
                          Real.log
                              (rad (Om (ψ 0) s) ((f (ψ 0))^[i] 0) /
                                rad (basin (ψ 0) i) ((f (ψ 0))^[i] 0)) ≤
                            LL p ^ C * (2 : ℝ) ^ (-(s / n)) :=
  by
  obtain ⟨CT, hCT, h⟩ := lemma_8_1 hS hU hGB hBl hB hΩ hBm hκ hC
  refine ⟨CT + 2, by positivity, fun p hp ψ n hch i hi s _ hs => ?_⟩
  obtain ⟨hL1, -⟩ := LL_facts hp
  have h1 := h p hp ψ n hch
  have hc := center_cycle hch.comp
  have hn : (0 : ℝ) < n := by exact_mod_cast hc.pos
  have hl2 := Real.log_pos one_lt_two
  have hl2' := Real.log_two_lt_d9
  set τ := delay (ψ 0) n with hτ
  have h2 : (τ : ℝ) + 2 ≤ s / n := by nlinarith
  have hLp : 0 < LL p :=
    Real.log_pos
      (by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp
        linarith)
        -- `2^{τ + 2} ≤ L^C`
  have h3 : (2 : ℝ) ^ ((τ : ℝ) + 2) ≤ LL p ^ (CT + 2) :=
    by
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hLp, Real.exp_le_exp]
    have h4 : (τ : ℝ) + 2 ≤ Real.log (LL p) * (CT + 2) := by nlinarith
    have : (0 : ℝ) ≤ (τ : ℝ) + 2 := by positivity
    nlinarith
      -- `υ(s') ≤ L^C 2^{-s/n}` for `s' ≥ s - n`
  have key : ∀ s' : ℝ, s - n ≤ s' → ups (ψ 0) s' ≤ LL p ^ (CT + 2) * (2 : ℝ) ^ (-(s / n)) :=
    fun s' hs' =>
    by
    have h5 : s / n - 1 ≤ s' / n := by rw [← div_self hn.ne', ← sub_div]; gcongr
    have h6 : (τ : ℝ) * n ≤ s' := by rw [← le_div_iff₀ hn]; linarith
    refine (ups_decay hΩ hB hc h6).trans ?_
    calc
      (2 : ℝ) ^ (τ + 1) * (2 : ℝ) ^ (-(s' / n)) * Real.log 2 ≤
          (2 : ℝ) ^ (τ + 1) * (2 : ℝ) ^ (-(s / n) + 1) * 1 :=
        by
        gcongr
        · exact one_le_two
        · linarith
        · linarith
      _ = (2 : ℝ) ^ ((τ : ℝ) + 2) * (2 : ℝ) ^ (-(s / n)) :=
        by
        rw [Real.rpow_add two_pos (-(s / n)), Real.rpow_add two_pos, Real.rpow_natCast,
          Real.rpow_one, pow_succ]
        norm_num; ring
      _ ≤ _ := by gcongr
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact ⟨ups_nonneg hΩ hB hc s, key s (by linarith)⟩
  · obtain ⟨a, b⟩ := ups_phase hΩ hB hc hi0 hi s
    exact ⟨a, b.trans (key _ (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]))⟩

end main

end

section

/-! ## Instances: the hypotheses are not vacuous -/

end

end MLC.Delay
