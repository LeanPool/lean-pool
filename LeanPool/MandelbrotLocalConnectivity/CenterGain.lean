/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import LeanPool.MandelbrotLocalConnectivity.Center

/-! # Radial gain at the center, [Jas26b, Lemmas 6.7 and 6.8]

The paper bounds a sum of Poisson kernels from below; here the mean value property on the circle
`|w| = 1 - a/k` and Harnack's
inequality are used instead, and bounded `k` needs no separate treatment. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate Interval

namespace MLC.Center.Data
open MLC.Pick
variable {C : ℝ} (D : Data C)

/-- mean value property over an arbitrary period -/
lemma mean_re {H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hH : DifferentiableOn ℂ H (ball 0 1)) (a : ℝ) :
    ∫ θ in a..(a + 2 * π), (H (ρ * exp (θ * Complex.I))).re = 2 * π * (H 0).re :=
  by
  have h1 :=
    MLC.Koebe.integral_re_circle (H := fun z => H z - H 0) hρ (hH.sub_const _) hρ1
      (sub_self _)
  have hc : Continuous fun θ : ℝ => (H (circleMap 0 ρ θ)).re :=
    by
    refine
      continuous_re.comp
        (hH.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun θ => ?_)
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ]; exact hρ1
  have hper : Function.Periodic (fun θ : ℝ => (H (circleMap 0 ρ θ)).re) (2 * π) := fun θ =>
    by simp only [periodic_circleMap 0 ρ θ]
  have h2 := hper.intervalIntegral_add_eq a (-π)
  have e1 : ∀ θ : ℝ, (H (ρ * exp (θ * Complex.I))).re = (H (circleMap 0 ρ θ)).re := fun θ =>
    by simp [circleMap]
  simp only [e1]
  rw [h2, show -π + 2 * π = π by ring]
  simp only [sub_re] at h1
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (by simp),
    intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

lemma eq_exp_of_lt {k : ℕ} (hk : 0 < k) {a b : ℕ} (ha : a < k) (hb : b < k)
    (h : (k : ℤ) ∣ (a : ℤ) - b) : a = b :=
  by
  obtain ⟨q, hq⟩ := h
  have h1 : (0 : ℤ) < k := by exact_mod_cast hk
  have h2 : q = 0 := by
    rcases lt_trichotomy q 0 with h | h | h
    · nlinarith [show q ≤ -1 by omega]
    · exact h
    · nlinarith [show 1 ≤ q by omega]
  rw [h2, mul_zero] at hq; omega

/-- `g u = I₋ u / (ζ u)` and its Cayley transform `H`, which has positive real part of the order
`1/k²` at `0` -/
lemma exists_gH (hC : 1 ≤ C) (i : ℤ) : ∃ g H : ℂ → ℂ, (∀ u, D.I i D.nm u = D.ζ * u * g u)
    ∧ (∀ z : ℂ, ‖z‖ < 1 → ‖g z‖ < 1) ∧
    (∀ z : ℂ, ‖z‖ < 1 → 1 + g z ≠ 0) ∧ DifferentiableOn ℂ H (ball 0 1) ∧
    (∀ z : ℂ, ‖z‖ < 1 → (H z).re * ‖1 + g z‖ ^ 2 = 1 - ‖g z‖ ^ 2) ∧ (∀ z : ℂ, ‖z‖ < 1 → 0 < (H
        z).re) ∧
    1 / (4 * C * D.k ^ 2) ≤ (H 0).re ∧ ‖H 0‖ ≤ 8 * C ^ 3 / D.k ^ 2 ∧ (∀ z : ℂ, ‖z‖ < 1 → (1 + H z)
        * (1 + g z) = 2) := by
  have hk0 := D.k_pos
  have hkp : 0 < D.k := by have := D.two_le; omega
  have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast hkp
  set lam := deriv (D.I i D.nm) 0 with hlam
  have hζ1 : ‖D.ζ‖ = 1 := D.prim.norm'_eq_one (by omega)
  have hζ0 : D.ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ1]; norm_num)
  -- the function `g = I₋ u / (ζ u)`
  set g := fun u => dslope (D.I i D.nm) 0 u / D.ζ with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 (D.diff i D.nm)).div_const _
  have hg1' : ∀ z : ℂ, ‖z‖ < 1 → ‖g z‖ ≤ 1 := fun z hz => by
    have := norm_dslope_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := 1) (D.diff i D.nm) (fun z hz => by
      rw [D.zero, mem_closedBall_zero_iff]; exact (D.maps _ _ z (by simpa using hz)).le) (z := z)
          (by simpa using hz)
    simp only [hg]; rw [norm_div, hζ1, div_one]; simpa using this
  have hg0 : g 0 = lam / D.ζ := by simp only [hg]; rw [dslope_same]
  have hlam1 : ‖lam‖ ≤ 1 := D.lam_le i _
  have hdk := D.der_k i
  -- `1 - |λ| ≥ 1 / (C k²)`
  have hlamd : 1 / (C * D.k ^ 2) ≤ 1 - ‖lam‖ := by
    have h1 : 1 - ‖lam‖ ^ D.k ≤ D.k * (1 - ‖lam‖) := by
      have := one_add_mul_le_pow (a := ‖lam‖ - 1) (by linarith [norm_nonneg lam]) D.k
      rw [add_sub_cancel] at this; linarith
    have h2 : 1 / (C * D.k) ≤ D.k * (1 - ‖lam‖) := hdk.trans h1
    rw [div_le_iff₀ (by positivity)] at h2 ⊢
    linarith
  have hlam2 : ‖lam‖ < 1 := by
    have : 0 < 1 / (C * (D.k : ℝ) ^ 2) := by positivity
    linarith
  have hg0n : ‖g 0‖ = ‖lam‖ := by rw [hg0, norm_div, hζ1, div_one]
  have hg1 : ∀ z : ℂ, ‖z‖ < 1 → ‖g z‖ < 1 := fun z hz =>
    lt_of_le hgd hg1' (v := 0) (by simp) (by rw [hg0n]; exact hlam2) hz
  have hne : ∀ z : ℂ, ‖z‖ < 1 → 1 + g z ≠ 0 := fun z hz h => by
    have h1 := hg1 z hz
    rw [show g z = -1 by linear_combination h, norm_neg, norm_one] at h1; exact lt_irrefl _ h1
  -- the function `h` with positive real part
  set H := fun u => (1 - g u) / (1 + g u) with hH
  have hHd : DifferentiableOn ℂ H (ball 0 1) := (hgd.const_sub 1).div (hgd.const_add 1)
      fun z hz => hne z (by simpa using hz)
  have hHre : ∀ z : ℂ, ‖z‖ < 1 → (H z).re * ‖1 + g z‖ ^ 2 = 1 - ‖g z‖ ^ 2 := fun z hz => by
    have h1 := hne z hz
    have h2 : (H z * (1 + g z) * conj (1 + g z)).re = (H z).re * ‖1 + g z‖ ^ 2 := by
      rw [mul_assoc, mul_conj, Complex.normSq_eq_norm_sq, re_mul_ofReal]
    rw [← h2, hH]; simp only []; rw [div_mul_cancel₀ _ h1]
    simp only [Complex.sq_norm, normSq_apply, mul_re, add_re, sub_re, sub_im, add_im, conj_re,
        conj_im, one_re, one_im]; ring
  have hHpos : ∀ z : ℂ, ‖z‖ < 1 → 0 < (H z).re := fun z hz => by
    have h1 := hHre z hz
    have h2 := pos (hg1 z hz)
    have h3 := norm_pos_iff.2 (hne z hz)
    by_contra! h4
    nlinarith [mul_nonneg (neg_nonneg.2 h4) (sq_nonneg ‖1 + g z‖)]
  have hH0 : 1 / (4 * C * D.k ^ 2) ≤ (H 0).re := by
    have h1 := hHre 0 (by simp)
    have h2 : ‖1 + g 0‖ ≤ 2 := by
      have := norm_add_le (1 : ℂ) (g 0); rw [norm_one] at this; linarith [hg1 0 (by simp)]
    have h3 : ‖1 + g 0‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + g 0)]
    have h4 : 1 - ‖lam‖ ≤ 1 - ‖g 0‖ ^ 2 := by rw [hg0n]; nlinarith [norm_nonneg lam]
    have h5 := hHpos 0 (by simp)
    have h6 : 1 / (4 * C * (D.k : ℝ) ^ 2) = 1 / (C * D.k ^ 2) / 4 := by field_simp
    rw [h6]; nlinarith
  have hH0n : ‖H 0‖ ≤ 8 * C ^ 3 / D.k ^ 2 := by
    have hd : ‖1 - g 0‖ ≤ C / D.k ^ 2 := by
      have h1 : 1 - g 0 = -(lam - D.ζ) / D.ζ := by rw [hg0]; field_simp; ring
      rw [h1, norm_div, hζ1, div_one, norm_neg]; exact D.der i
    have hC3 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
    have hC2 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
    simp only [hH]; rw [norm_div]
    have hp := norm_pos_iff.2 (hne 0 (by simp))
    rw [div_le_iff₀ hp]
    rcases le_total (2 * C) ((D.k : ℝ) ^ 2) with h | h
    · have h1 : C / (D.k : ℝ) ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : 1 ≤ ‖1 + g 0‖ := by
        have e1 : (1 : ℂ) + g 0 = 2 - (1 - g 0) := by ring
        have := norm_sub_norm_le (2 : ℂ) (1 - g 0)
        rw [← e1, Complex.norm_two] at this; linarith
      calc ‖1 - g 0‖ ≤ C / D.k ^ 2 := hd
        _ ≤ 8 * C ^ 3 / D.k ^ 2 := by gcongr; linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h2
    · have h2 : 1 / (C * (D.k : ℝ) ^ 2) ≤ ‖1 + g 0‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-g 0)
        rw [norm_one, norm_neg, sub_neg_eq_add, hg0n] at this; linarith
      have h3 : ‖1 - g 0‖ ≤ 2 := by
        have := norm_sub_le (1 : ℂ) (g 0); rw [norm_one] at this; linarith [hg1 0 (by simp)]
      calc ‖1 - g 0‖ ≤ 2 := h3
        _ ≤ 8 * C ^ 3 / D.k ^ 2 * (1 / (C * D.k ^ 2)) := by
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
          have h4 : (D.k : ℝ) ^ 2 * D.k ^ 2 ≤ 2 * C * (2 * C) := by gcongr
          nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ C by linarith)]
        _ ≤ _ := by gcongr
  refine ⟨g, H, fun u => ?_, hg1, hne, hHd, hHre, hHpos, hH0, hH0n, fun z hz => ?_⟩
  · have h2 := sub_smul_dslope (D.I i D.nm) 0 u
    rw [D.zero, sub_zero, sub_zero, smul_eq_mul] at h2
    rw [← h2]; simp only [hg]; field_simp
  · have := hne z hz; simp only [hH]; field_simp; ring

/-- the orbit of the point `r η_i` under `I₋` -/
noncomputable def orb (i : ℤ) (r : ℝ) (m : ℕ) : ℂ := D.I i (m * D.nm) ((r : ℂ) * D.η i)

lemma orb_le (i : ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) : ‖D.orb i r m‖ ≤ r :=
  by
  have hu₀n : ‖(r : ℂ) * D.η i‖ = r := ray (D.norm_η i) hr0
  have :=
    norm_le_norm_of_mapsTo_ball (D.diff i (m * D.nm))
      (fun z hz => by
        rw [mem_closedBall_zero_iff]
        exact (D.maps _ _ z (by simpa using hz)).le)
      (D.zero _ _) (z := (r : ℂ) * D.η i) (by rw [hu₀n]; exact hr1)
  rwa [hu₀n] at this

lemma orb_zero (i : ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : D.orb i r 0 = (r : ℂ) * D.η i := by
  rw [orb, zero_mul]; exact D.I_zero i _ (by rw [ray (D.norm_η i) hr0]; exact hr1)

lemma orb_succ (i : ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    D.orb i r (m + 1) = D.I i D.nm (D.orb i r m) :=
  by
  have :=
    D.comp i (m * D.nm) D.nm ((r : ℂ) * D.η i) (by rw [ray (D.norm_η i) hr0]; exact hr1)
  rw [D.I_congr (i := i) (j := i - (m * D.nm : ℕ)) ⟨-m, by push_cast; ring⟩] at this
  rw [orb, orb, this, Nat.succ_mul]

/-- each point of the orbit is close to its end -/
lemma orb_end (i : ℤ) {q : ℝ} (hak0 : 0 < q) (hak1 : q ≤ 1 / 2) :
    ∀ m ≤ D.k, ‖D.η (i - (m * D.nm : ℕ)) - D.orb i (1 - q) m‖ ≤ 4 * q :=
  by
  set r := 1 - q with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  set u₀ : ℂ := (r : ℂ) * D.η i with hu₀
  have hu₀n : ‖u₀‖ = r := ray (D.norm_η i) hr0
  set u := D.orb i r with hu
  have hu1 : ∀ m, ‖u m‖ < 1 := fun m => (D.orb_le i hr0 hr1 m).trans_lt hr1
  intro m hm
  have h1 :=
    D.julia i (m := m * D.nm) (Nat.mul_le_mul_right _ hm) (u := u₀)
      (by rw [hu₀n]; exact hr1)
  have h2 : ‖D.η i - u₀‖ = q :=
    by
    have : D.η i - u₀ = ((1 - r : ℝ) : ℂ) * D.η i := by rw [hu₀]; push_cast; ring
    rw [this, norm_mul, D.norm_η, mul_one, norm_real, Real.norm_of_nonneg (by linarith),
      hr];
    ring
  rw [h2, hu₀n] at h1
  set X := ‖D.η (i - (m * D.nm : ℕ)) - u m‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have h3 : 1 - ‖u m‖ ^ 2 ≤ 2 * X :=
    by
    have h4 : 1 - ‖u m‖ ≤ X := by
      have := norm_sub_norm_le (D.η (i - (m * D.nm : ℕ))) (u m); rwa [D.norm_η] at this
    nlinarith [norm_nonneg (u m), hu1 m]
  have h4 : q ≤ 1 - r ^ 2 := by nlinarith
  have h5 : X ^ 2 * (q) ≤ 2 * (q) ^ 2 * (2 * X) := by
    calc
      X ^ 2 * (q) ≤ X ^ 2 * (1 - r ^ 2) := by gcongr
      _ ≤ 2 * (q) ^ 2 * (1 - ‖u m‖ ^ 2) := h1
      _ ≤ _ := by gcongr
  by_contra! hlt
  have hXp : 0 < X := lt_trans (by positivity) hlt
  have : 0 < X * (q) * (X - 4 * (q)) := mul_pos (mul_pos hXp hak0) (by linarith)
  nlinarith

/-- mean value property and Harnack: the sum of `Re H` along the orbit -/
lemma sum_orb {C₃ : ℝ} (hC₃ : 1 ≤ C₃) (hgap : ∀ i r : ℤ, D.t i (r + 1) - D.t i r ≤ C₃ / D.k)
    {a : ℝ} (ha : 1 ≤ a) (hak : 2 * a ≤ D.k) (i : ℤ) {H : ℂ → ℂ}
    (hHd : DifferentiableOn ℂ H (ball 0 1)) (hHpos : ∀ z : ℂ, ‖z‖ < 1 → 0 < (H z).re) :
    2 * π * (H 0).re ≤
      C₃ / D.k * (4 * (1 + (5 * a + C₃) ^ 2 / a ^ 2)) *
        ∑ m ∈ Finset.range D.k, (H (D.orb i (1 - a / D.k) m)).re :=
  by
  set T := (5 * a + C₃) ^ 2 / a ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  set K := 4 * (1 + T) with hK
  have hK0 : 0 < K := by positivity
  have hk0 := D.k_pos
  have hkp : 0 < D.k := by have := D.two_le; omega
  have hak1 : a / D.k ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
  have hak0 : 0 < a / D.k := by positivity
  have huend := D.orb_end i hak0 hak1
  set r := 1 - a / (D.k : ℝ) with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  set u := D.orb i r with hu
  have hur : ∀ m, ‖u m‖ ≤ r := D.orb_le i hr0 hr1
  have hu1 : ∀ m, ‖u m‖ < 1 := fun m => (hur m).trans_lt hr1
  have harc :
    ∀ j : ℕ,
      ∀ m ≤ D.k,
        D.η (i - (m * D.nm : ℕ)) = D.η (i + (j : ℤ) * D.h) →
          ∀ θ ∈ Icc (D.t i j) (D.t i ((j + 1 : ℕ) : ℤ)),
            (H (r * exp (θ * Complex.I))).re ≤ K * (H (u m)).re :=
    by
    intro j m hm he θ hθ
    set w : ℂ := r * exp (θ * Complex.I) with hw
    have hwn : ‖w‖ = r := by
      rw [hw, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg hr0.le]
    have h1 : ‖w - D.η (i + (j : ℤ) * D.h)‖ ≤ (a + C₃) / D.k :=
      by
      have e1 :
        w - D.η (i + (j : ℤ) * D.h) =
          (exp (θ * Complex.I) - D.η (i + (j : ℤ) * D.h)) -
            ((1 - r : ℝ) : ℂ) * exp (θ * Complex.I) :=
        by rw [hw]; push_cast; ring
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith), D.t_eq]
      have h2 := chord_le_arc θ (D.t i j)
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hθ.1])] at h2
      have h3 := hgap i j
      have h4 := hθ.2
      push_cast at h4
      rw [add_div, hr]; linarith
    have h2 : ‖w - u m‖ ≤ (5 * a + C₃) / D.k :=
      by
      have e1 :
        w - u m = (w - D.η (i + (j : ℤ) * D.h)) + (D.η (i - (m * D.nm : ℕ)) - u m) := by
        rw [he]; ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have := huend m hm
      calc
        _ ≤ (a + C₃) / D.k + 4 * (a / D.k) := add_le_add h1 this
        _ = _ := by ring
    have hwl : ‖w‖ < 1 := by rw [hwn]; exact hr1
    have h3 : a / D.k ≤ 1 - ‖w‖ ^ 2 := by rw [hwn]; nlinarith
    have h4 : a / D.k ≤ 1 - ‖u m‖ ^ 2 := by nlinarith [hur m, norm_nonneg (u m)]
    have h5 : ‖w - u m‖ ^ 2 ≤ T * ((1 - ‖w‖ ^ 2) * (1 - ‖u m‖ ^ 2)) := by
      calc
        ‖w - u m‖ ^ 2 ≤ ((5 * a + C₃) / D.k) ^ 2 := by gcongr
        _ = T * (a / D.k * (a / D.k)) := by rw [hT]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 hak0.le (hak0.le.trans h3)) hT0
    have h6 := φ_bound hwl (hu1 m) hT0 h5
    have h7 := (harnack hHd hHpos hwl (hu1 m)).1
    refine h7.trans ?_
    rw [mul_comm]
    have h8 := (hHpos _ (hu1 m)).le
    refine mul_le_mul_of_nonneg_right ?_ h8
    have h9 := norm_nonneg (φ (u m) w)
    have h10 := φ_lt (hu1 m) hwl
    rw [div_le_iff₀ (by linarith)]
    have h11 : 1 / (2 * (1 + T)) * K = 2 := by rw [hK]; field_simp; norm_num
    nlinarith
  have hcont : Continuous fun θ : ℝ => (H (r * exp (θ * Complex.I))).re :=
    by
    refine continuous_re.comp (hHd.continuousOn.comp_continuous (by fun_prop) fun θ => ?_)
    rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hr0.le];
    exact hr1
  rw [← mean_re hr0 hr1 hHd (D.t i 0)]
  have h1 :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun θ : ℝ =>
      (H (r * exp (θ * Complex.I))).re) (a := fun j : ℕ => D.t i j) (n := D.k) fun j _ =>
      hcont.intervalIntegrable _ _
  have h2 : D.t i ((D.k : ℕ) : ℤ) = D.t i 0 + 2 * π := by have := D.t_per i 0; rwa [zero_add]
      at this
  simp only [h2, Nat.cast_zero] at h1
  rw [← h1]
    -- the bijection
  have hkz : (0 : ℤ) < D.k := by exact_mod_cast hkp
  set τ : ℕ → ℕ := fun j => ((-(j : ℤ) * D.ν') % D.k).toNat with hτ
  have hτv : ∀ j, (τ j : ℤ) = (-(j : ℤ) * D.ν') % D.k := fun j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hkz.ne')
  have hτlt : ∀ j, τ j < D.k := fun j => by
    have := Int.emod_lt_of_pos (-(j : ℤ) * D.ν') hkz; have := hτv j; omega
  have hτη : ∀ j, D.η (i - (τ j * D.nm : ℕ)) = D.η (i + (j : ℤ) * D.h) := fun j =>
    by
    have hdiv := Int.emod_add_mul_ediv (-(j : ℤ) * D.ν') D.k
    refine per_congr D.η_per ⟨(-(j : ℤ) * D.ν') / D.k, ?_⟩
    push_cast; rw [hτv, h]; linear_combination -(D.nm : ℤ) * hdiv
  have hinj : Set.InjOn τ (Finset.range D.k : Set ℕ) :=
    by
    intro j hj j' hj' he
    have hj := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj')
    have h3 : (D.k : ℤ) ∣ ((j' : ℤ) - j) * D.ν' :=
      by
      have h4 : (-(j : ℤ) * D.ν') % D.k = (-(j' : ℤ) * D.ν') % D.k := by
        rw [← hτv, ← hτv, he]
      have :=
        Int.ModEq.dvd (n := D.k) (a := -(j' : ℤ) * D.ν') (b := -(j : ℤ) * D.ν') h4.symm
      convert this using 1; ring
    have h5 : (D.k : ℤ) ∣ (j' : ℤ) - j :=
      by
      obtain ⟨q, hq⟩ := D.inv
      obtain ⟨q', hq'⟩ := h3
      exact
        ⟨D.ν * q' - ((j' : ℤ) - j) * q, by
          linear_combination D.ν * hq' - ((j' : ℤ) - j) * hq⟩
    exact (eq_exp_of_lt hkp hj' hj h5).symm
  have himg : (Finset.range D.k).image τ = Finset.range D.k :=
    by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact Finset.mem_range.2 (hτlt j)
    · rw [Finset.card_image_of_injOn hinj]
  have hre :
    ∑ m ∈ Finset.range D.k, (H (u m)).re = ∑ j ∈ Finset.range D.k, (H (u (τ j))).re :=
    by
    conv_lhs => rw [← himg]
    exact Finset.sum_image hinj
  rw [hre, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle : D.t i (j : ℕ) ≤ D.t i ((j + 1 : ℕ) : ℤ) :=
    (D.t_mono i).monotone (by push_cast; omega)
  have h3 :=
    intervalIntegral.integral_mono_on hle (μ := volume) (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (c := K * (H (u (τ j))).re))
      (harc j (τ j) (hτlt j).le (hτη j))
  refine h3.trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have h4 : D.t i ((j + 1 : ℕ) : ℤ) - D.t i (j : ℕ) ≤ C₃ / D.k := by
    have := hgap i j
    push_cast
    exact this
  have h5 := (hHpos _ (hu1 (τ j))).le
  calc
    _ ≤ C₃ / D.k * (K * (H (u (τ j))).re) := by gcongr
    _ = _ := by ring

/-- small defects multiply up along the orbit -/
lemma prod_le {ζ : ℂ} {u : ℕ → ℂ} {g : ℂ → ℂ} {r x : ℝ} {k : ℕ} (hr0 : 0 < r) (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hζ1 : ‖ζ‖ = 1) (hu0 : ‖u 0‖ = r)
    (hu : ∀ m, u (m + 1) = ζ * u m * g (u m))
    (hS : x ≤ ∑ l ∈ Finset.range k, (1 - ‖g (u l)‖ ^ 2)) : ‖u k‖ ≤ (1 - x / 4) * r :=
  by
  have hprod :
    ∀ m, ‖u m‖ ^ 2 ≤ r ^ 2 * Real.exp (-∑ l ∈ Finset.range m, (1 - ‖g (u l)‖ ^ 2)) :=
    by
    intro m
    induction m with
    | zero => rw [hu0]; simp
    | succ m
      ih =>
      rw [hu, norm_mul, norm_mul, hζ1, one_mul, mul_pow, Finset.sum_range_succ, neg_add,
        Real.exp_add, ← mul_assoc]
      have h1 : ‖g (u m)‖ ^ 2 ≤ Real.exp (-(1 - ‖g (u m)‖ ^ 2)) := by
        have := Real.add_one_le_exp (-(1 - ‖g (u m)‖ ^ 2)); linarith
      exact mul_le_mul ih h1 (sq_nonneg _) (by positivity)
  have h1 : Real.exp (-∑ l ∈ Finset.range k, (1 - ‖g (u l)‖ ^ 2)) ≤ 1 - x / 2 :=
    by
    have h3 : Real.exp (-∑ l ∈ Finset.range k, (1 - ‖g (u l)‖ ^ 2)) ≤ Real.exp (-x) :=
      Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
    have h5 : 1 / (1 + x) ≤ 1 - x / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  refine le_of_sq_le_sq ((hprod k).trans ?_) (mul_nonneg (by linarith) hr0.le)
  calc
    r ^ 2 * Real.exp _ ≤ r ^ 2 * (1 - x / 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ _ := by nlinarith [sq_nonneg (r * x)]

/-- **the defect of `I u / u`** at a point below an end, on the circle `|u| = 1 - a/k` -/
theorem defect_end (hC : 1 ≤ C) {a : ℝ} (ha : 1 ≤ a) : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ (D : Data C)
    (i : ℤ), 2 * a ≤ D.k →
    ‖D.I i (D.k * D.nm) (((1 - a / D.k : ℝ) : ℂ) * D.η i)‖ ≤ (1 - c₁ / D.k) * (1 - a / D.k) := by
  obtain ⟨C₃, hC₃, hgap⟩ := gap hC
  set K := 4 * (1 + (5 * a + C₃) ^ 2 / a ^ 2) with hK
  have hK0 : 0 < K := by positivity
  set B := 16 * C ^ 3 with hB
  set c := 2 / (C * C₃ * K * (1 + B) ^ 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨min c 1 / 4, by positivity, by have := min_le_right c 1; linarith, fun D i hak => ?_⟩
  have hk0 := D.k_pos
  have hkp : 0 < D.k := by have := D.two_le; omega
  have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast hkp
  have hak1 : a / D.k ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
  have hak0 : 0 < a / D.k := by positivity
  have hζ1 : ‖D.ζ‖ = 1 := D.prim.norm'_eq_one (by omega)
  obtain ⟨g, H, hIg, hg1, hne, hHd, hHre, hHpos, hH0, hH0n, h12⟩ := D.exists_gH hC i
  have hsum := D.sum_orb hC₃ (hgap D) ha hak i hHd hHpos
  rw [← hK] at hsum
  set r := 1 - a / (D.k : ℝ) with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hu₀n : ‖(r : ℂ) * D.η i‖ = r := ray (D.norm_η i) hr0
  have hu0 := D.orb_zero i hr0 hr1
  have hustep : ∀ m, D.orb i r (m + 1) = D.ζ * D.orb i r m * g (D.orb i r m) := fun m => by
    rw [D.orb_succ i hr0 hr1, hIg]
  have hur : ∀ m, ‖D.orb i r m‖ ≤ r := D.orb_le i hr0 hr1
  have hgoal : D.I i (D.k * D.nm) ((r : ℂ) * D.η i) = D.orb i r D.k := rfl
  rw [hgoal]
  generalize D.orb i r = u at *
  have hu1 : ∀ m, ‖u m‖ < 1 := fun m => (hur m).trans_lt hr1
  -- from `Re H` to the defects
  have hdef : ∀ m, 4 * (H (u m)).re / (1 + B) ^ 2 ≤ 1 - ‖g (u m)‖ ^ 2 := by
    intro m
    have h1 := (harnack hHd hHpos (hu1 m) (v := 0) (by simp)).2
    have h2 : φ 0 (u m) = u m := by simp [φ]
    rw [h2] at h1
    have h3 : a / D.k ≤ 1 - ‖u m‖ := by linarith [hur m]
    have h3' : 0 < 1 - ‖u m‖ := hak0.trans_le h3
    have h4 : ‖H (u m)‖ ≤ B := by
      refine h1.trans ?_
      calc ‖H 0‖ * (2 / (1 - ‖u m‖)) ≤ 8 * C ^ 3 / D.k ^ 2 * (2 / (a / D.k)) := by gcongr
        _ = B * (1 / (a * D.k)) := by rw [hB]; field_simp; norm_num
        _ ≤ B * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; nlinarith
        _ = B := mul_one _
    have h5 := h12 _ (hu1 m)
    have h6 : 2 ≤ (1 + B) * ‖1 + g (u m)‖ := by
      have h7 := congrArg norm h5
      rw [norm_mul, Complex.norm_two] at h7
      rw [← h7]
      gcongr
      refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
    rw [← hHre _ (hu1 m), div_le_iff₀ (by positivity)]
    have h8 := (hHpos _ (hu1 m)).le
    have h9 : 4 ≤ (1 + B) ^ 2 * ‖1 + g (u m)‖ ^ 2 := by rw [← mul_pow]; nlinarith
    nlinarith
  have hS : c / D.k ≤ ∑ m ∈ Finset.range D.k, (1 - ‖g (u m)‖ ^ 2) := by
    have h1 : ∑ m ∈ Finset.range D.k, 4 * (H (u m)).re / (1 + B) ^ 2 ≤ ∑ m ∈ Finset.range D.k,
        (1 - ‖g (u m)‖ ^ 2) :=
      Finset.sum_le_sum fun m _ => hdef m
    refine le_trans ?_ h1
    have h2 : ∑ m ∈ Finset.range D.k, 4 * (H (u m)).re / (1 + B) ^ 2 = 4 / (1 + B)
        ^ 2 * ∑ m ∈ Finset.range D.k, (H (u m)).re := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [h2]
    have h3 : 2 * π * (1 / (4 * C * D.k ^ 2)) ≤ C₃ / D.k * K * ∑ m ∈ Finset.range D.k,
        (H (u m)).re :=
      le_trans (by gcongr) hsum
    have hpi := Real.pi_gt_three
    have h4 : 1 / (C * D.k ^ 2) ≤ C₃ / D.k * K * ∑ m ∈ Finset.range D.k, (H (u m)).re := by
      refine le_trans ?_ h3
      calc 1 / (C * (D.k : ℝ) ^ 2) = 4 * (1 / (4 * C * D.k ^ 2)) := by field_simp
        _ ≤ _ := by gcongr; linarith
    set S := ∑ m ∈ Finset.range D.k, (H (u m)).re
    have h5 : 1 / (C * D.k * C₃ * K) ≤ S := by
      rw [div_le_iff₀ (by positivity)] at h4 ⊢
      have : C₃ / D.k * K * S * (C * D.k ^ 2) = S * (C * D.k * C₃ * K) := by field_simp
      linarith
    calc c / D.k = 2 / (1 + B) ^ 2 * (1 / (C * D.k * C₃ * K)) := by rw [hc]; field_simp
      _ ≤ 4 / (1 + B) ^ 2 * S := by gcongr; norm_num
  have h3 : min c 1 / 4 / D.k = min c 1 / D.k / 4 := by ring
  rw [h3]
  exact prod_le hr0 (by positivity) (by rw [div_le_one hk0]; exact (min_le_right _ _).trans hk1) hζ1
    (by rw [hu0, hu₀n]) hustep (le_trans (by gcongr; exact min_le_left _ _) hS)

end MLC.Center.Data
