/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrD

/-! # The conjugacy is at bounded relative distance from the conformal conjugacy

Outside the filled Julia sets, `B = X_{y'} ∘ X_y⁻¹` is a conformal conjugacy of `f_y` to `f_y'`.
For a hybrid conjugacy `T` and `z` near the filled Julia set, `|B z - T z| ≤ C |T z - q|` and `|B
z - T z| ≤ C |B z - q|` for every `q` in the filled Julia set of `f_y'` (`Trans.near`).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.Str
open MLC.Gehr MLC.Fib MLC.FinOrb MLC.Btt

variable {c y y' : ℂ}

/-- `X` is injective on small disks -/
lemma X_inj (hc : c ∈ M) {p : ℂ} (_hp : 0 < p.re) (hp3 : p.re ≤ 3) : InjOn (X c) (ball p p.re) := by
  have hre : ∀ s ∈ ball p p.re, 0 < s.re ∧ |s.im - p.im| < 3 := fun s hs => by
    rw [mem_ball_iff_norm] at hs
    have h1 := (abs_re_le_norm (s - p)).trans_lt hs
    have h2 := (abs_im_le_norm (s - p)).trans_lt hs
    rw [sub_re] at h1; rw [sub_im] at h2
    exact ⟨by linarith [(abs_lt.1 h1).1], h2.trans_le hp3⟩
  intro a ha b hb e
  have h1 := (boett hc).inj (one_lt_exp (hre a ha).1) (one_lt_exp (hre b hb).1) e
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h2 : a.im - b.im = n * (2 * π) := by rw [hn]; simp
  have h3 : |a.im - b.im| < 6 := by
    have := abs_sub_le a.im p.im b.im
    have h4 := (hre b hb).2
    rw [abs_sub_comm] at h4
    linarith [(hre a ha).2]
  have h5 : n = 0 := by
    by_contra h0
    have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at h3
    nlinarith [Real.pi_gt_three]
  rw [hn, h5]; simp

/-- one Koebe step -/
lemma X_step (hc : c ∈ M) {p w q : ℂ} (hp : 0 < p.re) (hp3 : p.re ≤ 3)
    (hw : ‖w - p‖ ≤ p.re / 2) (hq : Gr c q = 0) : ‖X c w - X c p‖ ≤ 8 * ‖X c p - q‖ :=
  by
  have hsub : ball p p.re ⊆ {s : ℂ | 0 < s.re} := fun s hs =>
    by
    rw [mem_ball_iff_norm] at hs
    have h1 := (abs_re_le_norm (s - p)).trans_lt hs
    rw [sub_re] at h1
    exact (by linarith [(abs_lt.1 h1).1] : 0 < s.re)
  obtain ⟨h1, h2⟩ := Two.koebe_disk hp ((X_hol hc).mono hsub) (X_inj hc hp hp3)
  have h3 := h2 (1 / 2) (by norm_num) w (by linarith)
  have h4 : p.re * ‖deriv (X c) p‖ / 4 ≤ ‖X c p - q‖ :=
    by
    by_contra! hcon
    obtain ⟨s, hs, e⟩ := h1 (show q ∈ _ by rw [mem_ball_iff_norm, norm_sub_rev]; exact hcon)
    have h5 := X_gr hc (hsub hs)
    rw [e, hq] at h5
    exact (hsub hs : 0 < s.re).ne h5
  refine h3.trans ?_
  have h5 :
    p.re * ‖deriv (X c) p‖ * (1 / 2) / (1 - 1 / 2) ^ 2 = 8 * (p.re * ‖deriv (X c) p‖ / 4) :=
    by ring
  rw [h5]; linarith

/-- **Koebe chain** -/
theorem X_chain (hc : c ∈ M) {n : ℕ} (hn : 0 < n) {p w q : ℂ} (hp : 0 < p.re) (hp3 : p.re ≤ 3)
    (_hw : 0 < w.re) (hw3 : w.re ≤ 3) (h1 : 2 * ‖w - p‖ ≤ n * p.re) (h2 : 2 * ‖w - p‖ ≤ n * w.re)
    (hq : Gr c q = 0) : ‖X c w - X c p‖ ≤ (9 ^ n + 1) * ‖X c p - q‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℂ, ∀ i, P i = p + ((i / n : ℝ) : ℂ) * (w - p) := ⟨_, fun i => rfl⟩
  have hre : ∀ i : ℕ, i ≤ n → 2 * ‖w - p‖ ≤ n * (P i).re ∧ (P i).re ≤ 3 := fun i hi => by
    have h3 : (P i).re = p.re + i / n * (w.re - p.re) := by rw [hP, add_re, re_ofReal_mul, sub_re]
    have h4 : (i / n : ℝ) ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hi)
    have h5 : (0 : ℝ) ≤ i / n := by positivity
    rw [h3]
    generalize (i / n : ℝ) = t at h4 h5
    constructor
    · nlinarith
    · nlinarith
  have key : ∀ i : ℕ, i ≤ n → ‖X c (P i) - q‖ ≤ 9 ^ i * ‖X c p - q‖ := by
    intro i
    induction i with
    | zero => intro _; rw [hP]; simp
    | succ i ih =>
      intro hi
      have h3 := ih (by omega)
      obtain ⟨h4, h5⟩ := hre i (by omega)
      have h6 : ‖P (i + 1) - P i‖ = ‖w - p‖ / n := by
        have : P (i + 1) - P i = ((1 / n : ℝ) : ℂ) * (w - p) := by rw [hP, hP]; push_cast; ring
        rw [this, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; ring
      rcases eq_or_ne w p with rfl | hne
      · have h7 : ∀ j, P j = w := fun j => by rw [hP]; simp
        rw [h7]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
      have h0 : 0 < ‖w - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have h7 : 0 < (P i).re := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) h4) hn'.le
      have h8 := X_step hc h7 h5 (w := P (i + 1)) (by rw [h6, div_le_iff₀ hn']; linarith) hq
      calc ‖X c (P (i + 1)) - q‖ = ‖(X c (P (i + 1)) - X c (P i)) + (X c (P i) - q)‖ :=
          by congr 1; ring
        _ ≤ 8 * ‖X c (P i) - q‖ + ‖X c (P i) - q‖ := (norm_add_le _ _).trans (by linarith)
        _ ≤ 9 ^ (i + 1) * ‖X c p - q‖ := by rw [pow_succ]; linarith
  have h3 := key n le_rfl
  have h4 : P n = w := by rw [hP, div_self hn'.ne']; simp
  rw [h4] at h3
  calc ‖X c w - X c p‖ = ‖(X c w - q) - (X c p - q)‖ := by congr 1; ring
    _ ≤ ‖X c w - q‖ + ‖X c p - q‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/--
a continuous map of the strip which commutes with the period and the doubling is at bounded
relative distance from the identity
-/
lemma log_bound {ε : ℝ} (hε : 0 < ε) {ℓ : ℂ → ℂ} (h1 : ContinuousOn ℓ (St ε))
    (h2 : ∀ s ∈ St ε, 0 < (ℓ s).re) (h3 : ∀ s ∈ St ε, ℓ (s + 2 * π * I) = ℓ s + 2 * π * I)
    (h4 : ∀ s ∈ St (ε / 2), ℓ (2 * s) = 2 * ℓ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ St (ε / 2), ‖ℓ s - s‖ ≤ C * s.re ∧ ‖ℓ s - s‖ ≤ C * (ℓ s).re :=
  by
  set Q : Set ℂ := Icc (ε / 4) (ε / 2) ×ℂ Icc 0 (2 * π) with hQ
  have hQc : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  have hQS : Q ⊆ St ε := fun s hs => ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  have hQn : Q.Nonempty := ⟨((ε / 4 : ℝ) : ℂ), by
    rw [hQ, mem_reProdIm, ofReal_re, ofReal_im]
    exact ⟨⟨le_rfl, by linarith⟩, le_rfl, Real.two_pi_pos.le⟩⟩
  obtain ⟨C₀, hC₀⟩ :=
    (hQc.image_of_continuousOn ((h1.mono hQS).sub continuousOn_id)).isBounded.exists_norm_le
  obtain ⟨x, hx, hxm⟩ :=
    hQc.exists_isMinOn hQn (continuous_re.comp_continuousOn (h1.mono hQS))
  set m := (ℓ x).re with hm
  have hm0 : 0 < m := h2 x (hQS hx)
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg _).trans
      (hC₀ _ (mem_image_of_mem _ hx))
        -- on the fundamental strip
  have per : ∀ k : ℤ, ∀ s ∈ St ε, ℓ (s + k * (2 * π * I)) = ℓ s + k * (2 * π * I) :=
    by
    have hmem : ∀ k : ℤ, ∀ s ∈ St ε, s + k * (2 * π * I) ∈ St ε := fun k s hs => by
      simpa [St] using hs
    intro k
    induction k using Int.induction_on with
    | zero => intro s _; simp
    | succ k ih =>
      intro s hs
      have := h3 _ (hmem k s hs)
      rw [ih s hs] at this
      push_cast at this ⊢; rw [add_mul, ← add_assoc, one_mul, this]; ring
    | pred k ih =>
      intro s hs
      have := h3 _ (hmem (-(k : ℤ) - 1) s hs)
      have h5 :
        s + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
          s + ((-(k : ℤ) : ℤ) : ℂ) * (2 * π * I) :=
        by push_cast; ring
      rw [h5, ih s hs] at this
      push_cast at this ⊢; linear_combination -this
  have b1 : ∀ s : ℂ, ε / 4 ≤ s.re → s.re ≤ ε / 2 → ‖ℓ s - s‖ ≤ C₀ ∧ m ≤ (ℓ s).re :=
    fun s a1 a2 => by
    have hs : s ∈ St ε := ⟨by linarith, by linarith⟩
    set k : ℤ := -⌊s.im / (2 * π)⌋ with hk
    have h5 : s + k * (2 * π * I) ∈ Q :=
      by
      have e1 : (s + k * (2 * π * I)).re = s.re := by simp
      have e2 : (s + k * (2 * π * I)).im = s.im - ⌊s.im / (2 * π)⌋ * (2 * π) := by
        simp [hk]; ring
      have h6 := Int.floor_le (s.im / (2 * π))
      have h7 := (Int.lt_floor_add_one (s.im / (2 * π))).le
      rw [le_div_iff₀ Real.two_pi_pos] at h6
      rw [div_le_iff₀ Real.two_pi_pos] at h7
      rw [hQ, mem_reProdIm, e1, e2]
      exact ⟨⟨a1, a2⟩, by linarith, by linarith⟩
    have h6 := hC₀ _ (mem_image_of_mem _ h5)
    have h7 : m ≤ (ℓ (s + k * (2 * π * I))).re := hxm h5
    rw [per k s hs] at h7
    simp only [Pi.sub_apply, id, per k s hs, add_sub_add_right_eq_sub] at h6
    exact
      ⟨h6, by simpa using h7⟩
        -- scaling
  have b2 :
    ∀ n : ℕ, ∀ s : ℂ, 0 < s.re → 2 ^ n * s.re ≤ ε / 2 → ℓ (2 ^ n * s) = 2 ^ n * ℓ s :=
    by
    intro n
    induction n with
    | zero => intro s _ _; simp
    | succ n ih =>
      intro s hs hn
      have h5 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ] at hn ⊢
      have h6 : 2 ^ n * s.re < ε / 2 := by nlinarith
      have h7 : (2 : ℂ) ^ n * s ∈ St (ε / 2) :=
        by
        have : ((2 : ℂ) ^ n * s).re = 2 ^ n * s.re := by
          rw [← re_ofReal_mul]
          push_cast
          rfl
        exact ⟨by rw [this]; positivity, by rw [this]; exact h6⟩
      rw [mul_right_comm, mul_comm _ (2 : ℂ), h4 _ h7, ih s hs h6.le]; ring
  refine ⟨max (4 * C₀ / ε) (C₀ / m) + 1, by positivity, fun s hs => ?_⟩
  obtain ⟨n, n1, n2⟩ : ∃ n : ℕ, ε / 4 ≤ 2 ^ n * s.re ∧ 2 ^ n * s.re ≤ ε / 2 :=
    by
    obtain ⟨n, n1, n2⟩ :=
      exists_nat_pow_near (x := ε / 2 / s.re) (y := (2 : ℝ)) ((one_le_div hs.1).2 hs.2.le)
        (by norm_num)
    rw [le_div_iff₀ hs.1] at n1
    rw [div_lt_iff₀ hs.1, pow_succ] at n2
    exact ⟨n, by linarith, n1⟩
  have hre : ∀ z : ℂ, ((2 : ℂ) ^ n * z).re = 2 ^ n * z.re := fun z => by
    rw [← re_ofReal_mul]; push_cast; rfl
  obtain ⟨h5, h6⟩ := b1 (2 ^ n * s) (by rw [hre]; exact n1) (by rw [hre]; exact n2)
  rw [b2 n s hs.1 n2] at h5 h6
  rw [hre] at h6
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h7 : 2 ^ n * ‖ℓ s - s‖ ≤ C₀ := by
    rwa [← mul_sub, norm_mul, norm_pow, Complex.norm_ofNat] at h5
  have m1 := le_max_left (4 * C₀ / ε) (C₀ / m)
  have m2 := le_max_right (4 * C₀ / ε) (C₀ / m)
  have hs' := h2 s ⟨hs.1, by linarith [hs.2]⟩
  constructor
  · have h8 : C₀ ≤ 4 * C₀ / ε * (2 ^ n * s.re) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]; nlinarith
    have h9 : ‖ℓ s - s‖ ≤ 4 * C₀ / ε * s.re := le_of_mul_le_mul_left (by linarith) hN
    exact h9.trans (mul_le_mul_of_nonneg_right (by linarith) hs.1.le)
  · have h8 : C₀ ≤ C₀ / m * (2 ^ n * (ℓ s).re) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm0]; nlinarith
    have h9 : ‖ℓ s - s‖ ≤ C₀ / m * (ℓ s).re := le_of_mul_le_mul_left (by linarith) hN
    exact h9.trans (mul_le_mul_of_nonneg_right (by linarith) hs'.le)

/-- the conformal conjugacy outside the filled Julia sets -/
noncomputable def Bc (y y' z : ℂ) : ℂ := Yb (Bo y z) y'

variable {Ω : Set ℂ} {T : ℂ → ℂ} {H : ℝ}

/-- **a hybrid conjugacy is near the conformal conjugacy** -/
theorem Trans.near (A : Trans y y' Ω T H) (hy : y ∈ M) (hy' : y' ∈ M) :
    ∃ δ C : ℝ,
      0 < δ ∧
        0 ≤ C ∧
          {z | Gr y z < δ} ⊆ Ω ∧
            ∀ z,
              0 < Gr y z →
                Gr y z < δ →
                  ∀ q,
                    Gr y' q = 0 →
                      ‖Bc y y' z - T z‖ ≤ C * ‖T z - q‖ ∧
                        ‖Bc y y' z - T z‖ ≤ C * ‖Bc y y' z - q‖ :=
  by
  obtain ⟨ε, ℓ, hε, hεΩ, l1, l2, l3, l4⟩ := A.exists_log hy hy'
  obtain ⟨C, hC, hb⟩ := log_bound hε l1 (fun s hs => (l2 s hs).1) l3 l4
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * C)
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h; · simp at hn; linarith
    · exact h
  refine
    ⟨min (ε / 2) (3 / (C + 1)), 9 ^ n + 1, by positivity, by positivity, fun z hz =>
      hεΩ
        ((show Gr y z < _ from hz).trans
          ((min_le_left (ε / 2) (3 / (C + 1))).trans_lt (half_lt_self hε))),
      fun z hz0 hz q hq => ?_⟩
  obtain ⟨s, s1, s2⟩ := X_surj hy hz0
  have hsr : 0 < s.re := by rw [s1]; exact hz0
  have hs : s ∈ St (ε / 2) := ⟨hsr, by rw [s1]; exact hz.trans_le (min_le_left _ _)⟩
  obtain ⟨b1, b2⟩ := hb s hs
  obtain ⟨t1, t2⟩ := l2 s ⟨hs.1, by linarith [hs.2]⟩
  have hB : Bc y y' z = X y' s := by rw [Bc, ← s2, X, Bo_Yb hy (one_lt_exp hsr), X]
  have h1 : s.re * (C + 1) < 3 := by
    rw [← lt_div_iff₀ (by linarith), s1]
    exact hz.trans_le (min_le_right _ _)
  have h2 : (ℓ s).re ≤ 3 :=
    by
    have := (re_le_norm (ℓ s - s)).trans b1
    rw [sub_re] at this; linarith
  have h3 : s.re ≤ 3 := by nlinarith
  rw [hB, ← s2, t2]
  constructor
  · exact
      X_chain hy' hn0 t1 h2 hsr h3 (by rw [norm_sub_rev]; nlinarith)
        (by rw [norm_sub_rev]; nlinarith) hq
  · rw [norm_sub_rev]
    exact X_chain hy' hn0 hsr h3 t1 h2 (by nlinarith) (by nlinarith) hq

end MLC.Str
