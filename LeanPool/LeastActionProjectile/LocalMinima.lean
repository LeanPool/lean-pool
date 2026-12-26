/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LeastActionProjectile.Extremals

/-!
# Which extremals are local minima

The broken line and the lower parabola are local minima. The upper parabola is not, nor is the
single parabola of the limiting case `gg = fh`: replacing the beginning of the first, or the whole
of the second, by other parabolas gives curves as close as one likes with a smaller action.
-/

@[expose] public section

open Real Set

namespace LeastActionProjectile

/-- **A local minimum** (in the uniform distance of parametrized curves): the curve has at most the
action of every curve from `F` to `H` that is close to it at every time. -/
def Curve.IsLocalMin {f h g : ℝ} (γ : Curve f h g) : Prop :=
  ∃ ε > 0, ∀ δ : Curve f h g,
    (∀ t ∈ Icc (0 : ℝ) 1, |δ.y t - γ.y t| < ε ∧ |δ.x t - γ.x t| < ε) → γ.action ≤ δ.action

/-- **The broken line is a local minimum.** -/
theorem brokenLine_isLocalMin {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g) :
    (brokenLine g hf hh).IsLocalMin := by
  refine ⟨min (g / 2) (g ^ 2 / (16 * f)), by positivity, fun δ hδ ↦ ?_⟩
  rw [brokenLine_action]
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨h1, h2⟩ := hδ _ hm
  have ey : (brokenLine g hf hh).y (1 / 2) = g := by
    dsimp only [brokenLine, brokenLineY]
    rw [glue_right (by norm_num), glue_left (by norm_num)]
    ring
  have ex : (brokenLine g hf hh).x (1 / 2) = 0 := by
    dsimp only [brokenLine, brokenLineX]
    rw [glue_right (by norm_num), glue_left (by norm_num)]
  rw [ey] at h1
  rw [ex, sub_zero] at h2
  have h3 := (abs_lt.1 (h1.trans_le (min_le_left _ _))).1
  have h4 := (abs_lt.1 (h2.trans_le (min_le_right _ _))).2
  refine δ.brokenAction_le_action_of_mem hf hm ?_
  rw [lt_div_iff₀ (by positivity)] at h4
  nlinarith

/-- **The lower parabola is a local minimum.** -/
theorem lowerParabola_isLocalMin {f h g r : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g) (hR : 0 < r)
    (hr : r ^ 2 = f * h - g ^ 2) :
    (parabola hg hr (add_sub_two_mul_pos hf hh hg hr)).IsLocalMin := by
  obtain ⟨m, hm⟩ : ∃ m, m = min f r := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min hf hR
  have hmf : m ≤ f := hm ▸ min_le_left _ _
  have hmr : m ≤ r := hm ▸ min_le_right _ _
  refine ⟨min 1 (4 * m ^ 2 / (4 * f + 4 * g + 1)), by positivity, fun δ hδ ↦ ?_⟩
  rw [parabola_action, arcAction_eq_lowerAction hf hh hR.le hr]
  refine δ.lowerAction_le_action hf fun t ht ↦ ?_
  obtain ⟨h1, h2⟩ := hδ t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (4 * m ^ 2 / (4 * f + 4 * g + 1)) := ⟨_, rfl⟩
  rw [← hε] at h1 h2
  have he1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have he2 : ε * (4 * f + 4 * g + 1) ≤ 4 * m ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]
    exact hε ▸ min_le_right _ _
  have he0 : 0 < ε := (abs_nonneg _).trans_lt h1
  change |δ.y t - 2 * g * t| < ε at h1
  change |δ.x t - arc f h r ((t - 0) / (1 - 0))| < ε at h2
  rw [sub_zero, sub_zero, div_one] at h2
  have hb : 4 * f * arc f h r t = (2 * g * t) ^ 2 + 4 * (f * (1 - t) + r * t) ^ 2 := by
    unfold arc
    linear_combination -4 * t ^ 2 * hr
  have hb2 : m ≤ f * (1 - t) + r * t := by nlinarith [ht.1, ht.2]
  have hb3 : m ^ 2 ≤ (f * (1 - t) + r * t) ^ 2 := pow_le_pow_left₀ hm0.le hb2 2
  have h3 := (abs_lt.1 h2).1
  have h4 : δ.y t ^ 2 < (2 * g * t + ε) ^ 2 := by
    refine sq_lt_sq' ?_ ?_
    · have := (abs_lt.1 h1).1
      have : 0 < 2 * g * t := mul_pos (by positivity) ht.1
      linarith
    · linarith [(abs_lt.1 h1).2]
  have h5 : 2 * g * t * ε ≤ 2 * g * ε :=
    mul_le_mul_of_nonneg_right (by nlinarith [ht.2]) he0.le
  have h6 : ε ^ 2 ≤ ε := by nlinarith
  have h7 : 4 * f * (arc f h r t - ε) < 4 * f * δ.x t :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  nlinarith

/-- The other parabola through the same two points has a smaller action when it is the lower
one. -/
theorem arcAction_lt {f h r : ℝ} (hr : 0 < r) (hs : 0 < f + h - 2 * r) :
    arcAction f h r < arcAction f h (-r) := by
  unfold arcAction
  have h1 := sq_sqrt hs.le
  have h2 := sq_sqrt (show 0 ≤ f + h - 2 * -r by linarith)
  refine lt_of_pow_lt_pow_left₀ 2
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sqrt_nonneg _)) ?_
  rw [mul_pow, mul_pow _ √(f + h - 2 * -r), h1, h2]
  nlinarith [pow_pos hr 3]

/-- **The upper parabola is not a local minimum**: it touches the bounding parabola, the envelope
of the trajectories from `F`, before it reaches `H`. -/
theorem upperParabola_not_isLocalMin {f h g R : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g)
    (hR : 0 < R)
    (hr' : (-R) ^ 2 = f * h - g ^ 2) :
    ¬ (parabola hg hr' (add_sub_two_mul_pos hf hh hg hr')).IsLocalMin := by
  rintro ⟨ε, hε, hmin⟩
  have hr : R ^ 2 = f * h - g ^ 2 := by rw [← hr', neg_sq]
  have hs := add_sub_two_mul_pos hf hh hg hr'
  rw [parabola_action] at hmin
  dsimp only [parabola] at hmin
  -- the point `P`, a little after the conjugate point
  obtain ⟨d, hd0, hdε, hdR⟩ : ∃ d, 0 < d ∧ d < ε ∧ d < R :=
    ⟨min ε R / 2, by positivity, by linarith [min_le_left ε R, lt_min hε hR],
      by linarith [min_le_right ε R, lt_min hε hR]⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (f + d) / (f + R) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hT1 : T < 1 := by rw [hT, div_lt_one (by positivity)]; linarith
  have hTd : T * (f + R) = f + d := by rw [hT]; field_simp
  obtain ⟨k, hk⟩ : ∃ k, k = arc f h (-R) T := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact arc_pos hg (by rw [neg_sq, hr]) hs T
  have hd2 : d ^ 2 = f * k - (g * T) ^ 2 := by
    rw [show d = T * (f + R) - f by linarith, hk, arc]
    linear_combination T ^ 2 * hr
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, r₂ = k + (1 - T) * (-(f + R) + (f + h + 2 * R) * T) := ⟨_, rfl⟩
  have h2 : r₂ ^ 2 = k * h - (g * (1 - T)) ^ 2 := by
    rw [hr₂, hk, arc]
    linear_combination (1 - T) ^ 2 * hr
  have H : TwoArcs f h g T k d r₂ := ⟨hg, hT0, hT1, hd2, h2,
    add_sub_two_mul_pos hf hk0 (mul_pos hg hT0) hd2,
    add_sub_two_mul_pos hk0 hh (mul_pos hg (sub_pos.2 hT1)) h2⟩
  have hs' : 0 < f + h - 2 * -R := hs
  have e1 : √(f + k - 2 * -d) = T * √(f + h - 2 * -R) := by
    rw [show f + k - 2 * -d = T ^ 2 * (f + h - 2 * -R) by
      rw [show d = T * (f + R) - f by linarith, hk, arc]; ring, Real.sqrt_mul (by positivity),
      sqrt_sq hT0.le]
  have e2 : √(k + h - 2 * r₂) = (1 - T) * √(f + h - 2 * -R) := by
    rw [show k + h - 2 * r₂ = (1 - T) ^ 2 * (f + h - 2 * -R) by
      rw [hr₂, hk, arc]; ring, Real.sqrt_mul (by positivity), sqrt_sq (by linarith)]
  -- the upper parabola is made of two arcs
  have hsum : arcAction f k (-d) + arcAction k h r₂ = arcAction f h (-R) := by
    unfold arcAction
    rw [e1, e2, hr₂, show d = T * (f + R) - f by linarith, hk, arc]
    ring
  have hle := hmin H.path fun t ht ↦ ?_
  · rw [H.action, ← hsum] at hle
    linarith [arcAction_lt hd0 H.s₁]
  · refine ⟨by simpa [TwoArcs.path] using hε, ?_⟩
    dsimp only [TwoArcs.path, joinedArcs]
    rcases lt_or_ge t T with hlt | hlt
    · rw [glue_left hlt]
      have hτ0 : 0 ≤ t / T := div_nonneg ht.1 hT0.le
      have hτ1 : t / T ≤ 1 := (div_le_one hT0).2 hlt.le
      have : arc f k d ((t - 0) / (T - 0)) - arc f h (-R) ((t - 0) / (1 - 0)) =
          4 * d * (t / T * (1 - t / T)) := by
        have ht' : t = t / T * T := by field_simp
        rw [sub_zero, sub_zero, sub_zero, div_one]
        generalize t / T = u at *
        rw [ht', show d = T * (f + R) - f by linarith, hk]
        unfold arc
        ring
      rw [this, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hτ0 (by linarith)))]
      nlinarith [sq_nonneg (t / T - 1 / 2)]
    · rw [glue_right hlt]
      have : arc k h r₂ ((t - T) / (1 - T)) - arc f h (-R) ((t - 0) / (1 - 0)) = 0 := by
        have h1T : 1 - T ≠ 0 := (sub_pos.2 hT1).ne'
        have ht' : t = T + (t - T) / (1 - T) * (1 - T) := by field_simp; ring
        rw [sub_zero, sub_zero, div_one]
        generalize (t - T) / (1 - T) = u at *
        rw [ht', hr₂, hk]
        unfold arc
        ring
      rw [this, abs_zero]
      exact hε

theorem cubic_gain {σ ρ β N : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) (hρσ : ρ < σ) (hσN : σ < N)
    (hNβ : N < β) (hD : β ^ 2 - N ^ 2 = σ ^ 2 - ρ ^ 2) :
    (β - N) ^ 2 * (2 * β + N) < (σ - ρ) ^ 2 * (σ + 2 * ρ) := by
  have hL : 4 * N * ((β - N) ^ 2 * (2 * β + N)) ≤ 3 * (β ^ 2 - N ^ 2) ^ 2 := by
    have : 0 ≤ (β - N) ^ 2 * ((β - N) * (3 * β + N)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    linear_combination this
  have hR : 3 * (σ ^ 2 - ρ ^ 2) ^ 2 ≤ 4 * σ * ((σ - ρ) ^ 2 * (σ + 2 * ρ)) := by
    have : 0 ≤ (σ - ρ) ^ 2 * ((σ - ρ) * (σ + 3 * ρ)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    linear_combination this
  have hR0 : 0 < (σ - ρ) ^ 2 * (σ + 2 * ρ) :=
    mul_pos (pow_pos (sub_pos.2 hρσ) 2) (by linarith)
  have h1 : 4 * σ * ((σ - ρ) ^ 2 * (σ + 2 * ρ)) < 4 * N * ((σ - ρ) ^ 2 * (σ + 2 * ρ)) :=
    mul_lt_mul_of_pos_right (by linarith) hR0
  rw [hD] at hL
  exact lt_of_mul_lt_mul_left ((hL.trans hR).trans_lt h1) (by linarith)

/-- The gain in the limiting case. With `N = hT + f`, `σ = hT`, `D = fh(1 - T)²` it comes down to
`(β - N)² (2β + N) < (σ - ρ)² (σ + 2ρ)`, where `ββ = NN + D` and `ρρ = σσ - D`. -/
theorem arcAction_add_lt {f h T ρ : ℝ} (hf : 0 < f) (hh : 0 < h) (hT0 : 0 < T) (hT1 : T < 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 = (h * T) ^ 2 - f * h * (1 - T) ^ 2) :
    arcAction f (h * T ^ 2) 0 + arcAction (h * T ^ 2) h ρ < arcAction f h 0 := by
  have hk : 0 < h * T ^ 2 := by positivity
  have hD : 0 < f * h * (1 - T) ^ 2 := mul_pos (by positivity) (pow_pos (sub_pos.2 hT1) 2)
  have hs : 0 < h * T ^ 2 + h - 2 * ρ := by
    have : ρ < h * T := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
    nlinarith [mul_pos hh (pow_pos (sub_pos.2 hT1) 2)]
  have hX := sq_sqrt hs.le
  have hA := sq_sqrt (show 0 ≤ f + h by positivity)
  have hB := sq_sqrt (show 0 ≤ f + h * T ^ 2 by positivity)
  have hBA : √(f + h * T ^ 2) < √(f + h) := by
    refine sqrt_lt_sqrt (by positivity) ?_
    nlinarith [mul_pos hh (sub_pos.2 (pow_lt_one₀ hT0.le hT1 two_ne_zero))]
  have hB0 := sqrt_pos.2 (show 0 < f + h * T ^ 2 by positivity)
  unfold arcAction
  simp only [mul_zero, sub_zero, add_zero]
  generalize √(f + h) = A at *
  generalize √(f + h * T ^ 2) = B at *
  have hA0 : 0 < A := hB0.trans hBA
  suffices hX2 : (h * T ^ 2 + h + ρ) * √(h * T ^ 2 + h - 2 * ρ) < A ^ 3 - B ^ 3 by
    have e1 : (f + h) * A = A ^ 3 := by rw [← hA]; ring
    have e2 : (f + h * T ^ 2) * B = B ^ 3 := by rw [← hB]; ring
    linarith
  refine lt_of_pow_lt_pow_left₀ 2 (sub_nonneg.2 (pow_le_pow_left₀ hB0.le hBA.le 3)) ?_
  rw [mul_pow, hX]
  obtain ⟨β, hβ⟩ : ∃ β, β = A * B := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = h * T := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = σ + f := ⟨_, rfl⟩
  obtain ⟨D, hDe⟩ : ∃ D, D = f * h * (1 - T) ^ 2 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ2 : β ^ 2 = N ^ 2 + D := by
    rw [hβ, mul_pow, hA, hB, hN, hσ, hDe]; ring
  rw [← hσ, ← hDe] at hρ
  rw [← hDe] at hD
  have hNβ : N < β := lt_of_pow_lt_pow_left₀ 2 hβ0.le (by linarith)
  have hρσ : ρ < σ := lt_of_pow_lt_pow_left₀ 2 hσ0.le (by linarith)
  have hsq : (A ^ 3 - B ^ 3) ^ 2 = (A ^ 2 + B ^ 2 - 2 * β) * (A ^ 2 + B ^ 2 + β) ^ 2 := by
    rw [hβ]; ring
  have hdiff : (A ^ 3 - B ^ 3) ^ 2 - (h * T ^ 2 + h + ρ) ^ 2 * (h * T ^ 2 + h - 2 * ρ) =
      (σ - ρ) ^ 2 * (σ + 2 * ρ) - (β - N) ^ 2 * (2 * β + N) := by
    have e1 : (A ^ 2 + B ^ 2 - 2 * β) * (A ^ 2 + B ^ 2 + β) ^ 2 =
        (A ^ 2 + B ^ 2) ^ 3 - 3 * (A ^ 2 + B ^ 2) * β ^ 2 - 2 * β * β ^ 2 := by ring
    have e2 : (h * T ^ 2 + h + ρ) ^ 2 * (h * T ^ 2 + h - 2 * ρ) =
        (h * T ^ 2 + h) ^ 3 - 3 * (h * T ^ 2 + h) * ρ ^ 2 - 2 * ρ * ρ ^ 2 := by ring
    have e3 : (σ - ρ) ^ 2 * (σ + 2 * ρ) = σ ^ 3 - 3 * σ * ρ ^ 2 + 2 * ρ * ρ ^ 2 := by ring
    have e4 : (β - N) ^ 2 * (2 * β + N) = N ^ 3 - 3 * N * β ^ 2 + 2 * β * β ^ 2 := by ring
    rw [hsq, e1, e2, e3, e4, hβ2, hρ, hA, hB, hDe, hN, hσ]
    ring
  have := cubic_gain hσ0 hρ0 hρσ (by linarith) hNβ (by linarith)
  linarith

/-- **The single parabola of the limiting case `gg = fh` is not a local minimum**: `H` is then on
the bounding parabola itself. -/
theorem tangentParabola_not_isLocalMin {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g)
    (hgg : g ^ 2 = f * h) :
    ¬ (parabola (r := 0) hg (by rw [hgg]; ring)
      (show 0 < f + h - 2 * 0 by linarith)).IsLocalMin := by
  rintro ⟨ε, hε, hmin⟩
  rw [parabola_action] at hmin
  dsimp only [parabola] at hmin
  -- a point `P` of the bounding parabola, close to `H`
  let q : ℝ → ℝ := fun T ↦ (h * T) ^ 2 - f * h * (1 - T) ^ 2
  let B : ℝ → ℝ := fun T ↦ 2 * |h * T ^ 2 - √(q T)| + |h * T ^ 2 + h - 2 * √(q T)| +
    |h * T ^ 2 - h| + 2 * (f + h) * |1 - T|
  have hq : Continuous q := by fun_prop
  have hB : Continuous B := by fun_prop
  have hq1 : q 1 = h ^ 2 := by simp only [q]; ring
  have hB1 : B 1 = 0 := by
    simp only [B, hq1, sqrt_sq hh.le]
    norm_num
    ring_nf
  have e1 : ∀ᶠ T in nhdsWithin 1 (Iio (1 : ℝ)), 0 < q T :=
    nhdsWithin_le_nhds (hq.continuousAt.eventually_const_lt (by rw [hq1]; positivity))
  have e2 : ∀ᶠ T in nhdsWithin 1 (Iio (1 : ℝ)), B T < ε :=
    nhdsWithin_le_nhds (hB.continuousAt.eventually_lt_const (by rw [hB1]; exact hε))
  have e3 : ∀ᶠ T in nhdsWithin 1 (Iio (1 : ℝ)), 0 < T :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  obtain ⟨T, ⟨⟨hqT, hBT⟩, hT0⟩, hT1⟩ := (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
  have hT1 : T < 1 := hT1
  have hρ := sq_sqrt hqT.le
  have hρ0 := sqrt_nonneg (q T)
  simp only [B] at hBT
  generalize √(q T) = ρ at *
  simp only [q] at hρ
  have h1T := sub_pos.2 hT1
  have h2 : ρ ^ 2 = h * T ^ 2 * h - (g * (1 - T)) ^ 2 := by rw [hρ, mul_pow g, hgg]; ring
  have H : TwoArcs f h g T (h * T ^ 2) 0 ρ := ⟨hg, hT0, hT1, by rw [mul_pow, hgg]; ring, h2,
    by simp only [mul_zero, sub_zero]; positivity,
    add_sub_two_mul_pos (by positivity) hh (mul_pos hg h1T) h2⟩
  have hle := hmin H.path fun t ht ↦ ?_
  · rw [H.action] at hle
    exact absurd hle (not_le.2 (arcAction_add_lt hf hh hT0 hT1 hρ0 hρ))
  · refine ⟨by simpa [TwoArcs.path] using hε, ?_⟩
    dsimp only [TwoArcs.path, joinedArcs]
    rw [sub_zero t, sub_zero (1 : ℝ), div_one]
    rw [abs_of_pos h1T] at hBT
    have hfh : 0 < (f + h) * (1 - T) := by positivity
    rcases lt_or_ge t T with hlt | hlt
    · rw [glue_left hlt]
      have hτ0 : 0 ≤ t / T := div_nonneg ht.1 hT0.le
      have hτ1 : t / T ≤ 1 := (div_le_one hT0).2 hlt.le
      have : arc f (h * T ^ 2) 0 ((t - 0) / (T - 0)) - arc f h 0 t =
          -(f * (1 - T) * (t / T * (2 - t / T * (1 + T)))) := by
        have ht' : t = t / T * T := by field_simp
        rw [sub_zero, sub_zero]
        generalize t / T = u at *
        rw [ht']
        unfold arc
        ring
      have h3 : 0 ≤ t / T * (2 - t / T * (1 + T)) := mul_nonneg hτ0 (by nlinarith)
      have h4 : t / T * (2 - t / T * (1 + T)) ≤ 2 := by nlinarith [mul_nonneg hτ0 hτ0]
      rw [this, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) h3)]
      have h5 : f * (1 - T) * (t / T * (2 - t / T * (1 + T))) ≤ f * (1 - T) * 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have := mul_pos hh h1T
      linarith [abs_nonneg (h * T ^ 2 - ρ), abs_nonneg (h * T ^ 2 + h - 2 * ρ),
        abs_nonneg (h * T ^ 2 - h)]
    · rw [glue_right hlt]
      have hu0 : 0 ≤ (t - T) / (1 - T) := div_nonneg (sub_nonneg.2 hlt) h1T.le
      have hu1 : (t - T) / (1 - T) ≤ 1 := (div_le_one h1T).2 (by linarith [ht.2])
      generalize (t - T) / (1 - T) = u at *
      have : arc (h * T ^ 2) h ρ u - arc f h 0 t = -(2 * u) * (h * T ^ 2 - ρ) +
          u ^ 2 * (h * T ^ 2 + h - 2 * ρ) + (h * T ^ 2 - h) +
          (1 - t) * (-(2 * f) + (f + h) * (1 + t)) := by
        unfold arc
        ring
      rw [this]
      have a1 : |-(2 * u) * (h * T ^ 2 - ρ)| ≤ 2 * |h * T ^ 2 - ρ| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have a2 : |u ^ 2 * (h * T ^ 2 + h - 2 * ρ)| ≤ |h * T ^ 2 + h - 2 * ρ| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu0 hu1)
      have a3 : |(1 - t) * (-(2 * f) + (f + h) * (1 + t))| ≤ (1 - T) * (2 * (f + h)) := by
        rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
        refine mul_le_mul (by linarith) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) h1T.le
        · nlinarith [ht.1, mul_nonneg (add_pos hf hh).le ht.1]
        · nlinarith [ht.2, mul_nonneg (add_pos hf hh).le (sub_nonneg.2 ht.2)]
      refine (abs_add_le _ _).trans_lt ?_
      have b1 := abs_add_le (-(2 * u) * (h * T ^ 2 - ρ) + u ^ 2 * (h * T ^ 2 + h - 2 * ρ))
        (h * T ^ 2 - h)
      have b2 := abs_add_le (-(2 * u) * (h * T ^ 2 - ρ)) (u ^ 2 * (h * T ^ 2 + h - 2 * ρ))
      linarith

end LeastActionProjectile
