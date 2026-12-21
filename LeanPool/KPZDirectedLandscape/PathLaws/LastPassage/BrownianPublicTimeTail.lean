/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTimeTailEstimates

/-! # Brownian public time tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

-- Rescale common signed estimates and cover the absolute-value event.
private theorem signed_tail_rescale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (R S ku kl c : ℝ) (hR : 0 ≤ R) (hS : 0 < S) (hc : 0 < c)
    (hu : ∀ t : ℝ, 1 ≤ t → μ.real {ω | S * (1 + t) * R < X ω} ≤
      ku * Real.exp (-c * t ^ ((3 : ℝ) / 4)))
    (hl : ∀ t : ℝ, 1 ≤ t → μ.real {ω | X ω < -S * (1 + t) * R} ≤
      kl * Real.exp (-c * t ^ ((3 : ℝ) / 4)))
    (m : ℝ) (hm : 0 < m) :
    μ.real {ω | m * R < |X ω|} ≤
      max (ku + kl) (Real.exp c) * Real.exp (-(c / (2 * S) ^ ((3 : ℝ) / 4)) * m ^ ((3 : ℝ) / 4))
        := by
  let d := (2 * S) ^ ((3 : ℝ) / 4)
  have hd : 0 < d := Real.rpow_pos_of_pos (by positivity) _
  by_cases hmS : 2 * S ≤ m
  · -- At large thresholds use the two signed bounds with t = m / (2S).
    let t := m / (2 * S)
    have ht : 1 ≤ t := (le_div_iff₀ (by positivity : 0 < 2 * S)).2 (by simpa only [one_mul] using
      hmS)
    have hmul : (2 * S) * t = m := by dsimp [t]; field_simp
    have hscale : S * (1 + t) ≤ m := by nlinarith only [hS, ht, hmul]
    have hthreshold := mul_le_mul_of_nonneg_right hscale hR
    have hcover : {ω | m * R < |X ω|} ⊆
        {ω | S * (1 + t) * R < X ω} ∪ {ω | X ω < -S * (1 + t) * R} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rcases lt_abs.mp hω with h | h <;> [left; right] <;> linarith only [h, hthreshold]
    have hp : t ^ ((3 : ℝ) / 4) = m ^ ((3 : ℝ) / 4) / d := by
      dsimp [t, d]
      exact Real.div_rpow hm.le (by positivity) _
    have heq : -c * t ^ ((3 : ℝ) / 4) = -(c / d) * m ^ ((3 : ℝ) / 4) := by rw [hp]; ring
    have hbound := (measureReal_mono hcover (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have hupper := hu t ht
    have hlower := hl t ht
    rw [heq] at hupper hlower
    calc
      _ ≤ (ku + kl) * Real.exp (-(c / d) * m ^ ((3 : ℝ) / 4)) := by linarith only [hbound, hupper,
        hlower]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · -- At small thresholds the probability-one bound is absorbed by exp c.
    have hp := Real.rpow_le_rpow hm.le (le_of_not_ge hmS) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    have he : 1 ≤ Real.exp c * Real.exp (-(c / d) * m ^ ((3 : ℝ) / 4)) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have heq : (c / d) * d = c := by field_simp
      have hmul := mul_le_mul_of_nonneg_left hp (div_nonneg hc.le hd.le)
      change m ^ ((3 : ℝ) / 4) ≤ d at hp
      nlinarith only [hmul, heq]
    exact measureReal_le_one.trans (he.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.exp_pos _).le))
/-- The terminal-time increment tail follows from the three signed bounds
`brownian_public_terminal_time_increment_local_upper_tail`,
`brownian_public_terminal_time_increment_global_upper_tail`, and
`brownian_public_terminal_time_increment_lower_tail`. -/
theorem brownian_public_terminal_time_increment_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n H r x y A : ℝ) (hn : 1 ≤ n) (hH : 1 / b ≤ H) (hr : 1 / n ≤ r) (hHr : H + r ≤ 2 * b),
    ∀ (hx : |x| ≤ b) (hy : |y| ≤ b),
    ∀ (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b)),
    ∀ (a d : ℕ), (a : ℝ) = n * H → ((d + 1 : ℕ) : ℝ) = n * r →
    ∀ (ℓ j : ℤ), ℓ = j + (a + d + 1 : ℕ) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
    (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ m : ℝ, 0 < m →
    let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
    let C := Y + r
    let Δ := fun ω => n ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
        ⟨(A, C), by
          have hnpos : 0 < n := by linarith
          have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
          have hg := brownian_public_terminal_time_geometry b n H r x y hb hn
            hH hrpos.le hHr hx hy hscale
          dsimp [C, Y]
          linarith [hg.1]⟩ - Real.sqrt n * (H + r + C - A)) -
      n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B ⟨a + 1, by omega⟩ ℓ A (Y - A).toNNReal ω -
          Real.sqrt n * (H + ((Y - A).toNNReal : ℝ)))
    NullMeasurableSet {ω | m * r ^ ((1 : ℝ) / 6) < |Δ ω|} μ ∧
    μ.real {ω | m * r ^ ((1 : ℝ) / 6) < |Δ ω|} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  -- Fix constants from the three signed estimates before the grid is chosen.
  obtain ⟨Kl, cl, Ll, hKl, hcl, hLl, hlocal⟩
    := brownian_public_terminal_time_increment_local_upper_tail b hb
  obtain ⟨Kg, cg, Lg, hKg, hcg, hLg, hglobal⟩
    := brownian_public_terminal_time_increment_global_upper_tail b hb
  obtain ⟨Kd, cd, hKd, hcd, hlower⟩ := brownian_public_terminal_time_increment_lower_tail b hb
  let S := max Ll (max Lg Kd)
  let c₀ := min cl (min cg cd)
  have hS : 0 < S := lt_of_lt_of_le hLl (le_max_left _ _)
  have hc₀ : 0 < c₀ := lt_min hcl (lt_min hcg hcd)
  have hd : 0 < (2 * S) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨max (Kl + Kg + Kd) (Real.exp c₀), c₀ / (2 * S) ^ ((3 : ℝ) / 4),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), div_pos hc₀ hd, ?_⟩
  intro n H r x y A hn hH hr hHr hx hy hscale a d ha hd ℓ j hℓ Ω _ μ _ B hB hind m hm
  have hn0 : 0 < n := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hn0) hr
  have hH0 : 0 < H := lt_of_lt_of_le (one_div_pos.mpr hb) hH
  have hrb : r ≤ 2 * b := by linarith
  have hg := brownian_public_terminal_time_geometry b n H r x y hb hn hH hr0.le hHr hx hy hscale
  let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  let C := Y + r
  have hAY : A ≤ Y := by dsimp [Y]; linarith [hg.1]
  have hAC : A ≤ C := by dsimp [C]; linarith
  let Δ := fun ω => n ^ ((1 : ℝ) / 6) *
    (lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
      ⟨(A, C), hAC⟩ - Real.sqrt n * (H + r + C - A)) -
    n ^ ((1 : ℝ) / 6) * (prefixSliceValue B ⟨a + 1, by omega⟩ ℓ A
      (Y - A).toNNReal ω - Real.sqrt n * (H + ((Y - A).toNNReal : ℝ)))
  change NullMeasurableSet {ω | m * r ^ ((1 : ℝ) / 6) < |Δ ω|} μ ∧ _
  refine ⟨brownian_public_time_increment_event_nullMeasurable μ B hB n H r A Y C hAC a d ℓ m, ?_⟩
  have hR : 0 ≤ r ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hr0.le _
  have hLlS : Ll ≤ S := le_max_left _ _
  have hLgS : Lg ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hKdS : Kd ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  -- The two upper regimes have a common threshold and exponential rate.
  have hU : ∀ t : ℝ, 1 ≤ t → μ.real {ω | S * (1 + t) * r ^ ((1 : ℝ) / 6) < Δ ω} ≤
      (Kl + Kg) * Real.exp (-c₀ * t ^ ((3 : ℝ) / 4)) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    have hpos : 0 ≤ (1 + t) * r ^ ((1 : ℝ) / 6) := mul_nonneg (by linarith) hR
    by_cases hw : t * r ^ ((1 : ℝ) / 3) ≤ 1
    · have h : μ.real {ω | Ll * (1 + t) * r ^ ((1 : ℝ) / 6) < Δ ω} ≤
          Kl * Real.exp (-cl * t ^ ((3 : ℝ) / 4)) :=
        hlocal n H r x y A hn hH hr hHr hx hy hscale a d ha hd ℓ j hℓ μ B hB hind t ht hw
      have he : Real.exp (-cl * t ^ ((3 : ℝ) / 4)) ≤ Real.exp (-c₀ * t ^ ((3 : ℝ) / 4)) := by
        apply Real.exp_le_exp.mpr
        have hmin : c₀ ≤ cl := min_le_left _ _
        nlinarith only [hmin, Real.rpow_nonneg ht0 ((3 : ℝ) / 4)]
      calc
        _ ≤ μ.real {ω | Ll * (1 + t) * r ^ ((1 : ℝ) / 6) < Δ ω} := by
          apply measureReal_mono _ (measure_ne_top μ _)
          intro ω hω
          have hs := mul_le_mul_of_nonneg_right hLlS hpos
          simp only [Set.mem_ofPred_eq] at hω ⊢
          nlinarith only [hs, hω]
        _ ≤ _ := h
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left he hKl.le, hKg, Real.exp_pos (-c₀ * t
          ^ ((3 : ℝ) / 4))]
    · have h : μ.real {ω | Lg * (1 + t) * r ^ ((1 : ℝ) / 6) < Δ ω} ≤
          Kg * Real.exp (-cg * t ^ ((3 : ℝ) / 4)) :=
        hglobal n H r x y A hn hH hr hHr hx hy hscale a d ha hd ℓ j hℓ μ B hB hind t ht
          (lt_of_not_ge hw)
      have he : Real.exp (-cg * t ^ ((3 : ℝ) / 4)) ≤ Real.exp (-c₀ * t ^ ((3 : ℝ) / 4)) := by
        apply Real.exp_le_exp.mpr
        have hmin : c₀ ≤ cg := (min_le_right _ _).trans (min_le_left _ _)
        nlinarith only [hmin, Real.rpow_nonneg ht0 ((3 : ℝ) / 4)]
      calc
        _ ≤ μ.real {ω | Lg * (1 + t) * r ^ ((1 : ℝ) / 6) < Δ ω} := by
          apply measureReal_mono _ (measure_ne_top μ _)
          intro ω hω
          have hs := mul_le_mul_of_nonneg_right hLgS hpos
          simp only [Set.mem_ofPred_eq] at hω ⊢
          nlinarith only [hs, hω]
        _ ≤ _ := h
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left he hKg.le, hKl, Real.exp_pos (-c₀ * t
          ^ ((3 : ℝ) / 4))]
  -- Weaken the lower exponent to the same three-quarter rate.
  have hL : ∀ t : ℝ, 1 ≤ t → μ.real {ω | Δ ω < -S * (1 + t) * r ^ ((1 : ℝ) / 6)} ≤
      Kd * Real.exp (-c₀ * t ^ ((3 : ℝ) / 4)) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    have h : μ.real {ω | Δ ω < -Kd * (1 + t) * r ^ ((1 : ℝ) / 6)} ≤
        Kd * Real.exp (-cd * t ^ ((3 : ℝ) / 2)) :=
      hlower n H r A Y C hn hH0 hr hrb a d ha hd ℓ j hℓ hAY rfl μ B hB hind t ht0
    have hp := Real.rpow_le_rpow_of_exponent_le ht (show (3 : ℝ) / 4 ≤ 3 / 2 by norm_num)
    have hc : c₀ ≤ cd := (min_le_right _ _).trans (min_le_right _ _)
    have he : Real.exp (-cd * t ^ ((3 : ℝ) / 2)) ≤ Real.exp (-c₀ * t ^ ((3 : ℝ) / 4)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hp, hc, hcd, Real.rpow_nonneg ht0 ((3 : ℝ) / 4)]
    calc
      _ ≤ μ.real {ω | Δ ω < -Kd * (1 + t) * r ^ ((1 : ℝ) / 6)} := by
        apply measureReal_mono _ (measure_ne_top μ _)
        intro ω hω
        have hs := mul_le_mul_of_nonneg_right hKdS (mul_nonneg (show 0 ≤ 1 + t by linarith) hR)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        nlinarith only [hs, hω]
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_left he hKd.le
  exact signed_tail_rescale μ Δ _ S (Kl + Kg) Kd c₀ hR hS hc₀ hU hL m hm

end PathLaws.DL
