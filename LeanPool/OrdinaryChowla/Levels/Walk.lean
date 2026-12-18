/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.System

/-! # The three normalized moves and the finite contradiction

At level j+1 try the downward move, then the upward move. If neither succeeds,
subtract a fraction of the raised and lowered test and renormalize on the
same level. The support radius and cost in State cover every alternative.
-/

@[expose] public section
noncomputable section

namespace Chowla.Levels.System.Inputs

variable {T : Type*} [SMul ℝ T] [Sub T] {M : System T} {p : Params}
variable (H : M.Inputs p) (h : Regular p)
include H h

theorem down {n j : ℕ} {a : T} (s : M.State p n (j + 1) a)
    (hv : M.size (M.U a) ≤ p.ratio j / (1 + p.g)) :
    M.State p (n + 1) j (((1 + p.g) / p.ratio j) • M.U a) := by
  have hj := Nat.le_of_succ_le s.level
  have hd := h.ratio_pos hj
  have hg : 0 < 1 + p.g := by linarith [h.g_pos]
  have ht := (div_pos hg hd).le
  have hu := H.lower s.legal
  refine ⟨hj, H.weaken (H.scale hu ht) ?_ ?_, ?_, ?_⟩
  · rw [Params.radius_succ]
    linarith [h.xi_nonneg]
  · rw [Params.cost_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.down_cost hj) (zero_le_one.trans (h.cost_ge n))
  · rw [H.size_scale hu ht]
    calc
      _ ≤ (1 + p.g) / p.ratio j * (p.ratio j / (1 + p.g)) :=
        mul_le_mul_of_nonneg_left hv ht
      _ = 1 := by field_simp
  · rw [H.pair_scale _ hu, ← H.recurrence s.legal]
    calc
      _ = (1 + p.g) / p.ratio j * (p.target n * p.D (j + 1)) := by
        rw [Params.target_succ, Params.D_succ]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left s.value ht

theorem up {n j : ℕ} {a c : T} (hj : j < p.J)
    (hc : M.test (j + 1) (p.radius n + 2 * p.ξ) (2 * p.cost n) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c)))
    (hv : p.q / 3 < M.size (M.U a))
    (val : p.target (n + 1) * p.D (j + 1) * (M.size (M.U a) + p.ε) ≤ M.pair (j + 1) c) :
    M.State p (n + 1) (j + 1) ((1 / (M.size (M.U a) + p.ε)) • c) := by
  have hd : 0 < M.size (M.U a) + p.ε := by linarith [h.q_pos, h.eps_nonneg]
  have ht := (one_div_pos.mpr hd).le
  refine ⟨hj, H.weaken (H.scale hc ht) ?_ ?_, ?_, ?_⟩
  · rw [Params.radius_succ]
    linarith [h.xi_nonneg]
  · rw [Params.cost_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.up_cost hv) (zero_le_one.trans (h.cost_ge n))
  · rw [H.size_scale hc ht, one_div, ← div_eq_inv_mul]
    exact (div_le_one hd).2 (e.raised_le (H.nonneg _) h.eps_nonneg)
  · rw [H.pair_scale _ hc, one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ hd).2 val

/-- If the upward move fails, the recurrence bounds the pairing of the correction. -/
theorem correction_pair {n j : ℕ} {a c : T} (hj : j + 1 ≤ p.J)
    (hc : M.test (j + 1 + 1) (p.radius n + 2 * p.ξ) (2 * p.cost n) c)
    (hv : p.q / 3 < M.size (M.U a))
    (hd : p.ratio j / (1 + p.g) < M.size (M.U a))
    (fail : M.pair (j + 1 + 1) c <
      p.target (n + 1) * p.D (j + 1 + 1) * (M.size (M.U a) + p.ε)) :
    M.pair (j + 1) (M.U c) ≤ p.target n * p.D (j + 1) *
      ((1 - 3 * p.θ / 2) * M.size (M.U a) ^ 2) := by
  rw [← H.recurrence hc]
  refine le_trans fail.le ?_
  calc
    _ = p.target n * p.D (j + 1) *
        ((1 + p.g) * p.ratio (j + 1) * (M.size (M.U a) + p.ε)) := by
      rw [Params.target_succ, Params.D_succ p (j + 1)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.adjacent_bound hv hd)
      (mul_nonneg (h.target_pos _).le (h.D_pos hj).le)

theorem stay {n j : ℕ} {a c : T} (s : M.State p n j a)
    (hc : M.test (j + 1) (p.radius n + 2 * p.ξ) (2 * p.cost n) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c)))
    (hv : p.q / 3 < M.size (M.U a))
    (small : M.pair j (M.U c) ≤ p.target n * p.D j *
      ((1 - 3 * p.θ / 2) * M.size (M.U a) ^ 2)) :
    M.State p (n + 1) j ((1 / p.divisor (M.size (M.U a))) • (a - p.θ • M.U c)) := by
  have hv₀ := H.nonneg (M.U a)
  have hv₂ : M.size (M.U a) ≤ 2 := by
    linarith [H.contraction h.eps_nonneg s.legal hc e, s.unit, h.eps_le]
  have hd : 0 < p.divisor (M.size (M.U a)) := by linarith [h.divisor_ge hv₀ hv₂]
  have ht := (one_div_pos.mpr hd).le
  have hA := H.weaken s.legal (show p.radius n ≤ p.radius (n + 1) by
    rw [Params.radius_succ]; linarith [h.xi_nonneg]) le_rfl
  have hC := H.weaken (H.lower hc)
    (show p.radius n + 2 * p.ξ + p.ξ ≤ p.radius (n + 1) by rw [Params.radius_succ]; linarith)
    le_rfl
  have hsub := H.sub hA (H.scale hC h.theta_pos.le)
  refine ⟨s.level, H.weaken (H.scale hsub ht) le_rfl ?_, ?_, ?_⟩
  · rw [Params.cost_succ]
    calc
      _ = 1 / p.divisor (M.size (M.U a)) * (1 + 6 * p.θ) * p.cost n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.stay_cost hv₀ hv₂)
        (zero_le_one.trans (h.cost_ge n))
  · rw [H.size_scale hsub ht, one_div, ← div_eq_inv_mul, div_le_one hd]
    have hs := h.stay_square (H.nonneg _) s.unit hv e
    rw [← H.size_sub p.θ s.legal hC] at hs
    by_contra! hbad
    have hpos := mul_pos (sub_pos.mpr hbad) (add_pos (hd.trans hbad) hd)
    nlinarith only [hs, hpos]
  · rw [H.pair_scale _ hsub, H.pair_sub p.θ s.legal hC, one_div,
      ← div_eq_inv_mul, le_div_iff₀ hd, Params.target_succ]
    have hpos := mul_pos (h.target_pos n) (h.D_pos s.level)
    calc
      _ = p.target n * p.D j * ((1 + p.g) * p.divisor (M.size (M.U a))) := by ring
      _ ≤ p.target n * p.D j * (1 - p.θ * ((1 - 3 * p.θ / 2) * M.size (M.U a) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h.stay_gain hv) hpos.le
      _ ≤ _ := by linarith only [s.value, mul_le_mul_of_nonneg_left small h.theta_pos.le]

/-- A successful adjacent move or a successful correction at the current level. -/
theorem step {n j : ℕ} {a : T} (hn : n < p.N) (s : M.State p n j a) :
    ∃ i b, M.State p (n + 1) i b ∧ i ≤ j + 1 ∧ j ≤ i + 1 := by
  obtain ⟨hj₀, hj⟩ := H.interior h hn.le s
  cases j with
  | zero => omega
  | succ j =>
    by_cases hd : M.size (M.U a) ≤ p.ratio j / (1 + p.g)
    · exact ⟨j, _, H.down h s hd, by omega, le_rfl⟩
    have hv := h.large_of_not_down (Nat.le_of_succ_le s.level) (H.nonneg _) (lt_of_not_ge hd)
    have hr : p.radius n ≤ 3 := by linarith [h.radius_le hn.le]
    obtain ⟨c, hc, e⟩ := H.raise hj₀ hj (h.radius_ge _) hr (h.cost_ge _) (h.cost_le hn.le) s.legal
    by_cases hu : p.target (n + 1) * p.D (j + 1 + 1) * (M.size (M.U a) + p.ε) ≤ M.pair (j + 1 + 1) c
    · exact ⟨j + 1 + 1, _, H.up h hj hc e hv hu, le_rfl, by omega⟩
    have small := H.correction_pair h s.level hc hv (lt_of_not_ge hd) (lt_of_not_ge hu)
    exact ⟨j + 1, _, H.stay h s hc e hv small, by omega, by omega⟩

/-- Begin at level one and iterate every move while it is needed. -/
theorem iterate {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1)
    (hv : p.δ / 8 ≤ M.pair 1 a) {n : ℕ} (hn : n ≤ p.N) :
    ∃ j b, M.State p n j b := by
  induction n with
  | zero =>
    refine ⟨1, a, Nat.le_trans (by decide : 1 ≤ 2) h.depth, ?_, hu, ?_⟩
    · simpa only [Params.radius_zero, Params.cost_zero] using ha
    · rw [Params.target_zero, Params.D_one]
      convert hv using 1
      have := h.q_pos
      field_simp
  | succ n ih =>
    obtain ⟨j, b, s⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨i, c, t, _, _⟩ := H.step h hn s
    exact ⟨i, c, t⟩

/-- Main finite contradiction for the initial unit test at level one. -/
theorem normalized {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1) :
    M.pair 1 a < p.δ / 8 := by
  by_contra! hv
  obtain ⟨j, b, s⟩ := H.iterate h ha hu hv (le_refl p.N)
  have hj := (H.interior h (le_refl p.N) s).2
  have hmax := H.interior_bound h hj (h.radius_ge _) (h.radius_le (le_refl p.N))
    (h.cost_ge _) (h.cost_descent (le_refl p.N) hj.le) s.legal s.unit
  exact (not_lt_of_ge hmax) ((h.final_target s.level).trans_le s.value)

/-- For a cost-one starting word D, apply the unit result to D/4. -/
theorem initial {d : T} (hd : M.test 1 2 1 d) (hu : M.size d ≤ 4) :
    M.pair 1 d < p.δ / 2 := by
  have ht : 0 ≤ (1 : ℝ) / 4 := by norm_num
  have ha : M.test 1 2 1 ((1 / 4 : ℝ) • d) :=
    H.weaken (H.scale hd ht) le_rfl (by norm_num)
  have ha' : M.size ((1 / 4 : ℝ) • d) ≤ 1 := by rw [H.size_scale hd ht]; linarith
  have hval := H.normalized h ha ha'
  rw [H.pair_scale _ hd] at hval
  linarith

end Chowla.Levels.System.Inputs
