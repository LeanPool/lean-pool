/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Moshinsky.Arrival

/-! Bounded-harmonic superoscillating profiles on the C19 packet sector. -/

@[expose] public section

open Complex C19Wigner C19Talbot
open scoped BigOperators

namespace Superoscillation
noncomputable section

/-- Integer harmonics of the binomial packet. Physical positions are scaled by its order. -/
def harmonic (N : ℕ) (i : Fin (N + 1)) : ℤ := 2 * (i.val : ℤ) - N

/-- The fixed Aharonov–Berry weights for a twice-band-edge target. -/
def coefficient (N : ℕ) (i : Fin (N + 1)) : ℂ :=
  (3 / 2 : ℂ) ^ i.val * (-1 / 2 : ℂ) ^ (N - i.val) * (N.choose i.val : ℂ)

/-- An unnormalized scalar profile. Its spatial coordinate is measured in cutoff units. -/
def profile (N : ℕ) (x : ℝ) : ℂ :=
  initialPacket (harmonic N) (coefficient N) (x / N)

/-- Every active real harmonic is within the normalized unit band. -/
theorem harmonic_band (N : ℕ) (i : Fin (N + 1)) :
    |(harmonic N i : ℝ)| ≤ N := by
  have hi : (i.val : ℝ) ≤ N := by exact_mod_cast (show i.val ≤ N by omega)
  have h₀ : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  unfold harmonic
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem normalized_band {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    |(harmonic N i : ℝ) / N| ≤ 1 := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  exact harmonic_band N i

/-- The single binomial factor has only the two band-edge phases. -/
def seed (u : ℝ) : ℂ := (3 / 2) * unitPhase u + (-1 / 2) * unitPhase (-u)

theorem phase_pow (u : ℝ) (n : ℕ) :
    unitPhase u ^ n = unitPhase ((n : ℝ) * u) := by
  induction n with
  | zero => simp [unitPhase]
  | succ n ih =>
    rw [pow_succ, ih, ← C19Talbot.unitPhase_add, Nat.cast_succ]
    congr 1
    ring

theorem profile_eq_pow (N : ℕ) (x : ℝ) : profile N x = seed (x / N) ^ N := by
  unfold profile initialPacket seed
  rw [add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : i.val ≤ N := by omega
  change coefficient N i * unitPhase ((harmonic N i : ℝ) * (x / N)) = _
  rw [mul_pow, mul_pow, phase_pow, phase_pow]
  have hphase : (i.val : ℝ) * (x / N) + ((N - i.val : ℕ) : ℝ) * -(x / N) =
      (harmonic N i : ℝ) * (x / N) := by
    unfold harmonic
    push_cast [Nat.cast_sub hle]
    ring
  rw [← hphase, C19Talbot.unitPhase_add]
  unfold coefficient
  ring

theorem phase_taylor {u : ℝ} (hu : |u| ≤ 1) :
    ‖unitPhase u - (1 + I * (u : ℂ))‖ ≤ u ^ 2 := by
  have hn : ‖I * (u : ℂ)‖ = |u| := by simp [Complex.norm_real, Real.norm_eq_abs]
  have hh := Complex.norm_exp_sub_one_sub_id_le (x := I * (u : ℂ)) (hn.trans_le hu)
  rw [hn, sq_abs] at hh
  simpa only [unitPhase, sub_add_eq_sub_sub] using hh

private theorem seed_error {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ‖seed u - unitPhase (2 * u)‖ ≤ 6 * u ^ 2 := by
  have h₁ := phase_taylor (show |u| ≤ 1 from hu.trans (by norm_num))
  have h₂ := phase_taylor (u := -u) (by rw [abs_neg]; exact hu.trans (by norm_num))
  have h₃ := phase_taylor (u := 2*u) (by rw [abs_mul]; norm_num; linarith)
  have hsplit : seed u - unitPhase (2*u) =
      (3 / 2 : ℂ) * (unitPhase u - (1 + I * (u : ℂ))) +
      (-1 / 2 : ℂ) * (unitPhase (-u) - (1 + I * ((-u : ℝ) : ℂ))) -
      (unitPhase (2*u) - (1 + I * ((2*u : ℝ) : ℂ))) := by
    unfold seed
    push_cast
    ring
  rw [hsplit]
  refine (norm_sub_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
  rw [norm_mul, norm_mul, norm_div, norm_div, norm_neg]
  norm_num at h₂ h₃ ⊢
  nlinarith only [h₁, h₂, h₃]

theorem power_error {z w : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hw : ‖w‖ = 1) (he : ‖z - w‖ ≤ d) (N : ℕ) :
    ‖z ^ N - w ^ N‖ ≤ N * d * Real.exp (N * d) := by
  have hz : ‖z‖ ≤ Real.exp d := calc
    ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa [add_comm] using norm_le_insert' z w
    _ ≤ 1 + d := by linarith
    _ ≤ Real.exp d := by simpa [add_comm] using Real.add_one_le_exp d
  induction N with
  | zero => simp
  | succ N ih =>
    have hupper : 1 ≤ Real.exp ((N : ℝ) * d + d) :=
      Real.one_le_exp (by positivity)
    rw [pow_succ, pow_succ, show z ^ N * z - w ^ N * w =
      (z ^ N - w ^ N) * z + w ^ N * (z - w) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hw, one_pow, one_mul]
    calc
      _ ≤ ((N : ℝ) * d * Real.exp (N * d)) * Real.exp d + d :=
        add_le_add (mul_le_mul ih hz (norm_nonneg _) (by positivity)) he
      _ ≤ (N + 1 : ℕ) * d * Real.exp ((N + 1 : ℕ) * d) := by
        rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add]
        have hh : d ≤ d * (Real.exp (N * d) * Real.exp d) := by
          rw [← Real.exp_add]
          exact le_mul_of_one_le_right hd hupper
        nlinarith only [hh]

/-- Explicit uniform amplitude error. The factor (6 X^2/N) controls the
price of mimicking a wave of twice the cutoff across an entire window. -/
theorem short_ripple_bound {N : ℕ} (hN : 0 < N) {X : ℝ}
    (hX : 2 * X ≤ (N : ℝ)) {x : ℝ} (hx : |x| ≤ X) :
    ‖profile N x - unitPhase (2*x)‖ ≤
      (6 * X^2 / N) * Real.exp (6 * X^2 / N) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  let u := x / (N : ℝ)
  let d := 6 * X^2 / (N : ℝ)^2
  have hu : |u| ≤ 1 / 2 := by
    dsimp [u]
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    linarith
  have hXX : x^2 ≤ X^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hu' : 6*u^2 ≤ d := by
    dsimp [u, d]
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have he := (seed_error hu).trans hu'
  have h := power_error (z := seed u) (w := unitPhase (2*u)) (by positivity)
    (unitPhase_norm _) he N
  have hphase : unitPhase (2*u) ^ N = unitPhase (2*x) := by
    rw [phase_pow]
    congr 1
    dsimp [u]
    field_simp
  rw [hphase] at h
  rw [profile_eq_pow]
  change ‖seed u ^ N - unitPhase (2*x)‖ ≤ _
  convert h using 2 <;> dsimp [d] <;> field_simp

/-- The same strict unit-band preparation works at every point of a prescribed window. -/
theorem exists_short_ripple_profile (X : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ 2 * X ≤ (N : ℝ) ∧
      (6 * X^2 / N) * Real.exp (6 * X^2 / N) < η := by
  let d := min 1 (η / Real.exp 1)
  have hd : 0 < d := lt_min zero_lt_one (div_pos hη (Real.exp_pos _))
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (2 * X) (6 * X^2 / d)))
  have hp : (0 : ℝ) < N := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)
  have hX := (le_max_left (2 * X) (6 * X^2 / d)).trans
    (le_max_right (1 : ℝ) (max (2 * X) (6 * X^2 / d)))
  have hsmall : 6 * X^2 / N < d := by
    apply (div_lt_iff₀ hp).2
    rw [mul_comm d (N : ℝ)]
    apply (div_lt_iff₀ hd).1
    exact ((le_max_right (2 * X) _).trans (le_max_right (1 : ℝ) _)).trans_lt hN
  have hb : Real.exp (6 * X^2 / N) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (hsmall.le.trans (min_le_left _ _))
  have hc : 6 * X^2 / N < η / Real.exp 1 := hsmall.trans_le (min_le_right _ _)
  exact ⟨N, by exact_mod_cast hp, (hX.trans_lt hN).le,
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans_lt
      ((lt_div_iff₀ (Real.exp_pos _)).1 hc)⟩

end
end Superoscillation
