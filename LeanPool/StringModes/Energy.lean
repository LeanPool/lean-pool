/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StringModes.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Mode energy partition

Declared model only. With declared occupation one quantum per
mode, the total energy of the first `N` phononic modes is the gap
times the triangular number `N (N + 1) / 2`, proved by induction
over the mode count. Partition statements follow exactly: the top
mode carries fraction `2 / (N + 1)` of the total, the fundamental
carries `2 / (N (N + 1))`, and two-mode partitions are
characterized. Declared amplitudes give a quadratic mode energy
whose nonnegativity and zero set are exact; that quadratic form
is the stability input used in `Stability`.

No thermal occupation, no zero-point sum, and no measured energy
is claimed. The triangular sum is finite by construction; no
infinite-tower energy is asserted.
-/

namespace LeanPool.StringModes

public section

/-- Total declared energy of modes `1` through `N`, one quantum
each, defined recursively on the mode count. -/
@[expose] def towerEnergy (h w c L : Rat) : Nat → Rat
  | 0 => 0
  | (N + 1) => towerEnergy h w c L N
      + modeEnergy h w c L (N + 1 : Nat)

theorem towerEnergy_zero (h w c L : Rat) :
    towerEnergy h w c L 0 = 0 := rfl

theorem towerEnergy_succ (h w c L : Rat) (N : Nat) :
    towerEnergy h w c L (N + 1)
      = towerEnergy h w c L N
        + modeEnergy h w c L (N + 1 : Nat) := rfl

/-- Triangular tower sum: total energy of the first `N` modes is
`h * gap * N (N + 1) / 2`. -/
theorem towerEnergy_formula (h w c L : Rat) (N : Nat) :
    towerEnergy h w c L N
      = h * gap w c L * (N : Rat) * ((N : Rat) + 1) / 2 := by
  induction N with
  | zero => simp [towerEnergy]
  | succ N ih =>
    rw [towerEnergy_succ, ih]
    unfold modeEnergy
    rw [modeFreq_eq_gap_mul]
    push_cast
    ring

theorem towerEnergy_pos {h w c L : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) {N : Nat}
    (hN : 0 < N) : 0 < towerEnergy h w c L N := by
  rw [towerEnergy_formula]
  have hN' : (0 : Rat) < N := by exact_mod_cast hN
  apply div_pos _ (by norm_num)
  exact mul_pos (mul_pos (mul_pos hh (gap_pos hw hc hL)) hN')
    (by linarith)

theorem towerEnergy_strictMono {h w c L : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (N : Nat) :
    towerEnergy h w c L N < towerEnergy h w c L (N + 1) := by
  rw [towerEnergy_succ]
  have hpos : 0 < modeEnergy h w c L ((N + 1 : Nat) : Rat) := by
    apply modeEnergy_pos hh hw hc hL
    positivity
  linarith

/-- Top-mode share: mode `N` carries exactly fraction
`2 / (N + 1)` of the `N`-mode tower energy. The share decays
with tower height; no single mode dominates a tall tower. -/
theorem top_mode_share {h w c L : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) {N : Nat}
    (hN : 0 < N) :
    modeEnergy h w c L (N : Rat) / towerEnergy h w c L N
      = 2 / ((N : Rat) + 1) := by
  rw [towerEnergy_formula]
  unfold modeEnergy
  rw [modeFreq_eq_gap_mul]
  have hg : gap w c L ≠ 0 := gap_ne_zero hw hc hL
  have hN' : (N : Rat) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  field_simp

/-- Fundamental share: mode `1` carries exactly fraction
`2 / (N (N + 1))` of the tower energy. -/
theorem fundamental_share {h w c L : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) {N : Nat}
    (hN : 0 < N) :
    modeEnergy h w c L 1 / towerEnergy h w c L N
      = 2 / ((N : Rat) * ((N : Rat) + 1)) := by
  rw [towerEnergy_formula]
  unfold modeEnergy
  rw [modeFreq_eq_gap_mul]
  have hg : gap w c L ≠ 0 := gap_ne_zero hw hc hL
  have hN' : (N : Rat) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  field_simp

theorem top_mode_share_le_one {h w c L : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) {N : Nat}
    (hN : 0 < N) :
    modeEnergy h w c L (N : Rat) / towerEnergy h w c L N ≤ 1 := by
  rw [top_mode_share hh hw hc hL hN]
  have hN' : (1 : Rat) ≤ N := by exact_mod_cast hN
  rw [div_le_one (by linarith : (0 : Rat) < (N : Rat) + 1)]
  linarith

/-- Average mode energy in the tower is `h * gap * (N + 1) / 2`,
exactly half the top mode energy plus half the fundamental. -/
theorem tower_average {h w c L : Rat} {N : Nat} (hN : 0 < N) :
    towerEnergy h w c L N / (N : Rat)
      = h * gap w c L * ((N : Rat) + 1) / 2 := by
  rw [towerEnergy_formula]
  have hN' : (N : Rat) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  field_simp

/-- Two-mode partition: modes `m` and `n` split their combined
energy in ratio `m : n`; mode `m` carries fraction `m / (m + n)`. -/
theorem two_mode_share {h w c L m n : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (hm : 0 < m)
    (hn : 0 < n) :
    modeEnergy h w c L m
      / (modeEnergy h w c L m + modeEnergy h w c L n)
      = m / (m + n) := by
  unfold modeEnergy
  rw [modeFreq_eq_gap_mul, modeFreq_eq_gap_mul]
  have hg : gap w c L ≠ 0 := gap_ne_zero hw hc hL
  field_simp

theorem two_mode_shares_sum_one {h w c L m n : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (hm : 0 < m)
    (hn : 0 < n) :
    modeEnergy h w c L m
        / (modeEnergy h w c L m + modeEnergy h w c L n)
      + modeEnergy h w c L n
        / (modeEnergy h w c L m + modeEnergy h w c L n)
      = 1 := by
  rw [two_mode_share hh hw hc hL hm hn]
  have e2 : modeEnergy h w c L n
        / (modeEnergy h w c L m + modeEnergy h w c L n)
      = n / (m + n) := by
    rw [add_comm (modeEnergy h w c L m) (modeEnergy h w c L n),
      add_comm m n]
    exact two_mode_share hh hw hc hL hn hm
  rw [e2, ← add_div]
  exact div_self (ne_of_gt (add_pos hm hn))

theorem equal_modes_equal_share {h w c L m : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (hm : 0 < m) :
    modeEnergy h w c L m
      / (modeEnergy h w c L m + modeEnergy h w c L m)
      = 1 / 2 := by
  rw [two_mode_share hh hw hc hL hm hm]
  field_simp
  ring

/-- Declared quadratic mode energy at amplitude `a`:
`(1/2) * k * a^2` with declared stiffness `k`. -/
@[expose] def quadEnergy (k a : Rat) : Rat := (1 / 2) * k * (a * a)

theorem quadEnergy_nonneg {k a : Rat} (hk : 0 ≤ k) :
    0 ≤ quadEnergy k a := by
  unfold quadEnergy
  exact mul_nonneg (mul_nonneg (by norm_num) hk)
    (mul_self_nonneg a)

theorem quadEnergy_pos {k a : Rat} (hk : 0 < k) (ha : a ≠ 0) :
    0 < quadEnergy k a := by
  unfold quadEnergy
  have hsq : 0 < a * a := mul_self_pos.mpr ha
  exact mul_pos (mul_pos (by norm_num) hk) hsq

theorem quadEnergy_eq_zero_iff {k a : Rat} (hk : 0 < k) :
    quadEnergy k a = 0 ↔ a = 0 := by
  unfold quadEnergy
  constructor
  · intro h
    have : a * a = 0 := by
      have hk' : (1 / 2 : Rat) * k ≠ 0 :=
        mul_ne_zero (by norm_num) (ne_of_gt hk)
      exact (mul_eq_zero.mp h).resolve_left hk'
    exact mul_self_eq_zero.mp this
  · intro h; rw [h]; ring

theorem quadEnergy_scale (k a t : Rat) :
    quadEnergy k (t * a) = (t * t) * quadEnergy k a := by
  unfold quadEnergy; ring

theorem quadEnergy_double_amplitude (k a : Rat) :
    quadEnergy k (2 * a) = 4 * quadEnergy k a := by
  rw [quadEnergy_scale]; ring

/-- Amplitude threshold: declared energy budget `E` bounds the
amplitude exactly, `quadEnergy k a ≤ E ↔ k * a^2 ≤ 2E`. -/
theorem quadEnergy_le_iff {k a E : Rat} :
    quadEnergy k a ≤ E ↔ k * (a * a) ≤ 2 * E := by
  unfold quadEnergy; constructor <;> intro h <;> linarith

theorem quadEnergy_two_mode_nonneg {k₁ k₂ a b : Rat}
    (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) :
    0 ≤ quadEnergy k₁ a + quadEnergy k₂ b :=
  add_nonneg (quadEnergy_nonneg h₁) (quadEnergy_nonneg h₂)

theorem quadEnergy_two_mode_eq_zero_iff {k₁ k₂ a b : Rat}
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    quadEnergy k₁ a + quadEnergy k₂ b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have p₁ := quadEnergy_nonneg (le_of_lt h₁) (a := a)
    have p₂ := quadEnergy_nonneg (le_of_lt h₂) (a := b)
    have e₁ : quadEnergy k₁ a = 0 := by linarith
    have e₂ : quadEnergy k₂ b = 0 := by linarith
    exact ⟨(quadEnergy_eq_zero_iff h₁).mp e₁,
      (quadEnergy_eq_zero_iff h₂).mp e₂⟩
  · rintro ⟨rfl, rfl⟩
    simp [quadEnergy]

end

end LeanPool.StringModes
