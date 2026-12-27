/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StringModes.Spectrum
public import LeanPool.StringModes.Energy
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Oscillation stability thresholds

Declared model only. A declared oscillator with frequency-squared
`u` (the paper's `omega^2`) and state `(q, p)` has declared
energy `(p^2 + u q^2) / 2`. The exact threshold is proved both
ways: the energy is bounded below (by zero) for all states iff
`u >= 0`; if `u < 0` the energy is unbounded below, with an
explicit witness amplitude for every proposed bound. That sign
threshold is the declared-model content of "no tachyon": the
phononic and Bogoliubov frequency-squared values of `Basic` and
`Spectrum` are positive, so every declared mode sits on the
stable side, while the string comparison level-zero value
`s * (0 - 1)` sits on the unstable side. No dynamical stability
of any substrate is claimed; this is the quadratic-form
threshold for the declared oscillator.
-/

namespace LeanPool.StringModes

public section

/-- Declared oscillator energy `(p^2 + u q^2) / 2` with declared
frequency-squared `u`, displacement `q`, momentum `p`. -/
@[expose] def oscEnergy (u q p : Rat) : Rat :=
  (p * p + u * (q * q)) / 2

theorem oscEnergy_nonneg {u q p : Rat} (hu : 0 ≤ u) :
    0 ≤ oscEnergy u q p := by
  unfold oscEnergy
  have h1 : 0 ≤ p * p := mul_self_nonneg p
  have h2 : 0 ≤ u * (q * q) :=
    mul_nonneg hu (mul_self_nonneg q)
  linarith

theorem oscEnergy_eq_zero_iff {u q p : Rat} (hu : 0 < u) :
    oscEnergy u q p = 0 ↔ q = 0 ∧ p = 0 := by
  unfold oscEnergy
  constructor
  · intro h
    have h1 : 0 ≤ p * p := mul_self_nonneg p
    have h2 : 0 ≤ u * (q * q) :=
      mul_nonneg (le_of_lt hu) (mul_self_nonneg q)
    have ep : p * p = 0 := by linarith
    have eq : u * (q * q) = 0 := by linarith
    have hq : q * q = 0 :=
      (mul_eq_zero.mp eq).resolve_left (ne_of_gt hu)
    exact ⟨mul_self_eq_zero.mp hq, mul_self_eq_zero.mp ep⟩
  · rintro ⟨rfl, rfl⟩; ring

theorem oscEnergy_pos_of_ne {u q p : Rat} (hu : 0 < u)
    (h : q ≠ 0 ∨ p ≠ 0) : 0 < oscEnergy u q p := by
  have hnn := oscEnergy_nonneg (le_of_lt hu) (q := q) (p := p)
  rcases eq_or_lt_of_le hnn with he | hl
  · exfalso
    have hz := (oscEnergy_eq_zero_iff hu).mp he.symm
    rcases h with hq | hp
    · exact hq hz.1
    · exact hp hz.2
  · exact hl

/-- Unbounded below on the tachyonic side: if `u < 0`, then for
every proposed bound `B` there is a displacement whose declared
energy is below `B`, with an explicit witness. -/
theorem oscEnergy_unbounded_of_neg {u : Rat} (hu : u < 0)
    (B : Rat) : ∃ q : Rat, oscEnergy u q 0 < B := by
  refine ⟨(2 * |B| + 2) + (2 * |B| + 2) / (-u), ?_⟩
  have hu' : 0 < -u := by linarith
  have ht : (2 : Rat) ≤ 2 * |B| + 2 := by
    have := abs_nonneg B; linarith
  have hq1 : (1 : Rat)
      ≤ (2 * |B| + 2) + (2 * |B| + 2) / (-u) := by
    have hdiv : 0 ≤ (2 * |B| + 2) / (-u) :=
      div_nonneg (by linarith [ht]) (le_of_lt hu')
    linarith [ht, hdiv]
  have hq2 : 2 * |B| + 2
      ≤ (-u) * ((2 * |B| + 2) + (2 * |B| + 2) / (-u)) := by
    have hcancel : (-u) * ((2 * |B| + 2) / (-u))
        = 2 * |B| + 2 :=
      mul_div_cancel₀ _ (ne_of_gt hu')
    have hpos : 0 ≤ (-u) * (2 * |B| + 2) :=
      mul_nonneg (le_of_lt hu') (by linarith [ht])
    nlinarith [hcancel, hpos]
  have hprod : (2 * |B| + 2) * 1
      ≤ ((-u) * ((2 * |B| + 2) + (2 * |B| + 2) / (-u)))
        * ((2 * |B| + 2) + (2 * |B| + 2) / (-u)) :=
    mul_le_mul hq2 hq1 (by norm_num)
      (le_trans (by linarith [ht] : (0 : Rat) ≤ 2 * |B| + 2) hq2)
  have heq : ((-u) * ((2 * |B| + 2) + (2 * |B| + 2) / (-u)))
        * ((2 * |B| + 2) + (2 * |B| + 2) / (-u))
      = -(u * (((2 * |B| + 2) + (2 * |B| + 2) / (-u))
        * ((2 * |B| + 2) + (2 * |B| + 2) / (-u)))) := by ring
  unfold oscEnergy
  linarith [hprod, heq, le_abs_self B, neg_abs_le B, abs_nonneg B]

/-- Stability threshold, exact: declared oscillator energy is
nonnegative at every state iff frequency-squared is nonnegative.
The threshold is `u = 0`, with no gap and no extra hypothesis. -/
theorem oscEnergy_nonneg_all_iff {u : Rat} :
    (∀ q p : Rat, 0 ≤ oscEnergy u q p) ↔ 0 ≤ u := by
  constructor
  · intro h
    by_contra hu
    have hu : u < 0 := lt_of_not_ge hu
    obtain ⟨q, hq⟩ := oscEnergy_unbounded_of_neg hu 0
    have := h q 0
    linarith
  · intro hu q p
    exact oscEnergy_nonneg hu

theorem oscEnergy_bounded_below_iff {u : Rat} :
    (∃ B : Rat, ∀ q p : Rat, B ≤ oscEnergy u q p) ↔ 0 ≤ u := by
  constructor
  · rintro ⟨B, hB⟩
    by_contra hu
    have hu : u < 0 := lt_of_not_ge hu
    obtain ⟨q, hq⟩ := oscEnergy_unbounded_of_neg hu B
    have := hB q 0
    linarith
  · intro hu
    exact ⟨0, fun q p => oscEnergy_nonneg hu⟩

/-- Every declared phononic mode is on the stable side: its
frequency-squared is positive, so its oscillator energy is
nonnegative at every state and zero only at the rest state. -/
theorem phononic_mode_stable {w c L n : Rat} (hw : 0 < w)
    (hc : 0 < c) (hL : 0 < L) (hn : 0 < n) (q p : Rat) :
    0 ≤ oscEnergy
      (modeFreq w c L n * modeFreq w c L n) q p := by
  apply oscEnergy_nonneg
  exact le_of_lt (mul_pos (modeFreq_pos hw hc hL hn)
    (modeFreq_pos hw hc hL hn))

theorem bogoliubov_mode_stable {c d k : Rat} (hc : 0 < c)
    (hk : 0 < k) (q p : Rat) :
    0 ≤ oscEnergy (bogoliubovSq c d k) q p :=
  oscEnergy_nonneg (le_of_lt (bogoliubovSq_pos hc hk))

/-- The declared string comparison at level zero is on the
unstable side: its mass-squared is negative, so an oscillator
with that frequency-squared is unbounded below. This is the
exact quadratic-form sense in which the comparison spectrum
carries a tachyon and the declared wave spectrum does not. -/
theorem string_zero_level_unstable {s : Rat} (hs : 0 < s)
    (B : Rat) :
    ∃ q : Rat, oscEnergy (stringMassSq s 0) q 0 < B :=
  oscEnergy_unbounded_of_neg (stringMassSq_zero_level hs) B

/-- Amplitude bound from energy budget, stable side: if
`oscEnergy u q p ≤ E` with `u > 0`, then `u * q^2 ≤ 2E` and
`p^2 ≤ 2E`. Oscillation amplitude is capped by the budget;
there is no runaway at fixed energy. -/
theorem amplitude_bound_of_energy {u q p E : Rat} (hu : 0 < u)
    (h : oscEnergy u q p ≤ E) :
    u * (q * q) ≤ 2 * E ∧ p * p ≤ 2 * E := by
  unfold oscEnergy at h
  have h1 : 0 ≤ p * p := mul_self_nonneg p
  have h2 : 0 ≤ u * (q * q) :=
    mul_nonneg (le_of_lt hu) (mul_self_nonneg q)
  constructor <;> linarith

theorem energy_budget_nonneg {u q p E : Rat} (hu : 0 ≤ u)
    (h : oscEnergy u q p ≤ E) : 0 ≤ E :=
  le_trans (oscEnergy_nonneg hu) h

/-- Threshold crossing in mode number: declared Bogoliubov
frequency-squared is positive at every positive wavenumber, so
no mode crosses to the unstable side as `k` grows; the
crossover of `Spectrum` changes which term dominates, never
the sign. -/
theorem no_stability_crossing {c d k : Rat} (hc : 0 < c)
    (hk : 0 < k) : 0 < bogoliubovSq c d k :=
  bogoliubovSq_pos hc hk

theorem oscEnergy_scale_state (u q p t : Rat) :
    oscEnergy u (t * q) (t * p) = (t * t) * oscEnergy u q p := by
  unfold oscEnergy; ring

theorem oscEnergy_momentum_only (u p : Rat) :
    oscEnergy u 0 p = (p * p) / 2 := by
  unfold oscEnergy; ring

theorem oscEnergy_displacement_only (u q : Rat) :
    oscEnergy u q 0 = u * (q * q) / 2 := by
  unfold oscEnergy; ring

/-- Two declared modes with positive frequency-squared have
jointly nonnegative energy, zero only at joint rest. -/
theorem two_mode_energy_nonneg {u₁ u₂ q₁ p₁ q₂ p₂ : Rat}
    (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) :
    0 ≤ oscEnergy u₁ q₁ p₁ + oscEnergy u₂ q₂ p₂ :=
  add_nonneg (oscEnergy_nonneg h₁) (oscEnergy_nonneg h₂)

theorem two_mode_energy_eq_zero_iff {u₁ u₂ q₁ p₁ q₂ p₂ : Rat}
    (h₁ : 0 < u₁) (h₂ : 0 < u₂) :
    oscEnergy u₁ q₁ p₁ + oscEnergy u₂ q₂ p₂ = 0
      ↔ q₁ = 0 ∧ p₁ = 0 ∧ q₂ = 0 ∧ p₂ = 0 := by
  constructor
  · intro h
    have a₁ := oscEnergy_nonneg (le_of_lt h₁) (q := q₁) (p := p₁)
    have a₂ := oscEnergy_nonneg (le_of_lt h₂) (q := q₂) (p := p₂)
    have e₁ : oscEnergy u₁ q₁ p₁ = 0 := by linarith
    have e₂ : oscEnergy u₂ q₂ p₂ = 0 := by linarith
    have z₁ := (oscEnergy_eq_zero_iff h₁).mp e₁
    have z₂ := (oscEnergy_eq_zero_iff h₂).mp e₂
    exact ⟨z₁.1, z₁.2, z₂.1, z₂.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [oscEnergy]

end

end LeanPool.StringModes
