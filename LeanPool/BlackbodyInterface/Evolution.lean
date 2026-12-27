/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BlackbodyInterface.Basic

/-! # Blackbody interface: temperature ramp

Sharp temperature ramps by one declared increment
per step. Effective temperature, flux, and peak
have exact closed forms at every step, flux rises
and peak falls along the ramp. Under positive ramp start and increment,
positive coefficients and scale, and nonnegative width, each flux target
is exceeded at a finite step and each positive peak target is undercut at
a finite step. The accumulated effective temperature
has an exact quadratic closed form, and the
accumulated cross-readout invariant is exactly
step count times the invariant, with no drift.

Candidate model only. Claims only what Lean proves.
No added numbers: ramp start and increment are
declared inputs. Greg D. Partin's C19 foundation
is credited distinctly in the card and
formalization; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo
DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct
from this Apache-2.0 source.
-/

namespace LeanPool.BlackbodyInterface

public section

theorem ramp_zero (T0 h : Rat) : ramp T0 h 0 = T0 := by
  unfold ramp; grind

theorem ramp_succ (T0 h : Rat) (n : Nat) :
    ramp T0 h (n + 1) = ramp T0 h n + h := by
  unfold ramp
  have hc : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [hc]; grind

theorem ramp_closed (T0 h : Rat) (n : Nat) :
    ramp T0 h n = T0 + n * h := rfl

theorem ramp_strict_mono {T0 h : Rat} (hh : 0 < h)
    (n : Nat) : ramp T0 h n < ramp T0 h (n + 1) := by
  rw [ramp_succ]; grind

theorem nat_cast_le {m n : Nat} (hmn : m ≤ n) :
    (m : Rat) ≤ n := by
  by_cases he : m = n
  · rw [he]; grind
  · have hlt : m < n := by omega
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : m = k
      · rw [hk]
        have hc : (((k + 1 : Nat)) : Rat)
            = (k : Rat) + 1 := by simp
        rw [hc]; grind
      · have h2 := ih (by omega)
        have hc : (((k + 1 : Nat)) : Rat)
            = (k : Rat) + 1 := by simp
        rw [hc]; grind

theorem ramp_mono_step {T0 h : Rat} (hh : 0 < h)
    {m n : Nat} (hmn : m ≤ n) :
    ramp T0 h m ≤ ramp T0 h n := by
  unfold ramp
  have h1 : (m : Rat) ≤ n := nat_cast_le hmn
  have h2 : (m : Rat) * h ≤ n * h :=
    Rat.mul_le_mul_of_nonneg_right h1 (by grind)
  grind

theorem ramp_crosses {T0 h Y : Rat} (hh : 0 < h) :
    ∃ n : Nat, Y < ramp T0 h n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((Y - T0) / h)
  refine ⟨n, ?_⟩
  unfold ramp
  rw [div_lt_iff_of_pos hh] at hn
  grind

theorem ramp_stays_past {T0 h Y : Rat} (hh : 0 < h)
    {n : Nat} (h1 : Y < ramp T0 h n) (m : Nat) :
    Y < ramp T0 h (n + m) := by
  have hle : ramp T0 h n ≤ ramp T0 h (n + m) :=
    ramp_mono_step hh (show n ≤ n + m by omega)
  grind

theorem ramp_pos {T0 h : Rat} (hT0 : 0 < T0)
    (hh : 0 ≤ h) (n : Nat) : 0 < ramp T0 h n := by
  unfold ramp
  have h1 : (0:Rat) ≤ n * h :=
    Rat.mul_nonneg (nat_cast_nonneg n) hh
  grind

theorem effTemp_ramp {T0 h H sigma : Rat} (n : Nat) :
    effTemp (ramp T0 h n) H sigma
      = soften H sigma * (T0 + n * h) := by
  unfold effTemp ramp; grind

theorem flux_ramp {a T0 h H sigma : Rat} (n : Nat) :
    flux a (ramp T0 h n) H sigma
      = a * quartic (soften H sigma * (T0 + n * h)) := by
  unfold flux
  rw [effTemp_ramp]

theorem peak_ramp {b T0 h H sigma : Rat} (n : Nat) :
    peak b (ramp T0 h n) H sigma
      = b / (soften H sigma * (T0 + n * h)) := by
  unfold peak
  rw [effTemp_ramp]

theorem flux_ramp_mono {a T0 h H sigma : Rat}
    (ha : 0 < a) (hT0 : 0 < T0) (hh : 0 < h)
    (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) :
    flux a (ramp T0 h n) H sigma
      < flux a (ramp T0 h (n + 1)) H sigma :=
  flux_mono_temp ha (ramp_pos hT0 (by grind) n)
    (ramp_strict_mono hh n) hH hs

theorem peak_ramp_antitone {b T0 h H sigma : Rat}
    (hb : 0 < b) (hT0 : 0 < T0) (hh : 0 < h)
    (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) :
    peak b (ramp T0 h (n + 1)) H sigma
      < peak b (ramp T0 h n) H sigma :=
  peak_antitone_temp hb (ramp_pos hT0 (by grind) n)
    (ramp_strict_mono hh n) hH hs

theorem effTemp_eventually_gt {T0 h H sigma Y : Rat}
    (hh : 0 < h) (hH : 0 < H) (hs : 0 ≤ sigma) :
    ∃ n : Nat, Y < effTemp (ramp T0 h n) H sigma := by
  obtain ⟨n, hn⟩ := ramp_crosses (T0 := T0) hh
    (Y := Y / soften H sigma)
  refine ⟨n, ?_⟩
  unfold effTemp
  rw [div_lt_iff_of_pos (soften_pos hH hs)] at hn
  grind

theorem effTemp_ramp_mono_le {T0 h H sigma : Rat}
    (hh : 0 < h) (hH : 0 < H) (hs : 0 ≤ sigma)
    {m n : Nat} (hmn : m ≤ n) :
    effTemp (ramp T0 h m) H sigma
      ≤ effTemp (ramp T0 h n) H sigma := by
  unfold effTemp
  have h1 := ramp_mono_step (T0 := T0) hh hmn
  have h2 := Rat.mul_le_mul_of_nonneg_right h1
    (by have := soften_pos hH hs; grind :
      (0:Rat) ≤ soften H sigma)
  exact h2

theorem flux_eventually_gt {a T0 h H sigma Y : Rat}
    (ha : 0 < a) (hh : 0 < h) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    ∃ n : Nat, Y < flux a (ramp T0 h n) H sigma := by
  obtain ⟨n1, hn1⟩ := effTemp_eventually_gt (T0 := T0) hh hH hs
    (Y := 1)
  obtain ⟨n2, hn2⟩ := effTemp_eventually_gt (T0 := T0) hh hH hs
    (Y := Y / a + 1)
  refine ⟨max n1 n2, ?_⟩
  have hgt1 : 1 < effTemp (ramp T0 h (max n1 n2))
      H sigma := by
    have hle := effTemp_ramp_mono_le (T0 := T0) hh hH hs
      (show n1 ≤ max n1 n2 by omega)
    grind
  have hgt2 : Y / a + 1
      < effTemp (ramp T0 h (max n1 n2)) H sigma := by
    have hle := effTemp_ramp_mono_le (T0 := T0) hh hH hs
      (show n2 ≤ max n1 n2 by omega)
    grind
  have hq := quartic_gt_self hgt1
  unfold flux
  have h2 : a * (Y / a + 1)
      < a * quartic (effTemp (ramp T0 h (max n1 n2))
          H sigma) := by
    have h3 : Y / a + 1
        < quartic (effTemp (ramp T0 h (max n1 n2))
            H sigma) := by
      grind
    exact Rat.mul_lt_mul_of_pos_left h3 ha
  have heq : a * (Y / a + 1) = Y + a := by
    have hne : a ≠ 0 := by grind
    grind
  grind

theorem peak_eventually_lt {b T0 h H sigma Y : Rat}
    (hb : 0 < b) (hh : 0 < h) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hY : 0 < Y) :
    ∃ n : Nat, peak b (ramp T0 h n) H sigma < Y := by
  obtain ⟨n, hn⟩ := effTemp_eventually_gt (T0 := T0) hh hH hs
    (Y := b / Y)
  refine ⟨n, ?_⟩
  have heff : 0 < effTemp (ramp T0 h n) H sigma := by
    have hpos : 0 < b / Y :=
      div_pos_of_pos_of_pos hb hY
    grind
  have hT : 0 < ramp T0 h n := by
    unfold effTemp at heff
    by_cases hc : 0 < ramp T0 h n
    · exact hc
    · have hle : ramp T0 h n ≤ 0 := by grind
      have h1 := soften_pos hH hs
      have h3 : ramp T0 h n * soften H sigma ≤ 0 := by
        have h4 := Rat.mul_le_mul_of_nonneg_right hle
          (by grind : (0:Rat) ≤ soften H sigma)
        grind
      exact absurd heff (by grind)
  exact (peak_lt_iff hb hT hH hs hY).mpr hn

theorem effTempSum_zero (T0 h H sigma : Rat) :
    effTempSum T0 h H sigma 0 = 0 := rfl

theorem effTempSum_succ (T0 h H sigma : Rat) (n : Nat) :
    effTempSum T0 h H sigma (n + 1)
      = effTempSum T0 h H sigma n
        + effTemp (ramp T0 h n) H sigma := rfl

theorem effTempSum_closed (T0 h H sigma : Rat)
    (n : Nat) :
    effTempSum T0 h H sigma n
      = soften H sigma
        * (n * T0 + h * (n * (n - 1) / 2)) := by
  induction n with
  | zero => simp only [effTempSum]; grind
  | succ k ih =>
    rw [effTempSum_succ, ih, effTemp_ramp]
    have hc : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [hc]
    grind

theorem invariantSum_zero (a b T0 h H sigma : Rat) :
    invariantSum a b T0 h H sigma 0 = 0 := rfl

theorem invariantSum_succ (a b T0 h H sigma : Rat)
    (n : Nat) :
    invariantSum a b T0 h H sigma (n + 1)
      = invariantSum a b T0 h H sigma n
        + flux a (ramp T0 h n) H sigma
          * quartic (peak b (ramp T0 h n) H sigma) :=
  rfl

theorem invariantSum_closed {a b T0 h H sigma : Rat}
    (hT0 : 0 < T0) (hh : 0 ≤ h) (hH : 0 < H)
    (hs : 0 ≤ sigma) (n : Nat) :
    invariantSum a b T0 h H sigma n
      = n * (a * quartic b) := by
  induction n with
  | zero => simp only [invariantSum]; grind
  | succ k ih =>
    rw [invariantSum_succ, ih,
      cross_invariant (ramp_pos hT0 hh k) hH hs]
    have hc : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [hc]; grind

theorem fluxSum_zero (a T0 h H sigma : Rat) :
    fluxSum a T0 h H sigma 0 = 0 := rfl

theorem fluxSum_succ (a T0 h H sigma : Rat) (n : Nat) :
    fluxSum a T0 h H sigma (n + 1)
      = fluxSum a T0 h H sigma n
        + flux a (ramp T0 h n) H sigma := rfl

theorem fluxSum_nonneg {a T0 h H sigma : Rat}
    (ha : 0 < a) (hT0 : 0 < T0) (hh : 0 ≤ h)
    (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) :
    0 ≤ fluxSum a T0 h H sigma n := by
  induction n with
  | zero => simp only [fluxSum]; grind
  | succ k ih =>
    rw [fluxSum_succ]
    have h1 := flux_pos ha (ramp_pos hT0 hh k) hH hs
    grind

theorem fluxSum_mono {a T0 h H sigma : Rat}
    (ha : 0 < a) (hT0 : 0 < T0) (hh : 0 ≤ h)
    (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) :
    fluxSum a T0 h H sigma n
      ≤ fluxSum a T0 h H sigma (n + 1) := by
  rw [fluxSum_succ]
  have h1 := flux_pos ha (ramp_pos hT0 hh n) hH hs
  grind

/-! ## Mains: Evolution -/

/-- Main: evolution_closed_form. -/
theorem evolution_closed_form
    {a b T0 h H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT0 : 0 < T0)
    (hh : 0 < h) (hH : 0 < H) (hs : 0 ≤ sigma)
    (n : Nat) :
    effTemp (ramp T0 h n) H sigma
        = soften H sigma * (T0 + n * h)
      ∧ flux a (ramp T0 h n) H sigma
        = a * quartic (soften H sigma * (T0 + n * h))
      ∧ peak b (ramp T0 h n) H sigma
        = b / (soften H sigma * (T0 + n * h))
      ∧ flux a (ramp T0 h n) H sigma
        < flux a (ramp T0 h (n + 1)) H sigma
      ∧ peak b (ramp T0 h (n + 1)) H sigma
        < peak b (ramp T0 h n) H sigma
      ∧ (∀ Y : Rat, ∃ m : Nat,
          Y < flux a (ramp T0 h m) H sigma)
      ∧ (∀ Y : Rat, 0 < Y → ∃ m : Nat,
          peak b (ramp T0 h m) H sigma < Y) := by
  exact ⟨effTemp_ramp n, flux_ramp n, peak_ramp n,
    flux_ramp_mono ha hT0 hh hH hs n,
    peak_ramp_antitone hb hT0 hh hH hs n,
    fun Y => flux_eventually_gt ha hh hH hs,
    fun Y hY => peak_eventually_lt hb hh hH hs hY⟩

/-- Main: deviation_accumulation. -/
theorem deviation_accumulation
    {a b T0 h H sigma : Rat}
    (ha : 0 < a) (hT0 : 0 < T0) (hh : 0 ≤ h)
    (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) :
    effTempSum T0 h H sigma n
        = soften H sigma
          * (n * T0 + h * (n * (n - 1) / 2))
      ∧ invariantSum a b T0 h H sigma n
        = n * (a * quartic b)
      ∧ 0 ≤ fluxSum a T0 h H sigma n
      ∧ fluxSum a T0 h H sigma n
        ≤ fluxSum a T0 h H sigma (n + 1) := by
  exact ⟨effTempSum_closed T0 h H sigma n,
    invariantSum_closed hT0 hh hH hs n,
    fluxSum_nonneg ha hT0 hh hH hs n,
    fluxSum_mono ha hT0 hh hH hs n⟩
