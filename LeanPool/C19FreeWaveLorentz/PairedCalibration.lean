/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FreeWaveLorentz.CenteredSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Two-branch calibration with a common rest clock

The input consists of four centered phase readings and one rest phase.
Both branches use the same two spatial symbols X and Y. No equality between
observables is assumed. The error floor allows two arbitrary rest offsets
and an arbitrary common dispersion function evaluated at the two momenta.
-/

@[expose] public section

namespace LeanLorentz

noncomputable section

/-- Five phases from the same centered update. The first two belong to the
zero-gap branch, the next two to the branch of squared mass M. -/
structure PairedPhases (dt M X Y : ℝ) where
  /-- Light at the first momentum. -/
  a : ℝ
  /-- Light at the second momentum. -/
  b : ℝ
  /-- Matter at the first momentum. -/
  u : ℝ
  /-- Matter at the second momentum. -/
  v : ℝ
  /-- Matter at rest. -/
  clock : ℝ
  light₁ : LowCentered dt X a
  light₂ : LowCentered dt Y b
  matter₁ : LowCentered dt (M + X) u
  matter₂ : LowCentered dt (M + Y) v
  rest : LowCentered dt M clock

namespace PairedPhases

variable {dt M X Y : ℝ}

/-- Existence in the common low band follows from the phase law alone. -/
theorem exists_of_band (hd : 0 < dt) (ht : dt ≤ 1 / 40)
    (hm : 0 ≤ M) (hx : 0 ≤ X) (hxy : X ≤ Y) (hy : M + Y ≤ 364) :
    Nonempty (PairedPhases dt M X Y) := by
  have ex (N : ℝ) (h : 0 ≤ N) (h' : N ≤ 364) :=
    (lowCentered_exists_unique dt N hd ht h h').exists
  obtain ⟨a, ha⟩ := ex X hx (by linarith)
  obtain ⟨b, hb⟩ := ex Y (by linarith) (by linarith)
  obtain ⟨u, hu⟩ := ex (M + X) (by linarith) (by linarith)
  obtain ⟨v, hv⟩ := ex (M + Y) (by linarith) hy
  obtain ⟨c, hc⟩ := ex M hm (by linarith)
  exact ⟨⟨a, b, u, v, c, ha, hb, hu, hv, hc⟩⟩

variable (p : PairedPhases dt M X Y)

/-- Squared optical frequency difference in rest-clock units. -/
def lightGap := phaseGap p.a p.b p.clock

/-- Squared matter frequency difference in the same units. -/
def matterGap := phaseGap p.u p.v p.clock

/-- The symbol difference expressed in units of the measured clock. -/
def nativeGap := dt ^ 2 * (Y - X) / p.clock ^ 2

theorem clock_pos (hd : 0 < dt) (hm : 0 < M) : 0 < p.clock := by
  have h := p.rest.square_bounds.1
  nlinarith only [p.rest.1.1, h, mul_pos (sq_pos_of_pos hd) hm]

theorem nativeGap_pos (hd : 0 < dt) (hm : 0 < M) (hxy : X < Y) :
    0 < p.nativeGap :=
  div_pos (mul_pos (sq_pos_of_pos hd) (sub_pos.mpr hxy)) (sq_pos_of_pos (p.clock_pos hd hm))

theorem ordered_gaps (hd : 0 < dt) (hx : 0 ≤ X) (hxy : X < Y) (hy : Y < M / 12) :
    0 < p.nativeGap ∧ p.nativeGap ≤ p.lightGap ∧ p.lightGap < p.matterGap ∧
    p.matterGap ≤ (1 + dt ^ 2 * (M + Y)) * p.nativeGap := by
  have hm : 0 < M := by linarith
  have hg := p.nativeGap_pos hd hm hxy
  have h := (centered_mass_excess dt M X Y p.a p.b p.u p.v p.clock hx hxy.le hm.le
    p.light₁ p.light₂ p.matter₁ p.matter₂).1
  have hl := (p.light₁.difference p.light₂ hx hxy.le).1
  have hh := (p.matter₁.difference p.matter₂ (add_nonneg hm.le hx)
    (add_le_add_right hxy.le M)).2
  refine ⟨hg, ?_, ?_, ?_⟩
  · unfold nativeGap lightGap phaseGap
    rw [div_pow, div_pow, ← sub_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg p.clock)
    have he := mul_nonneg (mul_nonneg (sq_nonneg dt) hx)
      (mul_nonneg (sq_nonneg dt) (sub_nonneg.mpr hxy.le))
    linarith only [hl, he]
  · exact sub_pos.mp ((mul_pos (mul_pos (sub_pos.mpr hy) (sq_pos_of_pos hd)) hg).trans_le h)
  · unfold matterGap phaseGap nativeGap
    rw [div_pow, div_pow, ← sub_div, ← mul_div_assoc]
    rw [show M + Y - (M + X) = Y - X by ring] at hh
    exact div_le_div_of_nonneg_right hh (sq_nonneg p.clock)

/-- Simultaneous calibration permits a separate zero point on each branch
and arbitrary values of the common spatial law at each of the two momenta. -/
def Fits (L R f g ε : ℝ) : Prop :=
  |(p.a / p.clock) ^ 2 - (L + f)| ≤ ε ∧
  |(p.b / p.clock) ^ 2 - (L + g)| ≤ ε ∧
  |(p.u / p.clock) ^ 2 - (R + f)| ≤ ε ∧
  |(p.v / p.clock) ^ 2 - (R + g)| ≤ ε

/-- Exact minimax error on the four readings. The lower bound comes from
the alternating sum. A centered fit attains it with alternating residuals. -/
theorem common_calibration_iff (ε : ℝ) :
    (∃ L R f g, p.Fits L R f g ε) ↔ |p.matterGap - p.lightGap| ≤ 4 * ε := by
  unfold Fits matterGap lightGap phaseGap
  simp only [abs_le]
  constructor
  · rintro ⟨L, R, f, g, h₁, h₂, h₃, h₄⟩
    constructor <;> linarith
  · intro h
    let A := (p.a / p.clock) ^ 2
    let B := (p.b / p.clock) ^ 2
    let U := (p.u / p.clock) ^ 2
    let V := (p.v / p.clock) ^ 2
    let d := (V - U - (B - A)) / 4
    refine ⟨A - d, U + d, 0, B - A + 2 * d, ?_⟩
    dsimp only [d, V, U, B, A]
    repeat' first | constructor | linarith only [h.1, h.2]

/-- The least possible common error has explicit finite-step lower and upper
bounds relative to the native gap. These hold for every calibration, even
when the spatial law can be chosen after observing the two branches. -/
theorem common_calibration_floor (hd : 0 < dt) (hx : 0 ≤ X)
    (hxy : X < Y) (hy : Y < M / 12) :
    let ε := (p.matterGap - p.lightGap) / 4
    0 < ε ∧ (M / 12 - Y) * dt ^ 2 * p.nativeGap / 4 ≤ ε ∧
      ε ≤ (M + Y) * dt ^ 2 * p.nativeGap / 4 ∧
      ∀ e, (∃ L R f g, p.Fits L R f g e) ↔ ε ≤ e := by
  have ho := (p.ordered_gaps hd hx hxy hy).2.2.1
  have h := centered_mass_excess dt M X Y p.a p.b p.u p.v p.clock hx hxy.le (by linarith)
    p.light₁ p.light₂ p.matter₁ p.matter₂
  refine ⟨div_pos (sub_pos.mpr ho) (by norm_num), ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right h.1 (by norm_num)
  · exact div_le_div_of_nonneg_right h.2 (by norm_num)
  · intro e
    rw [p.common_calibration_iff, abs_of_pos (sub_pos.mpr ho)]
    constructor <;> intro hh <;> linarith

end PairedPhases

end

end LeanLorentz
