/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CoupledInterfaceIdentification.Basic

/-!
# Coupled dynamics: equilibrium is forced, carrier
# and velocity decompose the fluxes

Candidate model only. The equilibrium width is not
declared: it is the unique fixed point of the width
dynamics. The carrier and velocity are not declared
speeds: together they exactly decompose the opposing
fluxes of the same state, and the interface speed is
strictly below the carrier whenever both fluxes are
positive.
-/

namespace LeanPool.CoupledInterfaceIdentification

public section

/-- Main: equilibrium characterization. The dynamics
step fixes the width exactly at spreading over
compression, that width is a fixed point, and one
step multiplies the deviation from equilibrium by
exactly `1 - comp`. -/
theorem equilibrium_characterization :
    ∀ {S : State}, Valid S →
      (Equilibrium S ↔ S.width = eqWidth S)
        ∧ (step { S with width := eqWidth S }).width
            = eqWidth S
        ∧ (step S).width - eqWidth S
            = (1 - S.comp) * (S.width - eqWidth S) := by
  intro S hS
  obtain ⟨-, -, -, -, hc, -, -, -⟩ := hS
  have hc0 : S.comp ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩
  · unfold Equilibrium eqWidth
    rw [step_width]
    constructor <;> intro h <;> grind
  · rw [step_width]
    unfold eqWidth
    grind
  · rw [step_width]
    unfold eqWidth
    grind

/-- Dynamics carries every parameter except width. -/
theorem iter_params (S : State) (n : Nat) :
    (iter S n).p = S.p ∧ (iter S n).q = S.q ∧
      (iter S n).f = S.f ∧ (iter S n).g = S.g ∧
      (iter S n).comp = S.comp ∧
      (iter S n).spread = S.spread ∧
      (iter S n).col = S.col := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem carrier_iter (S : State) (n : Nat) :
    carrier (iter S n) = carrier S := by
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := iter_params S n
  unfold carrier
  rw [h1, h2, h3, h4]

/-- Iterated width deviation closed form: after `n`
steps the deviation from equilibrium is the initial
deviation times `(1 - comp) ^ n`, exactly. -/
theorem iter_width_deviation (S : State)
    (hc : S.comp ≠ 0) (n : Nat) :
    (iter S n).width - eqWidth S
      = powR (1 - S.comp) n * (S.width - eqWidth S) := by
  induction n with
  | zero => simp [iter, powR]
  | succ k ih =>
    obtain ⟨-, -, -, -, hcomp, hspread, -⟩ :=
      iter_params S k
    show (step (iter S k)).width - eqWidth S = _
    rw [step_width, hcomp, hspread]
    unfold eqWidth at ih ⊢
    rw [powR_succ]
    grind

/-- Main: transient closed form with readout drift.
At every step the width deviation is exact, so the
phase channel drifts from its equilibrium prediction
by exactly the frequency over carrier times the
decaying deviation. No step is exempt from the
coupled relations. -/
theorem transient_closed_form :
    ∀ {S : State}, Valid S → ∀ (n : Nat) (w : Rat),
      (iter S n).width - eqWidth S
          = powR (1 - S.comp) n
            * (S.width - eqWidth S)
        ∧ phase (iter S n) w
            - w * (eqWidth S / carrier S)
          = (w / carrier S)
            * (powR (1 - S.comp) n
              * (S.width - eqWidth S)) := by
  intro S hS n w
  have hc : 0 < S.comp := hS.2.2.2.2.1
  have hcarr : carrier (iter S n) = carrier S :=
    carrier_iter S n
  refine ⟨iter_width_deviation S (by grind) n, ?_⟩
  unfold phase tau
  rw [hcarr]
  have hdev := iter_width_deviation S (by grind) n
  have hcar0 : carrier S ≠ 0 := by
    have := carrier_pos hS; grind
  grind

/-- Main: carrier and velocity decompose the fluxes.
Carrier times total density is total flux, velocity
times total density is flux difference, the fluxes
are recovered exactly from carrier and velocity, the
interface is still exactly when fluxes balance, and
interface speed is strictly below carrier speed
whenever both opposing fluxes are positive. -/
theorem carrier_velocity_decomposition :
    ∀ {S : State}, Valid S →
      carrier S * (S.p + S.q) = S.f + S.g
        ∧ velocity S * (S.p + S.q) = S.f - S.g
        ∧ (carrier S + velocity S) * (S.p + S.q)
            = 2 * S.f
        ∧ (carrier S - velocity S) * (S.p + S.q)
            = 2 * S.g
        ∧ (velocity S = 0 ↔ S.f = S.g)
        ∧ absR (velocity S) < carrier S := by
  intro S hS
  have hcar : 0 < carrier S := carrier_pos hS
  obtain ⟨hp, hq, hf, hg, -, -, -, -⟩ := hS
  have hsum : (0 : Rat) < S.p + S.q := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold carrier; grind
  · unfold velocity; grind
  · unfold carrier velocity; grind
  · unfold carrier velocity; grind
  · unfold velocity
    constructor <;> intro h <;> grind
  · unfold velocity carrier
    by_cases hfg : 0 ≤ S.f - S.g
    · rw [absR_of_nonneg
          (div_nonneg_of_nonneg_of_pos hfg hsum),
        Rat.div_lt_iff hsum]
      have e : (S.f + S.g) / (S.p + S.q) * (S.p + S.q)
          = S.f + S.g := by grind
      rw [e]; grind
    · have hle : (S.f - S.g) / (S.p + S.q) ≤ 0 := by
        have h := div_nonneg_of_nonneg_of_pos
          (show (0 : Rat) ≤ S.g - S.f by grind) hsum
        have e : (S.g - S.f) / (S.p + S.q)
            = -((S.f - S.g) / (S.p + S.q)) := by
          rw [Rat.div_def, Rat.div_def]; grind
        grind
      rw [absR_of_nonpos hle]
      have e : -((S.f - S.g) / (S.p + S.q))
          = (S.g - S.f) / (S.p + S.q) := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [e, Rat.div_lt_iff hsum]
      have e2 : (S.f + S.g) / (S.p + S.q) * (S.p + S.q)
          = S.f + S.g := by grind
      rw [e2]; grind

/-- Sharp reflection bounds from the same densities:
strictly inside `(-1, 1)`, sign exactly density
ordering, zero exactly at matched densities. -/
theorem sharp_bounds :
    ∀ {S : State}, Valid S →
    -1 < sharp S ∧ sharp S < 1
      ∧ (0 < sharp S ↔ S.p < S.q)
      ∧ (sharp S = 0 ↔ S.p = S.q) := by
  intro S hS
  obtain ⟨hp, hq, -, -, -, -, -, -⟩ := hS
  have hsum : (0 : Rat) < S.q + S.p := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sharp
    rw [Rat.lt_div_iff hsum]; grind
  · unfold sharp
    rw [Rat.div_lt_iff hsum]; grind
  · unfold sharp
    rw [Rat.lt_div_iff hsum]; grind
  · unfold sharp
    constructor <;> intro h <;> grind

end

end LeanPool.CoupledInterfaceIdentification
