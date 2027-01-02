/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Veil.Layer
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Enamel
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Sound

/-! # Veil weights and veil shifts of registries -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Harp
open NSA Igneous Growth ScaleSeq Square

variable {E : EC.Env}

/-- Torsion mask multiplier. -/
@[internal] def veil (c : ℕˢ) (ρ : Registry E) : Line E := ★(Rack.veil c ρ)

/-- The internal form of `Rack.VeilShift`: `η` is a veil shift of `ρ` by `c`. -/
@[internal] def VeilShift (c : ℕˢ) (ρ η : Registry E) : Prop := ★(Rack.VeilShift c ρ η)

theorem veil_support {c} {ρ : Registry E} {a b}
    (h : play (veil c ρ) a b ≠ 0) :
    ∃ η, VeilShift c ρ η ∧ a = actorShift (iconst Tile η) b := by
  standardize with h; exact Rack.veil_support h

@[simp] theorem veil_zero (c) : veil c (0 : Registry E) = 1 := by
  standardize; funext p
  simp [Rack.veil]

theorem veil_size : (hcard Axis : ℝˢ) ≺ Q 550 := by
  have : (hcard Axis : ℝˢ) = hcard Row * (hcard Col : ℝˢ) := by
    standardize; rw [Nat.card_prod, Nat.cast_mul]
  have rn : 0 ≤ (hcard Row : ℝˢ) := by standardize; positivity
  have cn : 0 ≤ (hcard Col : ℝˢ) := by standardize; positivity
  trop [row_card_bound,col_card_bound]

theorem veil_shield (c : ℕˢ) (ρ : Registry E) :
    Shielded (powerN 600 1) 0 (veil c ρ) := by
  have t : (hcard Axis : ℝˢ) * (2*(depthN E : ℝˢ)^4) ≤ Q 600 := by trop only [veil_size]
  rw [← pow_one (Q 600), ← powerN_cast] at t
  standardize with t
  refine fun p => (Rack.veil_ward c ρ p).mono ?_ le_rfl
  exact_mod_cast t

theorem vivid_veil (c : ℕˢ) (ρ : Registry E) : Vivid (veil c ρ) :=
  let h := veil_shield c ρ
  ⟨h.billed.soft (by trop [powerN_cast 600 1]) (by trop),h.ringing⟩

theorem varnish_veil (c : ℕˢ) (ρ : Registry E) :
    Varnish E (play (veil c ρ)) :=
  let h := veil_shield c ρ
  ⟨h.billed.lacquer le_rfl (by trop [powerN_cast 600 1]),h.ringing.full,
    fun _ hp => (h.gleams hp.1).unitAt hp.1⟩

end Harp
end OAI.NumberTheory.RankCircuits
