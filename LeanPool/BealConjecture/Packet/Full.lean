/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Packet
public import LeanPool.BealConjecture.ProbeCalculus.Tuples

/-! # Full in the Packet development -/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Packet
open NumberField Cone ProbeCalculus

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {K : Type} [Field K] {q : ℕ} {A : Type} [Fintype A]

theorem cost_tap_id (P : Packet K q A) {h : ℝ} (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => id) : Read L (fun _ => P.env)).cost =
      Asymptotic.const u
        (2 * h * P.angle.ω * ∑ a, Real.log (Fintype.card (P.leaf a).α)) := by
  simp only [env, Read.cost_tap_id_pi,
    Read.cost_tap_id_atom_up hh, Angle.mass_side, Nat.card_eq_fintype_card]
  simp only [← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, Asymptotic.const_inj]
  ring

end OAI.NumberTheory.Beal.Packet
