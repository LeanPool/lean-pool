/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Cone.Specifications
import LeanPool.BealConjecture.Cone.Entropy
import LeanPool.BealConjecture.Cone.Shear
import LeanPool.BealConjecture.Cone.Slide

/-! # Cone inequalities for the spectral estimate -/

namespace OAI.NumberTheory.Beal.Cone

/-- Laws of cone prices. -/
public instance costs : Costs where
  ord_eq := Proof.ord_eq
  total_ne_zero := Proof.total_ne_zero
  ord_shift := Proof.ord_shift
  ord_prod := Proof.ord_prod
  ord_pi := Proof.ord_pi
  ord_equiv := Proof.ord_equiv
  ord_mono := Proof.ord_mono
  tendsto_cost := Proof.tendsto_cost
  cost_le_stage R hb r _ := Proof.cost_le_stage R hb r
  cost_shift := Proof.cost_shift
  drift L _ _ _ R := Proof.drift L R
  drift_mix := Proof.drift_mix
  cost_tap_zero L _ _ _ A := Proof.cost_tap_zero L A
  cost_iso := Proof.cost_iso
  cost_prod := Proof.cost_prod
  cost_pi := Proof.cost_pi
  cost_atom := Proof.cost_atom
  cost_taps_le := Proof.cost_taps_le
  cost_taps_eq := Proof.cost_taps_eq
  free_low := Proof.free_low
  cost_slide := Proof.cost_slide
  ord_slide h ht _ _ _ := Proof.slide_ord h ht
  wire hg v hv s hs _ _ hne := Proof.wire hg v hv s hs hne
  leg_discount := Proof.leg_discount
  ord_diag_le M f g d hf hg hd h _ _ hne := Proof.ord_diag_le M f g d hf hg hd h hne
  cost_ge_ord := Proof.cost_ge_ord
  ord_batch_le := Proof.ord_batch_le
  concentration := Proof.concentration

end OAI.NumberTheory.Beal.Cone
