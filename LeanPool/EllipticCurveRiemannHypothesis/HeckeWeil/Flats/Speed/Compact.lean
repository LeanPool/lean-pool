/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.RadixSpec

/-!
# Color pairing and compaction
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

open scoped Classical in
/-- Count a mask. -/
def pop {I : Type} (p : I → Prop) := Nat.card {i // p i}

variable {I C α : Type} [Finite I]

open scoped Classical in
@[oom_hint] lemma pop_le (p : I → Prop) : pop p ≤ Nat.card I :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

open scoped Classical in
lemma pop_eq {I : Type} [Fintype I] (p : I → Prop) :
    pop p = ∑ i, if p i then 1 else 0 := by
  rw [pop, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

open scoped Classical in
lemma pop_fin (n k : ℕ) (le : k ≤ n) : pop (fun i : Fin n => i.val < k) = k := by
  let e : {i : Fin n // i.val < k} ≃ Fin k :=
    ⟨fun i => ⟨_, i.property⟩, fun i => ⟨⟨i, by omega⟩, i.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  rw [pop, Nat.card_congr e, Nat.card_fin]

open scoped Classical in
@[wire_rule] lemma pop_gates :
    Gates (@pop I) (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
  let := Fintype.ofFinite I
  rw [funext pop_eq]
  wire
  oom

variable [Bus α] [Finite (Pin α)]

open scoped Classical in
lemma prop_size : Nat.card Prop = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prop]

end OAI.NumberTheory.HeckeWeil.Flats.Speed
