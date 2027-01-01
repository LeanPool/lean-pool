/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Wire

/-! # A simple padded encoding into any sufficiently long code -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open Finset

variable {n : ℕ} {α : Type} [Bus α] [Finite (Pin α)] (h : width α ≤ n)

open scoped Classical in
/-- Zero-pad the standard bit presentation of a bus. -/
def enc (_h : width α ≤ n) (a : α) : Bits n := fun i =>
  if hi : i.val < width α then send a ((Finite.equivFin (Pin α)).symm ⟨i.val, hi⟩)
  else false

open scoped Classical in
/-- Its partial inverse, rejecting non-codewords. -/
def dec (u : Bits n) : Option α :=
  let b : Pin α → Bool := fun q => u ((Finite.equivFin (Pin α) q).castLE h)
  let z := decode? α b
  if hz : z.isSome then
    if enc h (z.get hz) = u then z else none
  else none

open scoped Classical in
@[simp] theorem dec_enc (a : α) : dec h (enc h a) = some a := by
  have g : decode? α (fun q => enc h a ((Finite.equivFin (Pin α) q).castLE h)) =
      some a := (decode_eq ..).mpr <| by
        funext p
        let j := Finite.equivFin (Pin α) p
        have hp : (j.castLE h).val < width α := j.isLt
        unfold enc
        erw [dite_eq_left hp]
        change send a ((Finite.equivFin (Pin α)).symm j) = send a p
        exact congrArg (send a) (Equiv.symm_apply_apply _ _)
  simp [dec, g]

open scoped Classical in
theorem dec_eq {u : Bits n} {a : α} : dec h u = some a ↔ u = enc h a := by
  refine ⟨?_, fun e => e ▸ dec_enc ..⟩
  simp only [dec]; generalize decode? α _ = z
  cases z <;> simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, reduceCtorEq,
      IsEmpty.forall_iff, Option.isSome_some, Option.get_some, Option.ite_none_right_eq_some,
      Option.some.injEq, and_imp]
  rintro e rfl; exact e.symm

open scoped Classical in
theorem enc_injective : Function.Injective (enc h) :=
  fun _ _ e => Option.some.inj (by simpa using congrArg (dec h) e)

open scoped Classical in
@[wire_rule] theorem Gates.enc_zero : Gates (enc h) 0 := by
  unfold enc
  wire; oom

open scoped Classical in
@[wire_rule] theorem Gates.dec_bound [Ready α] :
    Gates (dec h) (2 ^ 24 * (1 + n)) := by
  unfold dec; wire; oom

open scoped Classical in
/-- Decoding lets us replace summation over a bus by summation over bit vectors. -/
theorem sum_dec {M : Type*} [AddCommMonoid M] [Fintype α] (f : Option α → M)
    (zero : f none = 0) :
    ∑ u, f (dec h u) = ∑ a, f (some a) := by
  symm
  apply Fintype.sum_of_injective _ (enc_injective h)
  · intro u hu
    cases e : dec h u with
    | none => exact zero
    | some a => exact False.elim (hu ⟨a, ((dec_eq h).mp e).symm⟩)
  · simp

end OAI.NumberTheory.HeckeWeil.Flats
