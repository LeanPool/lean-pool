/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Sign

/-!
# Signed contractions with permutation tags

Cost specification.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical in
/-- Guess-and-check sign sum, with bounds on guesses and deterministic gates. -/
def Checks {α : Type} [Bus α] (f : α → ℚ) (g k : ℕ) : Prop :=
  ∃ b ≤ g, ∃ s : α × Bits b → SignType, Gates s k ∧
    ∀ x, f x = ∑ u, (s (x, u) : ℚ)

open scoped Classical in
/-- Assignment to pins of a Tag call. -/
@[ext] structure Call (n w : ℕ) where
  /-- The assignment of a destination pin to each source pin of the call. -/
  dst : Fin n → Fin n
  /-- The word of `w` bits assigned to each source pin. -/
  src : Fin n → Bits w
  /-- The word of `w` bits assigned to each target pin. -/
  tgt : Fin n → Bits w

variable {n w : ℕ}

derive_bus Call n w

namespace Call

open scoped Classical in
instance : Fintype (Call n w) := .ofFinite _

open scoped Classical in
/-- The proposition that the call `c` is valid: `c.dst` is a bijection and `c.tgt (c.dst i) = c.src
i` for all `i`. -/
def Valid (c : Call n w) : Prop :=
  Function.Bijective c.dst ∧ ∀ i, c.tgt (c.dst i) = c.src i

open scoped Classical in
/-- The value `1` if the call `c` is valid and `0` otherwise. -/
def eval (c : Call n w) : ℚ := if c.Valid then 1 else 0

open scoped Classical in
/-- The idle call, with identity destination map and all tags false. -/
def idle (n w : ℕ) : Call n w := ⟨id, fun _ _ => false, fun _ _ => false⟩

open scoped Classical in
instance : Inhabited (Call n w) := ⟨idle ..⟩

open scoped Classical in
@[simp] theorem valid_idle : (idle n w).Valid :=
  ⟨Function.bijective_id, fun _ => rfl⟩

open scoped Classical in
@[simp] theorem eval_idle : (idle n w).eval = 1 := ite_eq_left valid_idle

end Call

open scoped Classical in
/-- Cut open a number of Tag calls and present the rest by guess-and-check.
Call pins are not counted among guesses. -/
def Tagged {α : Type} [Bus α] (f : α → ℚ) (n w count g k : ℕ) : Prop :=
  ∃ t ≤ count, ∃ F : α × (Fin t → Call n w) → ℚ, Checks F g k ∧
    ∀ x, f x = ∑ cs, F (x, cs) * ∏ i, (cs i).eval

end OAI.NumberTheory.HeckeWeil.Flats
