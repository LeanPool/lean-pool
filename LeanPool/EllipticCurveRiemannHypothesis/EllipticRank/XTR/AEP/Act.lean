/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Tape
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Block action

Does not depend on readings or entropy.
B source repetitions inside an arbitrary payload P.
Identity outside.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv

variable (S P : Type) (B : ℕ)

open scoped Classical in
/-- The number of copies `Nat.card P / Nat.card S ^ B` of a block of `B` source symbols fitting in
the payload `P`. -/
def copies := Nat.card P / Nat.card S ^ B
open scoped Classical in
/-- The type `(Fin B → S) × Fin (copies S P B)` of blocks, `B` source symbols together with a copy
index. -/
abbrev Block := (Fin B → S) × Fin (copies S P B)

open scoped Classical in
/-- Pack as many copies of the replicated source as possible
(for nonempty source). -/
def place [Finite S] [Finite P] : Block S P B ↪ P := Classical.choice (by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite P
  apply Function.Embedding.nonempty_of_card_le
  simpa [Block,copies,Nat.card_eq_fintype_card] using
    Nat.mul_div_le (Fintype.card P) (Fintype.card S ^ B))

open scoped Classical in
/-- The monoid homomorphism `Perm S →* Perm (Block S P B)` applying a permutation of `S` to each of
the `B` source coordinates. -/
def onBlock : Perm S →* Perm (Block S P B) where
  toFun p := prodCongr (arrowCongr (Equiv.refl _) p) (Equiv.refl _)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

open scoped Classical in
/-- Hom, identity outside the block. -/
def act : Perm S →* Perm P :=
  if _ : Finite S then
    if _ : Finite P then
      (Perm.viaEmbeddingHom (place S P B)).comp (onBlock S P B)
    else 1
  else 1

variable [s : Finite S] [p : Finite P]
open scoped Classical in
lemma act_place g x :
    act S P B g (place S P B x) = place S P B (onBlock S P B g x) := by
  rw [act, dite_eq_left s, dite_eq_left p]
  exact Perm.viaEmbedding_apply ..

open NSA
open scoped Classical in
/-- Internal version of `act`. -/
@[internal] def hact (S P : Obj.{0}) (B : ℕˢ) (g : HPerm S) : HPerm P :=
  ★(act S P B g)

open scoped Classical in
@[simp] theorem hact_one (S P B) : hact S P B 1 = 1 := by
  standardize; exact map_one (act ..)

open scoped Classical in
theorem hact_mul (S P B g h) :
    hact S P B (g*h) = hact S P B g * hact S P B h := by
  standardize; exact map_mul (act ..) _ _

end OAI.NumberTheory.RankCircuits.XTR.AEP
