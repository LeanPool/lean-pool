/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Clock

/-! # Decoding owners into messages and their data -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

variable {s : AlphabetH}

open scoped Classical in
/-- The internal object of messages of the alphabet `s`. -/
@[internal] def messages (s : AlphabetH) : NSA.Obj.{1} := ★(s.Message)
open scoped Classical in
/-- The messages of `s`, as a type. -/
abbrev Message (s : AlphabetH) : Type 1 := messages s

open scoped Classical in
/-- The owner of the store `x`. -/
@[internal] def Store.owner (x : Store s) : Owner s := ★(x.owner)

open scoped Classical in
@[simp] theorem clk_owner (x : Store s) (d) : (clk d x).owner = x.owner.tick d := by
  standardize; rfl

namespace Owner
variable (j : Owner s)

open scoped Classical in
/-- The time of the owner `j`. -/
@[internal] def time : ℝˢ := ★(j.time)
open scoped Classical in
/-- The level of the owner `j`. -/
@[internal] def level : ℕˢ := ★(j.level)
open scoped Classical in
/-- The nonce of the owner `j`. -/
@[internal] def nonce : ℕˢ := ★(j.nonce)
open scoped Classical in
/-- The socket of the owner `j`. -/
@[internal] def socket : Socket s := ★(j.socket)

open scoped Classical in
@[simp] theorem socket_owner (x) : (j.socket x).owner = j := by standardize; rfl

open scoped Classical in
/-- The message decoded from the handle of `j` through the inverse of `s.messageCode`. -/
@[internal] def readout : Message s := ★(Function.invFun s.messageCode j.handle)

open scoped Classical in
@[simp] theorem time_tick (d) : (j.tick d).time = d + j.time := by standardize; rfl
open scoped Classical in
@[simp] theorem level_tick (d) : (j.tick d).level = j.level := by standardize; rfl
open scoped Classical in
@[simp] theorem readout_tick (d) : (j.tick d).readout = j.readout := by standardize; rfl

end Owner

open scoped Classical in
/-- One more than the supremum of the levels of the owners of the board `D`. -/
@[internal] def Board.nextLevel (D : Board s) : ℕˢ :=
  ★((D.sup Alphabet.Owner.level)+1)

open scoped Classical in
theorem Board.level_lt {D : Board s} {j : Owner s} (m : j ∈ D) :
    j.level < D.nextLevel := by
  standardize with m; exact Nat.lt_succ_of_le (Finset.le_sup (f := Alphabet.Owner.level) m)

namespace Message

variable (m : Message s) (n : ℕˢ)

open scoped Classical in
/-- The parent board of the message `m`. -/
@[internal] def parents : Board s := ★(m.parents)
open scoped Classical in
/-- The job guard of the message `m` for the socket `f`. -/
@[internal] def job (f : Socket s) : Guard s := ★(m.job f)

open scoped Classical in
/-- Spawn an owner with given contents, at time zero. -/
@[internal] def birth : Owner s :=
  let l := m.parents.nextLevel
  ★(⟨0,l,n,s.messageCode m⟩)

open scoped Classical in
@[simp] theorem time_birth : (m.birth n).time = 0 := by standardize; rfl
open scoped Classical in
@[simp] theorem level_birth : (m.birth n).level = m.parents.nextLevel := by standardize; rfl
open scoped Classical in
@[simp] theorem nonce_birth : (m.birth n).nonce = n := by standardize; rfl
open scoped Classical in
@[simp] theorem readout_birth : (m.birth n).readout = m := by
  standardize; exact Function.leftInverse_invFun s.messageCode.injective _

end Message

namespace Owner

variable (j : Owner s)

open scoped Classical in
/-- The parents of the owner `j`: the parents of its message, shifted by its time. -/
@[internal] def parents : Board s :=
  j.readout.parents.tick j.time

open scoped Classical in
/-- The job of the owner `j`: the job of its message at its own socket, shifted by its time. -/
@[internal] def job : Guard s :=
  (j.readout.job (j.tick (-j.time)).socket).tick j.time

open scoped Classical in
theorem parents_tick (d) : (j.tick d).parents = j.parents.tick d := by
  simp [parents,Board.tick_tick]

open scoped Classical in
theorem job_tick (d) : (j.tick d).job = j.job.tick d := by
  simp [job,Guard.tick_tick,tick_tick]

open scoped Classical in
@[simp] theorem parents_birth (m : Message s) (n) : (m.birth n).parents = m.parents := by
  simp [parents]

open scoped Classical in
@[simp] theorem job_birth (m : Message s) (n) :
    (m.birth n).job = m.job (m.birth n).socket := by simp [job]

end Owner
end OAI.NumberTheory.EllipticRank.Engine
