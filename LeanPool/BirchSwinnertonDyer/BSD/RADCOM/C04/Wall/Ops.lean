/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Mark
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Sub

/-!
# Subquotients, sums and words
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet} (W W' : WallRep C J)
  {T : Tower} (m m' : MarkMap T C)

namespace WallRep

/-- A graded cut closed under the wall steps. -/
structure Subsys (D : WallDom) (U : HMat ℕ → C.Cut) : Prop where
  le {A} : D.Valid A → U A ≤ (W.X A).full
  stable {A} {p : Wall J} : D.Valid A → D.Step p →
    (W.d p A).map (U A) ≤ U (A + p.wt)

variable (U : HMat ℕ → C.Cut)

/-- Subsystem on a graded cut. -/
def sub [C.Reg] : WallRep C J where
  X A := (W.X A).sub (U A)
  d p A := (W.d p A).subMap (U A) (U (A + p.wt))

/-- Quotient system. -/
def quot [C.Coker] : WallRep C J where
  X A := (W.X A).quot (U A)
  d p A := (W.d p A).quotMap (U A) (U (A + p.wt))

/-- Pointwise biproduct. -/
def plus : WallRep C J where
  X A := W.X A ⊞ W'.X A
  d p A := W.d p A ⊞ W'.d p A

end WallRep

namespace MarkMap

/-- The family of cuts `U` is preserved by all marker arrows. -/
def Stable (D : WallDom) (P : HMat ℕ → Prop) (U : HMat ℕ → C.Cut) : Prop :=
  ∀ ⦃A H s⦄, D.Valid A → P H → s ∈ T.H H → (m H A s).map (U A) ≤ U (A + H)

/-- The marker map induced on the subobjects given by the cuts `U`. -/
def sub [C.Reg] (U : HMat ℕ → C.Cut) : MarkMap T C :=
  fun H A s => (m H A s).subMap (U A) (U (A + H))

/-- The marker map induced on the quotients by the cuts `U`. -/
def quot [C.Coker] (U : HMat ℕ → C.Cut) : MarkMap T C :=
  fun H A s => (m H A s).quotMap (U A) (U (A + H))

/-- The direct sum of two marker maps. -/
def plus : MarkMap T C :=
  fun H A s => m H A s ⊞ m' H A s

end MarkMap

/-- Total grade of a word. -/
def Wall.weight (l : List (Wall J)) : HMat ℕ :=
  (l.map Wall.wt).sum

/-- Action of a word, from width A, head acts first. -/
def WallRep.act (W : WallRep C J) : List (Wall J) → HMat ℕ → C.Arr
  | [], A => (W.X A).id
  | p :: l, A => W.act l (A + p.wt) ⊚ W.d p A

/-- The action of the word `l` ending at width `A`. -/
def WallRep.actInto (l : List (Wall J)) (A : HMat ℕ) : C.Arr :=
  W.act l (A - Wall.weight l)

end OAI.NumberTheory.BSD.RADCOM
