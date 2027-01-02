/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Positive.Defs

/-!
# Strictification on disjoint block widths

We will use the normalization to make horizontal matrix realizations
strictly tensorial (including after maps of arithmetic systems).
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

/-- Data of horizontal matrix objects with join arrows and a unit arrow in a sheet. -/
structure WidthBlocks (C : Sheet) where
  /-- The object assigned to each width matrix. -/
  obj : HMat ℕ → C.Ob
  /-- The join arrow for each pair of matrices. -/
  join : HMat ℕ → HMat ℕ → C.Arr
  /-- The unit arrow. -/
  unit : C.Arr

namespace WidthBlocks

/-- `A` does not split as a sum of positive definite matrices on two nonempty disjoint axis sets. -/
def Whole (A : HMat ℕ) : Prop :=
  ∀ ⦃s t B D⦄, HMat.PD B s → HMat.PD D t → Disjoint s t → B + D = A → s = ∅ ∨ t = ∅

variable {C : Sheet} (P : WidthBlocks C) [C.Tensor]

/-- Coherence laws of width blocks: the unit and joins are isomorphisms satisfying unit and symmetry
identities. -/
structure Laws : Prop where
  unit_on : P.unit :ₒ 1 ⟶ P.obj 0
  unit_iso : P.unit.Iso
  join_on {s t A B} : HMat.PD A s → HMat.PD B t → Disjoint s t →
    P.join A B :ₒ (P.obj A * P.obj B) ⟶ P.obj (A + B)
  join_iso {s t A B} : HMat.PD A s → HMat.PD B t → Disjoint s t → (P.join A B).Iso
  left_unit {s A} : HMat.PD A s →
    P.join 0 A ⊚ P.unit * (P.obj A).id = (P.obj A).id
  swap {s t A B} : HMat.PD A s → HMat.PD B t → Disjoint s t →
    P.join B A ⊚ (P.obj A).swap (P.obj B) = P.join A B
  assoc {s t u A B D} : HMat.PD A s → HMat.PD B t → HMat.PD D u →
    Disjoint s t → Disjoint s u → Disjoint t u →
    P.join (A+B) D ⊚ P.join A B * (P.obj D).id =
      P.join A (B+D) ⊚ (P.obj A).id * P.join B D

variable [C.Tag]

/-- The defining equations of the normalizer. -/
structure Normal (e : HMat ℕ → C.Arr) : Prop where
  unit : e 0 ⊚ P.unit = 1
  join {s t A B} : HMat.PD A s → HMat.PD B t → Disjoint s t →
    e (A + B) ⊚ P.join A B = e A * e B
  whole {s A} : HMat.PD A s → (h : s.Nonempty) → Whole A →
    e A = (P.obj A).enter ↑(s.min' h)
  src {s A} : HMat.PD A s → (e A).src = P.obj A

/-- A chosen family of arrows satisfying `P.Normal`. -/
noncomputable def normalizer : HMat ℕ → C.Arr :=
  have : Nonempty C.Arr := ⟨1⟩
  Classical.epsilon P.Normal

end WidthBlocks
end OAI.NumberTheory.BSD.RADCOM
