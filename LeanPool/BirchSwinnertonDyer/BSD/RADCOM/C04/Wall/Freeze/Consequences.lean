/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Ray
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.LocLen.Objects
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Freeze
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.FreezeProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Ray.Consequences

/-! # Consequences of `WallFreezeTheory` -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob
open Filter

namespace WallRep

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}

namespace Freeze

variable (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
include fz dc hp

variable [Nontrivial J]

section

variable {ℓ : C.LocLen} [ℓ.Strict]
variable (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
include loc l cv

variable (t' : W'.Typed D)
include t'

end

variable (l : W.Laws D) (l' : W'.Laws D) (l'' : W''.Laws D)
include l l' l''

omit l'' in
private theorem left_inv
    {i j : HMat ℕ → C.Arr}
    (hi : W'.Hom D W'' i) (hj : W''.Hom D W' j)
    (e : ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = g A)
    (e' : ∀ ⦃A⦄, D.Valid A → j A ⊚ g A = f A) :
    ∀ ⦃A⦄, D.Valid A → j A ⊚ i A = (W'.X A).id := by
  apply fz.uniq dc hp l l' l' fz.kills (hi.trans hj) (.id l'.typed)
  intro A hA
  rw [comp_assoc, e hA, e' hA, id_comp (fz.on hA).tgt]

theorem iso (fg : W.Freeze D p W'' g) :
    ∃ i, W'.Iso D W'' i ∧ ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = g A := by
  obtain ⟨i,hi,ei⟩ := fz.lift dc hp l l' l'' fg.kills fg.toHom
  obtain ⟨j,hj,ej⟩ := fg.lift dc hp l l'' l' fz.kills fz.toHom
  refine ⟨i, ⟨hi, ?_⟩, ei⟩
  intro A hA
  exact ⟨mono_of_left_inv (by rw [(hi.on hA).src]; exact fz.left_inv dc hp l l' hi hj ei ej hA),
         epi_of_right_inv (by rw [(hi.on hA).tgt]; exact fg.left_inv dc hp l l'' hj hi ej ei hA)⟩

end Freeze
end WallRep
end OAI.NumberTheory.BSD.RADCOM
