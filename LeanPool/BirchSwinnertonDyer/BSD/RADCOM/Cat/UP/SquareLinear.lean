/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.SquareBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Reflecting linearity through a square
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
open Filter Map.UPLink

variable {ι : Type*} {κ : Type*} [Small.{1} ι] [Small.{1} κ]
variable {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {C : ι → Sheet} {C' : κ → Sheet}
variable [∀ i, (C i).Length] [∀ i, (C' i).Length]
variable {D D' : Sheet}

variable {φ : κ → ι}
variable {F : (UP U C).Map D} {G : (UP V C').Map D'}
variable {S : ∀ i, (C (φ i)).Map (C' i)} {T : D.Map D'}
variable (q : Square φ F G S T)

variable [∀ i, (S i).Total] [T.Total] [T.Faithful]
variable [∀ i, (C i).Reg] [∀ i, (C' i).Reg]
variable (K : Type*) [Field K]
variable [∀ i, (C i).Linear K] [∀ i, (C' i).Linear K]
variable [D.Linear K] [D'.Linear K]
variable [∀ i, (S i).Linear K] [T.Linear K] [G.Linear K]

include q

theorem linear [F.Total] : F.Linear K where
  sca X _ c := by
    have p (l : F.UPLink) : l.Arr l (fun i => (l.src i).sca c) (l.tgt.sca c) := by
      refine q.reflect_arr (Eventually.of_forall fun i => by wt) (by wt) ?_
      rw [T.arr_sca (by wt)]
      exact (Map.UPLink.Arr.sca (q.send l) c).congr
        (Eventually.of_forall fun i => ((S i).arr_sca (by wt) c).symm)
    obtain ⟨Y, h, rfl⟩ := ob_lift X
    have s := (p (F.upLink h)).square
    simp only [src_upLink, tgt_upLink, iso_upLink] at s
    rwₒ [UP.arr_sca h, Arr.comp_id, Arr.id_comp] at s
    exact s.symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
