/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.MatrixLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Calib

/-!
# Volume provenance

A `Stamp` identifies the volume with one particular spread volume.
`OfSky` assumes there is such a sky with the matrix laws; we use this
to reason about the kit volumes before bringing in the full room.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open C09

namespace Kit

/-- The property that the kit's volume equals the spread volume of the sky `S`. -/
def Stamp (s : Kit) {G : QGroup} (S : Sky G s.a) : Prop :=
  ∀ {J K : Type} [Fintype J] [Fintype K] (B : Edges K Packet) (D : HMat (J ⊕ K)),
    s.vol B D = S.spreadVol B D

/-- A kit whose volume is the spread volume of some sky satisfying the matrix law. -/
class OfSky (s : Kit) : Prop where
  sky : ∃ (G : QGroup) (S : Sky G s.a), S.MatrixLaw ∧ s.Stamp S

namespace Stamp

variable {s : Kit} {G : QGroup} {S : Sky G s.a} [S.MatrixLaw]

theorem ofSky (h : s.Stamp S) : s.OfSky :=
  ⟨_, _, inferInstance, h⟩

theorem indVol_eq (h : s.Stamp S) {K : Type} [Fintype K]
    (B : Edges K Packet) (D : HMat K) :
    s.indVol B D = S.center B D := by
  rw [indVol, h, S.spreadVol_no_spread, HMat.lr_block]

theorem bareVol_eq (h : s.Stamp S) :
    Eq (α := Sweep.Vol) (@Kit.bareVol s) (fun D => S.center 0 D) := by
  funext _ _ _
  exact h.indVol_eq ..

end Stamp

variable (s : Kit) [s.OfSky]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem vol_reindex {J' K' : Type} [Fintype J'] [Fintype K']
    (B : Edges K Packet) (D : HMat (J ⊕ K))
    (f : J' ≃ J) (g : K' ≃ K) :
    s.vol (B.submatrix g) (D.select (Sum.map f g)) = s.vol B D := by
  obtain ⟨_, S, _, h⟩ := OfSky.sky (s := s)
  rw [h, h, S.spreadVol_reindex]

theorem vol_elim
    (B : Edges K Packet) (A : HMat I) (X : QMat I (J ⊕ K)) (D : HMat (J ⊕ K)) :
    s.vol B ((A.block X D).select (Equiv.sumAssoc I J K)) =
      A.detP ^ s.a * s.vol B (A.schur X D) := by
  obtain ⟨_, S, _, h⟩ := OfSky.sky (s := s)
  rw [h, h, S.spreadVol_elim]

theorem vol_no_spread [IsEmpty J] (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    s.vol B D = s.indVol B D.lr := by
  obtain ⟨_, S, _, h⟩ := OfSky.sky (s := s)
  rw [h, h.indVol_eq, S.spreadVol_no_spread]

theorem vol_all_spread [IsEmpty K] (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    s.vol B D = D.ul.detP ^ s.a := by
  obtain ⟨_, S, _, h⟩ := OfSky.sky (s := s)
  rw [h, S.spreadVol_all_spread]

end Kit

end OAI.NumberTheory.BSD.RADCOM.C10
