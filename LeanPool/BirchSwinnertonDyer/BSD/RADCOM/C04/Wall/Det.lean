/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Freeze
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.StdOps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Word
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Span
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Rank.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Freeze.Consequences

/-! # Determinantal wall systems -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob
/-- A closed domain supported on given axes, rays nonzero. -/
structure WallDom.On (D : WallDom) (s : Finset ℕ) : Prop extends D.Closed where
  valid {A} : D.Valid A → A.On s
  cols {v} : D.Ray v → v.Cols s
  ne {v} : D.Ray v → v ≠ 0

theorem WallDom.axes_on (s : Finset ℕ) (rw : Bool) : (axes s rw).On s :=
  ⟨axes_closed .., fun h => h.on, fun h => h.cols, fun h => h.ne⟩

namespace Wall

variable {J : Type} {p q : Wall J}

/-- Distinct walls: alternate labels, or independent rows
(given nonzero rows). -/
def Apart (p q : Wall J) : Prop := p.Alt q ∨ ¬ p.v.RowLE q.v

theorem Alt.apart (h : p.Alt q) : p.Apart q := Or.inl h

theorem apart_of_column {x : QCol ℕ} (hp : p.v * x ≠ 0) (hq : q.v * x = 0) :
    p.Apart q := by
  right
  rintro ⟨B,hB⟩
  exact hp (by rw [hB, QMat.mul_assoc, hq, QMat.mul_zero])

end Wall

/-- Determinantal wall systems grow along every ray of the domain and satisfy the determinant length
profile. -/
class WallDetTheory : Prop extends WallFreezeTheory where
  grows {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
      {s : Finset ℕ} {c : ℝ} {v : QRow ℕ}
      (h : W.IsDet D ℓ s c) (d : D.On s) (hv : D.Ray v) :
      W.Grows D ℓ v
  profile {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
      {s : Finset ℕ} {c : ℝ} {v : QRow ℕ} {A : HMat ℕ}
      (h : W.IsDet D ℓ s c) (d : D.On s) (hv : D.Ray v)
      (hA : D.Valid A) (pd : A.PosDefOn s) :
      W.Profile D ℓ A v (A.span s v) (c * (A.restr s).detP / A.span s v)
  freeze_shape {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
      {s : Finset ℕ} {c : ℝ}
      [ℓ.Strict] [Nontrivial J]
      {W' : WallRep C J} {p : Wall J} {f : HMat ℕ → C.Arr}
      (h : W.IsDet D ℓ s c) (d : D.On s)
      (hp : D.Step p) (fz : W.Freeze D p W' f) (t' : W'.Typed D) :
      W'.Regular D ℓ ∧ ∀ ⦃v⦄, D.Ray v → ¬ v.RowLE p.v → W'.Grows D ℓ v

namespace WallRep

alias IsDet.grows := WallDetTheory.grows
alias IsDet.profile := WallDetTheory.profile
alias IsDet.freeze_shape := WallDetTheory.freeze_shape

variable {J : Type} {C : Sheet} {W W' : WallRep C J} {D : WallDom}
  {ℓ : C.LocLen} {s : Finset ℕ} {c : ℝ} {f : HMat ℕ → C.Arr}
  {A H : HMat ℕ} {v : QRow ℕ} {p q : Wall J} {l : List (Wall J)} {U : C.Cut}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} {x y : T.A}

namespace IsDet

variable (h : W.IsDet D ℓ s c)
include h

theorem typed : W.Typed D := h.laws.typed

theorem nonzero [ℓ.Strict] (hA : D.Valid A) :
    (W.X A).full ≠ ⊥ ↔ c ≠ 0 ∧ A.PosDefOn s := by
  rw [Ne, ← ℓ.eq_zero_iff (h.isLocal hA), ← LocLen.obj, h.len hA, mul_eq_zero,
    HMat.detP_eq_zero, HMat.posDef_restr_iff]
  simp

theorem zero_of_not_posDef [ℓ.Strict] (hA : D.Valid A)
    (hn : ¬A.PosDefOn s) : (W.X A).full = ⊥ := by
  by_contra nz
  exact hn ((h.nonzero hA).mp nz).2

variable (d : D.On s)
include d

variable [ℓ.Strict] [Nontrivial J]

variable [C.Coker]

end IsDet

namespace IsStd

variable [C.Length] {rw : Bool}
variable (h : W.IsStd s rw c)
include h

local notation "Da" => WallDom.axes s rw
local notation "ell" => Length.loc C
open OAI.NumberTheory.HeckeWeil.AR

variable [C.Ranked] [Nontrivial J]

variable [C.Coker]

end IsStd
end WallRep
end OAI.NumberTheory.BSD.RADCOM
