/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Cabinet.Build
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Torch
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Clones

/-! # Spectrum racks and booths -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

variable {E : EC.Env}

open Keys

section
variable {j : EC.Job E} {L : Type} (A : Action j L) (I : Type)

/-- Repeat identical key actions (cf. Freeze/Winder). -/
def repeatLeft : Action j (I × L) where
  go x a := (a.1,A.go x a.2)
  color _ := ()
  zero _ := Prod.ext rfl (A.zero _)
  add _ _ _ := Prod.ext rfl (A.add ..)
  inv _ _ := rfl

theorem mat_repeatLeft (f : Board j → j.K) :
    mat (repeatLeft A I) f = Pas.bundle (fun _ => mat A f) := by
  classical
  ext ⟨i,x⟩ ⟨k,y⟩
  rw [mat_eq,mat_eq,Pas.bundle_apply,Spectral.Shift.row,Spectral.Shift.row]
  by_cases h : i=k <;> simp [h,repeatLeft]
end

section
variable {L : Obj.{0}} [f : HFinite L] (A : Console E L)

open Classical in
/-- The spectrum rack of the finite family `A`, obtained from `Keys.spec A`. -/
@[internal] def spectrum : Cabinet.Rack (field E) L (Freeze.Sensor E) :=
  ★(letI := f; letI := Fintype.ofFinite L; Keys.spec A)

theorem spectrum_matrix (u : Wave E) : Cabinet.matrix (spectrum A) u = A.mat u := by
  standardize with f
  classical
  let := Fintype.ofFinite L
  exact Keys.spec_mat ..

theorem spectrum_den : Cabinet.den (spectrum A) = groupOrder E := by
  standardize with f
  rw [Keys.spec_den,Nat.card_eq_fintype_card,Keys.board_card]
end

variable {z : Archive} (T : Torch z)

/-- The console of `T.keys` on `z.main.L` obtained by `repeatLeft` along `z.Spect`. -/
def consoleTorch : Console z.E z.main.L := ★[I := z.Spect,A := T.keys](repeatLeft A I)

/-- The cabinet of the sensor spectrum rack of the console of `T`, built by `z.mwBooth`. -/
abbrev booth : Cabinet :=
  z.mwBooth (Freeze.Sensor z.E) (spectrum (consoleTorch T))
    (by change Camp.main.G.Tiny (hlog (groupOrder z.E) / _); trop)
    (by rw [spectrum_den]; trop)

theorem booth_matrix (u : Wave z.E) :
    (booth T).mat u = z.k.ditto _ (T.keys.mat u) := by
  refine (spectrum_matrix (consoleTorch T) u).trans ?_
  unfold consoleTorch
  standardize; exact mat_repeatLeft ..

theorem booth_vertical (u : Wave z.E) :
    (booth T).mat u = T.vertical (iconst _ u) := by
  rw [booth_matrix]
  standardize; rfl

end OAI.NumberTheory.RankCircuits.MW.Breeze
