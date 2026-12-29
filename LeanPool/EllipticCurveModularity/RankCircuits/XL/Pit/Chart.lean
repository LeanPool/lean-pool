/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Pit.Harden
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Pit.Pinning
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Pit.Polished

/-! # Existence of local charts at p -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

theorem Face.hasChart (E : Face p) : HasChart E.r := by
  obtain ⟨R⟩ := rotor E
  obtain ⟨b,S,hS⟩ := R.crew
  obtain ⟨c,hc⟩ := R.floor.page R.weight _ R.space
  refine ⟨b, ⟨{
    Index := R.Slot
    Labels := Fin (E.r.h0 + 3)
    finiteIndex := inferInstance
    finiteLabels := inferInstance
    dim := by rw [Nat.card_fin,ite_eq_left rfl]
    tone := ⟨R.weight,c⟩
    clear := fun ne => (ne rfl).elim
    coord := S.coord
    small := fun _ i => S.coord_small i _
    generation := ?_
    ties := ?_
  }⟩⟩
  · intro ι _ z _ P
    rw [← hS]
    have eq (i) : S.coord i ∘ z = (S.pull z).coord i := congrFun (S.pull_coord z) i
    simp only [eq]
    exact (S.pull z).generation P
  · intro ι _ z _
    rw [S.pull_coord]
    exact hc (S.pull z).sticks

theorem odd_hasChart (hp : 2 < (p : ℕ)) (r : LRes p p) : HasChart r :=
  suffice_face hp Face.hasChart r

instance atP : AtP where
  chart hp r := odd_hasChart (by omega) r

end OAI.NumberTheory.RankCircuits.XL.Pit
