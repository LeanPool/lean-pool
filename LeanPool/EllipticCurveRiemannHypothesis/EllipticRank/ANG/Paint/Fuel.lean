/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Paint.Seat
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Paint.Fresh
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Drum.Space
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Carrying fuel over products -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open Wind Apex Gate

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K}

lemma carry_pi {L : Kit C} (tr : L.Traffic) {I : Type} [Fintype I]
    {A : I → Type} (x : ∀ i, Station C (A i)) (i) :
    (L.box (x i)).Carries id (L.box (piSt x)) (· i) :=
  tr.inlet (x i).ready (piSt x).ready (Reel.inlet_pi i)

variable {ι : Type} [Fintype ι] {E : Studio ι}

lemma carry_air {I : Type} [Finite I] {A : I → Type} (tr : E.kit.Traffic)
    (x : ∀ i, Station E.C (A i)) (i) :
    (E.kit.box (x i)).Carries id (E.kit.box (piAir (F := E) x)) (· i) :=
  letI := Fintype.ofFinite I; carry_pi tr x i

lemma fuel_flake (est : Estate E.kit) {A : Problem ι} {R : Type} [Finite R]
    (z : E.lex.Seat (Drum.fuel E A R)) (r y) :
    Flake (A.sy y) (fun u => ((z.sym u r y).val : ℤ)) := by
  let x y := sectorStation E.C E.a (A.sy y) Dig
  let station (_ : R) := piAir (F := E) x
  have j := (carry_air est.traffic x y).trans ((carry_air est.traffic station r).comp (· y))
  let g (b : Dig) : ℤ := b.val
  refine Flake.seat est.traffic z (y := fun f => g (f r y))
    ((Drum.fuel_hue E A R r y).by_eq (fun _ _ => congrArg g))
    ((crisp_fresh est E.a (A.sy y) g).1.carry (j.comp g)) ?_
  intro f
  unfold g
  rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ (f r y).val_lt

end OAI.NumberTheory.EllipticRank.ANG
