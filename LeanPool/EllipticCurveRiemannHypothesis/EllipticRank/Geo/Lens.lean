/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Attic
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Loop
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Cross
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Dial

/-! # Running stories along steps -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing

variable {G : Scale} {kx : Sig G} {C : HX G kx}

open scoped Classical in
/-- Internal recipes. -/
abbrev Stories (p : ★(Stage)) : Type := ★(Recipe p)

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

open scoped Classical in
/-- Recipe step operator in HX. -/
def run (r : Stories p) (f : Steps p) := a.play ★(r.table f)

open scoped Classical in
@[legal] theorem legal_run : Legal a.run := by unfold run; legal

variable (r : Stories p) (f : Steps p)

open scoped Classical in
theorem run_congr {r t : Stories p} (h : ★(r = t)) : a.run r f = a.run t f := by
  congr 1; standardize with h; exact h

open scoped Classical in
theorem run_add {r t v : Stories p} (h : ★(v.table f = r.table f + t.table f)) :
    a.run v f = a.run r f + a.run t f := by
  apply a.play_add; standardize with h
  exact ⟨r.gate _,t.gate _,v.gate _,h⟩

open scoped Classical in
/-- Exact commuting square with common recipe. -/
theorem cross {f g f' g' : Steps p} (d : ★(Diamond f g f' g')) :
    (a.run r g').comp (a.run r f) = (a.run r f').comp (a.run r g) := by
  apply a.square; standardize with d
  exact ⟨r.gate _,r.gate _,r.gate _,r.gate _,r.square _ d⟩

open scoped Classical in
/-- Global phase shift in HX. -/
def wave (n : ℤˢ) := a.chip ★(rotor p n)
open scoped Classical in
@[legal] theorem legal_wave : Legal a.wave := by unfold wave; legal

open scoped Classical in
theorem run_lock (n) : (a.run r f).comp (a.wave n) = (a.wave n).comp (a.run r f) := by
  apply a.swap; standardize
  exact ⟨r.gate _, r.gate _, rotor.scalar .., rotor.scalar .., r.lock ..⟩

open scoped Classical in
theorem phase {r t : Stories p} (n : ℤˢ) (h : ★(t = r.offset n)) :
    a.run t f = (a.wave n).comp (a.run r f) := by
  apply a.post; standardize with h; subst t
  exact ⟨r.gate _,rotor.scalar ..,(r.post ..).symm⟩

open scoped Classical in
theorem wave_stable {P : Window p} (h : ★(Rotates P)) (n) :
    (a.wave n).image (a.view P) ≤ a.view P := by
  apply a.chip_sends; standardize with h
  exact ⟨rotor.scalar .., h.sends _⟩

open scoped Classical in
theorem wave_zero : a.wave 0 = .id V :=
  a.chip_identity (by standardize; exact rotor.zero _)

open scoped Classical in
theorem wave_add (m n) : a.wave (m+n) = (a.wave m).comp (a.wave n) := by
  apply a.chip_mul
  standardize; exact ⟨rotor.scalar .., rotor.scalar .., rotor.add ..⟩

open scoped Classical in
theorem wave_period [Track p G] (n : ℤˢ) : a.wave ((meter p G).N * n) = .id V := by
  have e : (meter p G).N = ★(2*p.half) := Track.turn.symm
  rw [e]
  apply a.chip_identity
  standardize
  exact rotor.period ..

open scoped Classical in
theorem wave_half [Track p G] : a.wave (((meter p G).N / 2 : ℕˢ) : ℤˢ) = -Hom.id V := by
  have e : (meter p G).N = ★(2*p.half) := Track.turn.symm
  rw [e, ←a.wave_zero]
  apply eq_neg_of_add_eq_zero_left
  rw [←a.chip_zero (u:=★(0)) (by standardize; rfl)]
  symm
  apply a.chip_add
  standardize
  refine ⟨rotor.scalar ..,rotor.scalar ..,Scalar.zero,?_⟩
  change 0 = rotor p ((2*p.half / 2 : ℕ) : ℤ) + rotor p 0
  rw [show 2 * p.half / 2 = p.half by omega, rotor.half,rotor.zero,neg_add_cancel]

end Console
end OAI.NumberTheory.EllipticRank.Geo
