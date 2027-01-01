/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Switch
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Ready
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Image
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Action

/-! # Internal chips, gates and hosts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing

variable {G : Scale} {kx : Sig G} {C : HX G kx}

open scoped Classical in
/-- The internal type of chip scalars at stage `p`. -/
abbrev Chips (p : ★(Stage)) : Type := ★(ChipScalar p)
open scoped Classical in
/-- The internal type of gate tables at stage `p`. -/
abbrev GatesH (p : ★(Stage)) : Type := ★(Gates p)

open scoped Classical in
/-- Internal slot mask. -/
abbrev Window (p : ★(Stage)) : Type := ★(Scope p)
open scoped Classical in
/-- The internal type of switches at stage `p`. -/
abbrev Ferries (p : ★(Stage)) : Type := ★(Switch p)

open scoped Classical in
/-- The internal environment of stage `p`. -/
@[internal] def model (p : ★(Stage)) : ★(Env) := ★(p.e)
open scoped Classical in
/-- The internal stock type in the dimension of the environment `e`. -/
abbrev Hosts (e : ★(Env)) : Type 1 := ★(Stock e.d)
open scoped Classical in
/-- The internal stock of stage `p`, over its model environment. -/
@[internal] def host (p : ★(Stage)) : Hosts (model p) := ★(p.stock)

open scoped Classical in
/-- Action hypotheses for veto on our design. -/
structure Console (p : ★(Stage)) (V : C.Obj) where
  /-- The action of the model of `p` and its host on the object `V`. -/
  hostAction : Action (model p) (host p) V
  live (g : GatesH p) :
    ★(Ready p.e p.stock p.L⁻¹ g) → (hostAction.gate ★(g)).ker = ⊥
  length : V.dim = 1
  odd : (Hom.id V + Hom.id V).ker = ⊥

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

open scoped Classical in
/-- Evaluate a scalar matrix. -/
def chip (u : Chips p) := a.hostAction.scalar ★(u)

open scoped Classical in
/-- Evaluate a gate table. -/
def play (g : GatesH p) := a.hostAction.gate ★(g)

open scoped Classical in
@[legal] theorem legal_chip : Legal a.chip := by unfold chip; legal
open scoped Classical in
@[legal] theorem legal_play : Legal a.play := by unfold play; legal

variable {u v w : Chips p} {f g h : GatesH p}

open scoped Classical in
theorem ready (g : GatesH p) (e : ★(Ready p.e p.stock p.L⁻¹ g)) :
    (a.play g).ker = ⊥ := a.live g e

open scoped Classical in
theorem chip_identity (e : ★(u = p.stock.identity)) : a.chip u = Hom.id V := by
  unfold chip
  rw [←a.hostAction.identity]
  congr 1
  standardize with e; exact e

open scoped Classical in
theorem chip_mul (e : ★(Scalar p.stock u ∧ Scalar p.stock v ∧ w = p.stock.mul u v)) :
    a.chip w = (a.chip u).comp (a.chip v) := by
  unfold chip
  rw [←a.hostAction.mul]
  · congr 1
    standardize with e; exact e.2.2
  · standardize with e; exact e.1
  · standardize with e; exact e.2.1

open scoped Classical in
theorem chip_add (e : ★(Scalar p.stock u ∧ Scalar p.stock v ∧
    Scalar p.stock w ∧ w = u + v)) :
    a.chip w = a.chip u + a.chip v := by
  unfold chip
  rw [←a.hostAction.add_scalar]
  · congr 1
    standardize with e; exact e.2.2.2
  · standardize with e; exact e.1
  · standardize with e; exact e.2.1
  · standardize with e; exact e.2.2.2 ▸ e.2.2.1

open scoped Classical in
theorem chip_zero (e : ★(u = 0)) : a.chip u = 0 := by
  apply (add_eq_left (a := a.chip u)).mp
  symm
  apply a.chip_add
  standardize with e
  rw [e]
  simp [Scalar.zero]

open scoped Classical in
theorem play_add (e : ★(Gate p.stock f ∧ Gate p.stock g ∧
    Gate p.stock h ∧ h = f + g)) :
    a.play h = a.play f + a.play g := by
  unfold play
  rw [←a.hostAction.add_gate]
  · congr 1
    standardize with e; exact e.2.2.2
  · standardize with e; exact e.1
  · standardize with e; exact e.2.1
  · standardize with e; exact e.2.2.2 ▸ e.2.2.1

open scoped Classical in
theorem play_zero (e : ★(f = 0)) : a.play f = 0 := by
  apply (add_eq_left (a := a.play f)).mp
  symm
  apply a.play_add
  standardize with e
  rw [e]
  simp [Gate.zero]

open scoped Classical in
theorem post (e : ★(Gate p.stock f ∧ Scalar p.stock u ∧ g = p.stock.post u f)) :
    a.play g = (a.chip u).comp (a.play f) := by
  unfold play chip
  rw [←a.hostAction.post]
  · congr 1
    standardize with e; exact e.2.2
  all_goals standardize with e; first | exact e.1 | exact e.2.1

open scoped Classical in
theorem pre (e : ★(Gate p.stock f ∧ Scalar p.stock u ∧ g = p.stock.pre f u)) :
    a.play g = (a.play f).comp (a.chip u) := by
  unfold play chip
  rw [←a.hostAction.pre]
  · congr 1
    standardize with e; exact e.2.2
  all_goals standardize with e; first | exact e.1 | exact e.2.1

open scoped Classical in
theorem silent (e : ★(Gate p.stock g ∧ Missing p.e p.stock g)) : a.play g = 0 := by
  unfold play
  apply a.hostAction.missing
  · standardize with e; exact e.1
  · standardize with e; exact e.2

open scoped Classical in
theorem square {k : GatesH p}
    (e : ★(Gate p.stock f ∧ Gate p.stock g ∧ Gate p.stock h ∧ Gate p.stock k ∧
      Square p.e p.stock f g h k)) :
    (a.play f).comp (a.play g) = (a.play h).comp (a.play k) := by
  unfold play
  apply a.hostAction.square
  · standardize with e; exact e.1
  · standardize with e; exact e.2.1
  · standardize with e; exact e.2.2.1
  · standardize with e; exact e.2.2.2.1
  · standardize with e; exact e.2.2.2.2

end Console
end OAI.NumberTheory.EllipticRank.Geo
