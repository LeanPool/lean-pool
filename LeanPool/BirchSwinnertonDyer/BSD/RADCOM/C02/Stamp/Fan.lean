/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Card
public import LeanPool.ExtendedRiemannHypothesis.Price.View.Basic

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

open scoped Classical in
def two (p q : Plane) (X : Type) : View Plane X :=
  View.atom p X ⊔ View.atom q X

variable {τ : Type} {K : Type} {L : Layout τ} {B : Type} [Finite B]

open scoped Classical in
@[instance_reducible] def Decor.fanView (D : Decor τ) (V : View Plane B) (sep : V.Separates)
    (σ : B → Hom L L) (g : Card K D L) : Card K D L where
  X := g.X × B
  view := g.view.prod V
  sep := g.sep.prod sep
  s := g.s ∘ Prod.fst
  hs := g.hs.comap _ (fun _ _ _ h => h.1)
  T := Matrix.of fun r p => (D.rename (σ p.2) g).T r p.1

open scoped Classical in
@[instance_reducible] def Decor.fan (D : Decor τ) (a : ℝ) (σ : B → Hom L L)
    (g : Card K D L) : Card K D L :=
  D.fanView (two 0 (D.spot a) B)
    ((View.separates_atom 0 B).mono le_sup_left) σ g

open scoped Classical in
class FanBound : Prop where
  quote {K : Type} [Field K] {C : Tariff K} (na : ¬ C.arch)
      (P : Price Site C) {τ : Type} {D : Decor τ} {L : Layout τ}
      {B : Type} [Finite B] [Nonempty B] (σ : B → Hom L L) (g : Card K D L)
      {a : ℝ} (ha : 0 < a) :
    D.quote P g + ↑(a * Real.log (Nat.card B) : ℝ) ≤
      D.quote P (D.fan a σ g)
  movement {K : Type} [Field K] {C : Tariff K} (na : ¬ C.arch)
      {τ : Type} {D : Decor τ} {L : Layout τ}
      {B : Type} [Finite B] [Nonempty B] (σ : B → Hom L L) (g : Card K D L)
      {a b : ℝ} (h : a ≤ b) :
    Gen.Cheaper C (D.fan b σ g) (D.fan a σ g) ((b-a) * Real.log (Nat.card B))

end OAI.NumberTheory.BSD.RADCOM.Stamp
