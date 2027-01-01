/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Orbit
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Stock

/-! # Coherent value functions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {S T : D.Stage} {l : P.Lot}

open scoped Classical in
/-- Assigned value of a lot at a state. -/
def value (S : D.Stage) (w : D.Stage → D.Draw l → ℝ) : ℝ :=
  if _h : Enough S.box l then
    Classical.epsilon (fun p => ∃ T, ∃ x : D.Draw l, S.Opens T ∧ x.box ⊆ T.box ∧ w T x = p)
  else 0

open scoped Classical in
lemma value_empty (w : D.Stage → D.Draw l → ℝ) (h : ¬ Enough S.box l) :
    S.value w = 0 := dite_eq_right h

open scoped Classical in
/-- A value function on stages and draws that is stable under opening and invariant under sends. -/
structure Coherent (w : D.Stage → D.Draw l → ℝ) : Prop where
  stable {S T : D.Stage} (g : S.Safe) (o : S.Opens T) {x : D.Draw l}
    (a : x.box ⊆ S.box) : w T x = w S x
  equal {S : D.Stage} (g : S.Safe) {x y : D.Draw l} (a : x.box ⊆ S.box) (b : y.box ⊆ S.box)
    {π} (t : S.Sends x y π) : w S x = w S y

open scoped Classical in
lemma Coherent.join (R : D.Ready) {w : D.Stage → D.Draw l → ℝ} (c : Coherent w)
    (g : S.State) {T U : D.Stage} (o : S.Opens T) (p : S.Opens U)
    {x y : D.Draw l} (a : x.box ⊆ T.box) (b : y.box ⊆ U.box)
    (j : ∃ W, T.Opens W ∧ U.Opens W) : w T x = w U y := by
  obtain ⟨W,i,k⟩ := j
  rw [← c.stable (g.toSafe.opens R o) i a, ← c.stable (g.toSafe.opens R p) k b]
  have a' := a.trans i.sub
  have b' := b.trans k.sub
  have G := g.opens R (o.trans i)
  obtain ⟨_,t⟩ := G.symm.draw a' b'
  exact c.equal G.toSafe a' b' t

open scoped Classical in
lemma State.value (R : D.Ready) (g : S.State) {w : D.Stage → D.Draw l → ℝ}
    (c : Coherent w) (o : S.Opens T) {x : D.Draw l} (a : x.box ⊆ T.box) :
    S.value w = w T x := by
  have h := o.enough.mp (x.enough a)
  have j : ∃ U, ∃ y : D.Draw l, S.Opens U ∧ y.box ⊆ U.box ∧ w U y = S.value w := by
    rw [Stage.value,dite_eq_left h]
    exact Classical.epsilon_spec (p := fun p => ∃ U, ∃ y : D.Draw l,
        S.Opens U ∧ y.box ⊆ U.box ∧ w U y = p)
      ⟨_,T,x,o,a,rfl⟩
  obtain ⟨U,y,p,b,e⟩ := j
  obtain ⟨_,_,q,m,i,k⟩ := o.bridge p h
  rw [← e,c.join R g p q b m k,c.join R g o q a m i]

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
