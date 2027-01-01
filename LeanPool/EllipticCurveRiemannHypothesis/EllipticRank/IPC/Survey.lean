/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Peel

/-! # Surveying two draws -/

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

variable {α β : Shape P.g} {U V : D.Stage} {F G : Type}
  (a : Bundle P.W α) (b : Bundle P.W β)
  (f : α.Label → F) (g : β.Label → G) (x : D.Draw a.slots) (y : D.Draw b.slots)

open scoped Classical in
lemma Draw.film_read (d : ℝ) :
    x.film (a.read d f : Cold P) = tray x.box + tap (f ∘ x.beam a) d := by
  rw [film_cold]
  change x.starts 0 + _ = _
  rw [starts_zero]; rfl

namespace Stage

open scoped Classical in
lemma survey (mx : x.box ⊆ U.box) (my : y.box ⊆ U.box)
    (d : Disjoint x.box y.box) (r s) :
    U.block ((a.read r f).prod (b.read s g)) (x.pair y d) =
      U.foot + tap (f ∘ x.beam a) r + tap (g ∘ y.beam b) s := by
  rw [block]
  erw [Draw.film_pair, Draw.film_read, Draw.film_read,
    Draw.pair_box, ← U.restore (Finset.union_subset mx my),tray_union d]
  simp only [add_assoc]
  erw [add_left_comm (tap _ _) (tray _)]

open scoped Classical in
lemma Model.survey (m : V.Model U) (mx : x.box ⊆ U.box) (my : y.box ⊆ U.box)
    (d : Disjoint x.box y.box) (r s) :
    let T := U.foot + tap (f ∘ x.beam a) r + tap (g ∘ y.beam b) s
    U.τ.Good T ∧
    V.wallet.cold ((a.read r f).prod (b.read s g)) = U.τ.p T := by
  dsimp only
  have l : (x.pair y d).box ⊆ U.box := by
    rw [Draw.pair_box]; exact Finset.union_subset mx my
  rw [← Stage.survey a b f g x y mx my d r s]
  exact ⟨m.sound.block_good _ l,m.cold _ _ l⟩

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
