/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Test.Station

/-! # Console watches -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

namespace Station

variable {x : Desk P α} {v : FinPlace F} {Ω : Type}
    (s : Station K T x v)

/-- The map `g` is safe when `u.tune (f ∘ g)` is rooted for every `f : Ω → K`. -/
def Safe (g : s.Sym → Ω) :=
  ∀ f : Ω → K, s.u.R.Rooted (s.u.tune (f ∘ g))

/-- The watch on `Ω` with stage `s.u.R` and evaluation given by tuning the pullback along `g`. -/
def watch (g : s.Sym → Ω) (hg : s.Safe g) : Watch K Ω where
  R := s.u.R
  e := s.u.tune.comp (AlgHom.pi fun a => Pi.evalAlgHom _ _ (g a))
  pos f := s.u.tune_pos (f ∘ g)
  root f := hg f

end Station

variable (K T)

/-- Game, and guarantee for finalizing any task:
pick a tape reading the operational label from the final desk
symbol, so every continuation station occurs in the winning scope. -/
structure Console (x : Desk P α) where
  /-- The live game over `K` of the console. -/
  G : Game K
  [live : G.Live]
  /-- The surjective map from the game's sample space onto the desk's outcomes `α`. -/
  base : G.Ω → α
  section_ : ∃ r, base ∘ r = id
  play {a b : ℝ} {task : G.Scope → Prop} :
    a < b → G.Win a task →
      ∃ (β : Type) (y : Desk P β) (r : β → G.Ω) (U : G.Scope),
      Step K T x y (base ∘ r) b ∧ task U ∧
      ∀ v (s : Station K T y v), ∃ h, s.watch (r ∘ s.sym) h ∈ U

attribute [instance] Console.live

variable (P) in
/-- Supply of consoles. -/
def Games : Prop :=
  ∀ {α : Type} (x : Desk P α), Nonempty (Console K T x)

variable {K T}

/-- Batch of lane tasks with common budget. -/
lemma Console.lanes {x : Desk P α} (c : Console K T x) {N : Type} [Fintype N]
    {budget : ℝ} {task : N → c.G.Scope → Prop}
    (h : ∀ i, c.G.Win (0.9 * budget) (task i)) (hb : 0 < budget) :
    ∃ (β : Type) (y : Desk P β) (r : β → c.G.Ω) (U : c.G.Scope),
      Step K T x y (c.base ∘ r) (Fintype.card N * budget) ∧
      (∀ i, task i U) ∧
      (∀ _ : N, ∀ v (s : Station K T y v), ∃ h, s.watch (r ∘ s.sym) h ∈ U) := by
  rcases isEmpty_or_nonempty N with empty|ne
  · obtain ⟨r,e⟩ := c.section_
    exact ⟨α,x,r,∅,by rw [e,Fintype.card_eq_zero,Nat.cast_zero,zero_mul]; exact Step.refl,
      isEmptyElim, isEmptyElim⟩
  obtain ⟨β,y,r,U,k,t,p⟩ := c.play (b := Fintype.card N * budget)
    (by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        cash [Fintype.card_pos (α := N)]) (Game.Win.batch h)
  exact ⟨β,y,r,U,k,t,fun _ => p⟩

end OAI.NumberTheory.RankCircuits.Sharp
