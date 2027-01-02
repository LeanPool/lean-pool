/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Probe.Ray

/-! # Test sheets probing dual submodules through generators -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

namespace Ray
variable (R : Ray P S) {h : ℝ}

omit [Fintype ι] in
lemma generators [Finite ι] (D : P.Pane) {X : Subspace P ι} (hx : D.floor ι ≤ X) :
    ∃ s : Finset (ι → P.R), ∀ Y : Subspace P ι, D.floor ι ≤ Y →
      (X ≤ Y ↔ ∀ r ∈ s, r ∈ Y) := by
  cases nonempty_fintype ι
  classical
  suffices ∃ s : Finset (ι → P.R), ∀ Y : Subspace P ι,
      X ≤ Y ↔ (D.floor ι ≤ Y ∧ ∀ r ∈ s, r ∈ Y) by
    obtain ⟨s,h⟩ := this
    exact ⟨s,fun Y k => by rw [h]; exact and_iff_right k⟩
  refine D.induct (fun A B => ∃ s : Finset (ι → P.R), ∀ Y : Subspace P ι,
    B ≤ Y ↔ (A ≤ Y ∧ ∀ r ∈ s, r ∈ Y)) (fun _ _ => ⟨∅,by simp⟩) ?_ le_rfl hx
  rintro A x B _ _ _ ⟨s,k⟩
  exact ⟨insert x s, fun Y => by rw [k, annex_le]; simp [and_assoc]⟩

/-- A finite generating set chosen for the submodule `D.floor ι ⊔ X`. -/
def gens (D : P.Pane) (X : Subspace P ι) :=
  (generators D (X := D.floor ι ⊔ X) le_sup_left).choose

/-- The sheet summing, over the chosen generators `r` of `X`, the probe of the tone of `x` at `r`.
-/
def radio (h : ℝ) (x : α → ι → ℤ) (X : Subspace P ι) : Sheet S p α :=
  ∑ r : (gens R.D X), Test.probe h R.label (P.tone x r.val)

lemma radio_pull {β : Type} (h : ℝ) (x : α → ι → ℤ) (X) (g : β → α) :
    (R.radio h x X).pull g = R.radio h (x ∘ g) X := by
  rw [radio, Test.sum_pull]; rfl

lemma radio_shift (h : ℝ) (x : α → ι → ℤ) (X) (e : ℝ) :
    (R.radio h x X).shift e = R.radio (h+e) x X := by
  rw [radio, Test.sum_shift]; rfl

lemma radio_bounded (h : ℝ) (x : α → ι → ℤ) (X) :
    (R.radio h x X).Bounded h := by simp [radio, Test.bounded_sum]

/-- The additive homomorphism `a ↦ P.tone (x a) r` induced by an additive family `x` of integer
vectors. -/
def toneHom [AddCommGroup α] (x : α →+ (ι → ℤ)) (r : ι → P.R) : α →+ Ainf p where
  toFun := P.tone x r
  map_zero' := by simp [tone,dotProduct]
  map_add' a b := by
    simp [tone,dotProduct,mul_add,Finset.sum_add_distrib]

lemma radio_additive [AddCommGroup α] (h : ℝ) (x : α →+ (ι → ℤ)) (X) :
    (R.radio h x X).Additive :=
  Test.additive_sum (fun r _ => Test.additive_probe (P := port S p) h R.label (toneHom x r.val))

variable {F : Type} [Field F] [NumberField F] {G : Setup F S}
  {C : Ctx G.flow} {v : FinEmb F p}

lemma checks [Flow.Laws G.flow] (fit : R.Fits h) (x : C.Ω → ι → ℤ) (X) :
    Checks C v (R.radio h x X) (fun w => X ≤ R.hears h w x) := by
  refine (Checks.sum fun r => Checks.probe).iff ?_
  intro w
  have g := R.hear_floor fit w x
  have e := (generators R.D (X := R.D.floor ι ⊔ X) le_sup_left).choose_spec _ g
  rw [sup_le_iff, and_iff_right g] at e
  rw [e, Subtype.forall]
  rfl

end Ray
end OAI.NumberTheory.RankCircuits.WPrism
