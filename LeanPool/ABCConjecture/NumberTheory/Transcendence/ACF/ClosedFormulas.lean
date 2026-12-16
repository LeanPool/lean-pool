/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.ACF.Defs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Exact
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.GaloisSpec
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.MvPolynomial

/-! # Decision of closed formulas in algebraically closed fields -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.ACF

open Effective MvPolynomial

/-- Evaluate a coefficient symbol as its algebraic number and replace variable symbols by zero.
-/
def closedVal : Symbols → qbar := Sum.elim id (fun _ => 0)

lemma interp_emb_zero {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K) :
    interp (World.emb ι) (fun _ => 0) = ι ∘ closedVal := by
  funext s
  cases s
  · rfl
  · exact (map_zero _).symm

lemma holds_map_iff {I K L : Type} [CommRing K] [CommRing L] (φ : Formula I)
    (v : I → K) (ι : K →+* L) (h : Function.Injective ι) :
    holds φ (ι ∘ v) ↔ holds φ v := by
  have e (f : MvPolynomial I ℤ) : aeval (ι ∘ v) f = ι (aeval v f) := by
    exact (comp_aeval_apply v (ι.toIntAlgHom) f).symm
  simp only [holds, ne_eq, e, map_eq_zero_iff ι h]


lemma holds_interp_emb {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K)
    (φ : Formula Symbols) :
    holds φ (interp (World.emb ι) (fun _ => 0)) ↔ holds φ closedVal := by
  rw [interp_emb_zero]
  exact holds_map_iff φ _ ι ι.injective

namespace Closed


@[effect] lemma eff_closedVal : Eff closedVal := by
  unfold closedVal
  eff

lemma decide {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K) :
    Can (ALL P : Prop, desc (World.emb ι) P ⟶ₑ getE P) := by
  eff_intro P h
  eff_change FIND φ : Formula Symbols, ∀ x, (Scene.empty (World.emb ι)).accepts x →
    (holds φ (interp (World.emb ι) x) ↔ P) at h
  eff_obtain φ hφ := h
  eff_via holds φ closedVal
  · unfold holds
    eff
  · rw [← holds_interp_emb ι, hφ _ (fun i => Fin.elim0 i)]

end Closed
end OAI.NumberTheory.Transcendence.ACF
