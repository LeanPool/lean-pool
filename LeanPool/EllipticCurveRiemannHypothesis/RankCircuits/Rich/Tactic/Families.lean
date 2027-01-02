/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Tactic.Primitives
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Tokens

/-! # Richness of families in subtypes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

attribute [rich_pred] Richly
attribute [rich_pull] Richly.pull
attribute [rich_legal] Richly.legal

attribute [rich] TokenRack.rich

universe u
variable {I : Obj.{3}}
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]
variable {p : ∀ i, α i → Prop}

@[rich] theorem Richly.subtype {x : ∀ i, α i} (hx : Richly x) (h : ∀ i, p i (x i)) :
    Richly (fun i => (⟨x i,h i⟩ : Subtype (p i))) := ⟨hx.legal,hx.live⟩

@[rich] theorem Richly.subtype_val {x : ∀ i, Subtype (p i)} (hx : Richly x) :
    Richly (fun i => (x i).val) := ⟨hx.legal,hx.live⟩

@[rich 50] theorem Richly.of_subtype_val {x : ∀ i, Subtype (p i)}
    (h : Richly (fun i => (x i).val)) :
    Richly x := ⟨h.legal,h.live⟩

end OAI.NumberTheory.RankCircuits.NSA
