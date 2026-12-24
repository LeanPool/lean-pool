/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Equiv.Sum

/-!
# Splitting the optional principal indices

This equivalence lists the forced and nonselected optional sites first,
followed by the selected optional sites.
-/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

/-- The whole index type split into the complement and the selected optional sites. -/
def optionalPrincipalEquiv (β : Type*) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (A : Finset γ) : (β ⊕ (Finset.univ \ A : Finset γ)) ⊕ A ≃ β ⊕ γ :=
  (Equiv.sumAssoc β (Finset.univ \ A : Finset γ) A).trans
    ((Equiv.refl β).sumCongr
      (((Equiv.subtypeEquivRight
        (fun a : γ => by simp) : (Finset.univ \ A : Finset γ) ≃ {a // a ∉ A}).sumCongr
        (Equiv.refl A)).trans ((Equiv.sumComm {a // a ∉ A} A).trans
          (Equiv.sumCompl (fun a : γ => a ∈ A)))))

@[simp] theorem optionalPrincipalEquiv_inl_inl (β : Type*) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (A : Finset γ) (b : β) :
    optionalPrincipalEquiv β A (Sum.inl (Sum.inl b)) = Sum.inl b := rfl

@[simp] theorem optionalPrincipalEquiv_inl_inr (β : Type*) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (A : Finset γ) (a : (Finset.univ \ A : Finset γ)) :
    optionalPrincipalEquiv β A (Sum.inl (Sum.inr a)) = Sum.inr a.val := rfl

@[simp] theorem optionalPrincipalEquiv_inr (β : Type*) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (A : Finset γ) (a : A) :
    optionalPrincipalEquiv β A (Sum.inr a) = Sum.inr a.val := rfl

end KPZDirectedLandscape.TASEP
