/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
# Vocabulary for the converse of Proposition 10.7 (aec.tex 4078–4090)

- `JointAgree SD μ u v Zm Zn`: the joint diagrams `D^K(u, Z)` and `D^K(v, Z)` agree at every
  test size `ρ < μ` (aec.tex 4080: "every D^K(x_i, Z) equals D^K(x, Z)").
- `IsProductOverModel`: "successive free realizations in models containing all preceding
  entries" (aec.tex 4076) over a λ₀-model `A`, the witnessing models of size λ₀.
- `HasProductWithOverM0`: "x_j has product with Z over M₀" (aec.tex 4084), for a list whose
  entries realize copies of `p₀`: in a strong extension of the host the list is such a product
  over a λ₀-model containing `M₀` and `Z`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Joint diagrams `D^K(u, Z) = D^K(v, Z')` at every test size `ρ` with `ℵ₀ ≤ ρ < μ`. -/
def JointAgree {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) (μ : Cardinal.{u})
    {n : ℕ} {β : Type u} {M N : Model K.τ} (u : Fin n → M.carrier) (v : Fin n → N.carrier)
    (Zm : β → M.carrier) (Zn : β → N.carrier) : Prop :=
  ∀ ρ : Cardinal.{u}, aleph0 ≤ ρ → ρ < μ →
    ∀ (hj : #(Fin n ⊕ β) ≤ ρ) (hM : K.Mem M) (hN : K.Mem N)
      (h1 : SD.t ρ ≤ Model.card M) (h2 : SD.t ρ ≤ Model.card N),
      SD.same hj hM hN h1 h2 (Sum.elim u Zm) (Sum.elim v Zn)

theorem JointAgree.symm {K : AbstractElementaryClass.{u}} {SD : StableDiagram K}
    {μ : Cardinal.{u}} {n : ℕ} {β : Type u} {M N : Model K.τ} {u : Fin n → M.carrier}
    {v : Fin n → N.carrier} {Zm : β → M.carrier} {Zn : β → N.carrier}
    (h : JointAgree SD μ u v Zm Zn) : JointAgree SD μ v u Zn Zm := by
  intro ρ h0 hρ hj hN hM h2 h1
  exact SD.symm hj hM hN h1 h2 _ _ (h ρ h0 hρ hj hM hN h1 h2)

theorem JointAgree.trans {K : AbstractElementaryClass.{u}} {SD : StableDiagram K}
    {μ : Cardinal.{u}} {n : ℕ} {β : Type u} {M N Q : Model K.τ} {u : Fin n → M.carrier}
    {v : Fin n → N.carrier} {w : Fin n → Q.carrier} {Zm : β → M.carrier} {Zn : β → N.carrier}
    {Zq : β → Q.carrier} (hNm : K.Mem N)
    (hNc : ∀ ρ, aleph0 ≤ ρ → ρ < μ → SD.t ρ ≤ Model.card N)
    (h₁ : JointAgree SD μ u v Zm Zn) (h₂ : JointAgree SD μ v w Zn Zq) :
    JointAgree SD μ u w Zm Zq := by
  intro ρ h0 hρ hj hM hQ h1 h3
  exact SD.trans hj hM hNm hQ h1 (hNc ρ h0 hρ) h3 _ _ _
    (h₁ ρ h0 hρ hj hM hNm h1 (hNc ρ h0 hρ)) (h₂ ρ h0 hρ hj hNm hQ (hNc ρ h0 hρ) h3)

/-- A list `u` in `N` is a product of copies of `p₀` over the λ₀-model `A` (strong in `N` by
`a`, with its copy `fa` of `M₀`): its entries realize `p₀`, and each entry lies outside a
λ₀-model strong in `N` containing `A` and all preceding entries (aec.tex 4076: "A product can be
witnessed by successive free realizations in models containing all preceding entries"). -/
def IsProductOverModel {K : AbstractElementaryClass.{u}} (D : MinimalData K) {A N : Model K.τ}
    (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier N.carrier) (u : List N.carrier) : Prop :=
  (∀ x ∈ u, D.realizes N (a.comp fa) x) ∧
  ∀ i : Fin u.length,
    ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N.carrier)
      (b : Language.Embedding K.τ A.carrier M'.carrier),
      K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ Model.card M' = D.lam0 ∧
      (∀ x, k (b x) = a x) ∧
      (∀ j : Fin u.length, j < i → ∃ y, k y = u.get j) ∧
      ∀ y, k y ≠ u.get i

/-- "`u` has product with `Z` over `M₀`" for a list of copies of `p₀` (aec.tex 4084): in a strong
extension `N'` of the host `N ⊇ B`, `u` is a product of copies of `p₀` over a λ₀-model `A`
containing the copy of `M₀` and the test `Z ⊆ B`. -/
def HasProductWithOverM0 {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (B : PointedModel K D) {N : Model K.τ} (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (u : List N.carrier) {β : Type u} (Z : β → B.M.carrier) : Prop :=
  ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier) (A : Model K.τ)
    (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier N'.carrier),
    K.Mem N' ∧ K.Strong h ∧ K.Mem A ∧ K.Strong fa ∧ K.Strong a ∧ Model.card A = D.lam0 ∧
    (∀ m, a (fa m) = h (g (B.copy m))) ∧ (∀ z, ∃ y, a y = h (g (Z z))) ∧
    IsProductOverModel D fa a (u.map h)

/-- A closure-tail level above `ℵ₀` of the single-model data is a closed level. -/
theorem closedLevel_of_closureTail {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {T : Set Cardinal.{u}} {μ : Cardinal.{u}}
    (hμ : μ ∈ General.closureTail (singleModelDataOfCategorical K) T) (h0 : ℵ₀ < μ) :
    ClosedLevel K (singleModelDataOfCategorical K).E (singleModelDataOfCategorical K).D
      (singleModelDataOfCategorical K).g μ := by
  have hm := ((hμ.2.1 ℵ₀ le_rfl h0).1).1
  exact ClosedLevel.of_closurePoint (singleModelDataOfCategorical K).tester hm.1 hm.2

end
end AEC
