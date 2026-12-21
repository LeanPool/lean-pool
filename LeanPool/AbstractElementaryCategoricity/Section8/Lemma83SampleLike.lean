/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83PairDemandM
public import LeanPool.AbstractElementaryCategoricity.Section8.HullColorsFormula83

/-!
# Lemma 8.3 for the Prop 5.6 scheme: sample-like admitted structures and `X_H = F(J_H)`

The admitted class is strengthened from "LS-closed" to "LS-closed and sample-like": the
structure is identified by a bijection `g` with some `E(J⁺)` so that `X = E(emb)(E(J))` is
closed under the `X`-language, sets closed under the `X`-language meet `X` in `F` of their
chart, and the `X`-chart relation names the chart points.  The colors record that the
`J`-coordinates are chart points, so in every witness sample the `X`-hull of the
`J`-coordinates is exactly `F(J_H)`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The `X`-language funMap of a `pairLangM3`-structure. -/
abbrev xFun (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    {k : ℕ} (f : (LS83.pairLangR E).Functions k) (x : Fin k → N) : N :=
  @Structure.funMap _ _ (((psiM E n).comp (chiM E n)).reduct N) k f x

/-- The `τ`-reduct map of the marked full language. -/
abbrev tauRed (E : OrderPresentation K) (n : ℕ) : K.τ →ᴸ LS83.pairLangM3 E n :=
  ((psiM E n).comp (chiM E n)).comp ((LS83.pairInlR E).comp (LS83.lsInl K))

/-- **Sample-like structures** (for the `X`-sort). -/
def XSampleLike (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  ∃ (J Jp : Type u) (_ : LinearOrder J) (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp)
    (emb : J ↪o Jp) (g : N ≃ (E.obj Jp).carrier),
    (∀ {k} (f : (LS83.pairLangR E).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range (E.map emb)) → g (xFun E n f x) ∈ Set.range (E.map emb)) ∧
    (∀ (T : Set (E.obj Jp).carrier) [Nonempty (Lab83.chart emb T)],
      (∀ {k} (f : (LS83.pairLangR E).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
        g (xFun E n f x) ∈ T) →
      T ∩ Set.range (E.map emb) = Set.range (E.map (Lab83.chartEmb emb T))) ∧
    (∀ x, chartXM E n x ↔ ∃ j, E.skeleton (emb j) = g x) ∧
    (∀ {k} (f : K.τ.Functions k) (x : Fin k → N),
      g (@Structure.funMap _ _ ((tauRed E n).reduct N) k f x) = Structure.funMap f (g ∘ x)) ∧
    (∀ {k} (r : K.τ.Relations k) (x : Fin k → N),
      (@Structure.RelMap _ _ ((tauRed E n).reduct N) k r x ↔ Structure.RelMap r (g ∘ x))) ∧
    (∀ x y, chartLtXM E n x y ↔
      ∃ j j', j < j' ∧ E.skeleton (emb j) = g x ∧ E.skeleton (emb j') = g y) ∧
    ∀ {m} (a : (Lab83.labLang E).Functions m) (y : Fin m → N),
      (∀ i, g (y i) ∈ Set.range (E.map emb)) →
        g (xFun E n (Sum.inl (Sum.inr a)) y) = Lab83.labFun a (g ∘ y)


/-- The coordinate formulas: `J`-coordinates are `X`-chart points, `Z`-coordinates are
`Y`-chart points, `W`-coordinates are `L`-chart points that are not `X`-chart points (`L = F(J +
W)`,
`W` the complement of `J`: paper, "`L_H = F(J_H + W_H)`"). -/
def thetaM (E : OrderPresentation K) (n : ℕ) : Fin 3 → (LS83.pairLangM3 E n).Formula (Fin 1) :=
  ![Relations.formula₁ (Sum.inr (Sum.inl ⟨⟨0⟩, rfl⟩)) (Term.var 0),
    Relations.formula₁ (Sum.inr (Sum.inl ⟨⟨1⟩, rfl⟩)) (Term.var 0),
    (Relations.formula₁ (Sum.inr (Sum.inl ⟨⟨2⟩, rfl⟩)) (Term.var 0)) ⊓
      ∼(Relations.formula₁ (Sum.inr (Sum.inl ⟨⟨0⟩, rfl⟩)) (Term.var 0))]


/-- The strengthened admitted class: LS-closed and sample-like. -/
abbrev pairMAdmittedS (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  pairMAdmitted E n N ∧ XSampleLike E n N


end AEC

namespace AEC

variable {K : AbstractElementaryClass.{u}}


end AEC
