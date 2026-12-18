/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82FiniteRealization
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans

/-!
# Lemma 8.3, "Removing the arity restriction": shared definitions

aec.tex 3387-3393. The level properties used by the step (`RemoveArityLevels83`) and the
vertex-witness cover of an exhausting list (`StageCover83`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): split of `infra_83_remove_arity_general`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Transitivity of same-level Galois types at the level `μ` (the conclusion of
`infra_79s_galois_trans` at `ν = l = μ`). -/
def GaloisTransAt83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) : Prop :=
  ∀ (X : W.Object μ hμ) (p r1 r2 : TupleOver K S W hμ X) {I : Type u}
    (e0 : p.idx ≃ I) (e1 : r1.idx ≃ I) (e2 : r2.idx ≃ I),
    r1.ν = μ → p.ν ≤ μ → r2.ν ≤ μ → #I < μ →
    SameGaloisType p r1 e0 e1 → SameGaloisType r1 r2 e1 e2 → SameGaloisType p r2 e0 e2

/-- **The levels of the arity-removal step** (3363 "Let H be a well-order of a sufficiently
closed input size λ"): countable cofinality (3388 "Choose nested bounded lists exhausting Y_H in
countably many steps"), all-dominated realizations of finite types over any base (the finite clause
of Theorem 7.9 behind Lemma 8.2's existence, `infra_82_finite_realization`; 3387 "Let V be
all-dominated over X_H + b', with b' of the prescribed type"), and transitivity of Galois types at
the level (used to compare types through the arrow `Y_H → V`). -/
def RemoveArityLevels83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_P : StationaryPrescription K S W) (T : Set Cardinal.{u}) : Prop :=
  (∀ μ ∈ T, Ordinal.cof μ.ord = ℵ₀) ∧
  (∀ μ (hμ : μ ∈ W.eligible), μ ∈ T → ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X),
    p.ν = μ → Finite p.idx →
    ∃ (Y : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
      (hf : W.permitted (X := X) (Y := Y) f) (b : p.idx → Occurrence K S (W.asSystem hμ Y)),
      AllDominated f hf p.idx b ∧ SameGaloisType p (asTuple f hf b) (Equiv.refl _) (Equiv.refl _)) ∧
  (∀ μ (hμ : μ ∈ W.eligible), μ ∈ T → GaloisTransAt83 W μ hμ)


/-- The arity-removal levels inside any eligible subclass: the finite-realization class
(`infra_82_finite_realization`), Galois transitivity (`infra_79s_galois_trans`) and countable
cofinality (`EligibleSubclass.countableCofinality`). -/
theorem RemoveArityLevels83.exists {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso) (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, EligibleSubclass R T ∧ RemoveArityLevels83 W P T := by
  obtain ⟨T1, hE1, h1⟩ := infra_82_finite_realization W P hpack harr hiso R hR
  have hT1W : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hE1 hR
  obtain ⟨T2, hE2, h2⟩ := infra_79s_galois_trans W hpack T1 hT1W
  refine ⟨{μ ∈ T2 | Ordinal.cof μ.ord = ℵ₀}, (EligibleSubclass.trans hE2 hE1).countableCofinality,
    fun μ hμ => hμ.2, fun μ hμ hμT X p hp hfin => h1 μ (hE2.1 hμT.1) X p hp hfin, ?_⟩
  intro μ hμ hμT X p r1 r2 I e0 e1 e2 hr1 hp hr2 hI ha hb
  exact h2 μ μ hμT.1 hμT.1 hμ hμ le_rfl X p r1 r2 e0 e1 e2 hr1 hp hr2 hI ha hb

/-- **Vertex witness models inside an exhausting list** (3390 "Include also full enumerations of
small vertex witness models for finite index sets in the corresponding bounded part of H"; 3392
"The included vertex witness models give strongness of the union map"): each vertex of `Y` has a
directed cover by strong models (a `StrongCover83` of the identity), each enumerated inside one
stage of the list `c`. -/
def StageCover83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {Y : SystemObject K S}
    {α : ℕ → Type u} (c : ∀ n, α n → Occurrence K S Y) : Prop :=
  ∀ v, ∃ (Sys : DirectedSystem K.τ) (g : ∀ j, (Sys.obj j).carrier ↪[K.τ] (Y.obj v).carrier),
    (∀ j, K.Mem (Sys.obj j)) ∧ (∀ {j k} (hjk : Sys.rel j k), K.Strong (Sys.map hjk)) ∧
    (∀ j, K.Strong (g j)) ∧ (∀ {j k} (hjk : Sys.rel j k), (g k).comp (Sys.map hjk) = g j) ∧
    (∀ a, ∃ j y, g j y = a) ∧
    ∀ j, ∃ n, ∀ y, ∃ i, c n i = ⟨v, g j y⟩

end
end AEC
