/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralLemma7Part2Mixed

/-!
- result: Lemma 7.2 (same-level and mixed), at every bound below the level
- source: source/openai-tex/build/sections/08-marked-increments.tex:391
- step: One tail on which Lemma 7.2 applies for every infinite σ below the level.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Same-level Lemma 7.2 at one level `μ`, for tuples of size at most `σ`
(aec.tex 3103, the free-lift clause, and aec.tex 3119, the same isolating fragment).
The index split is `u ⊕ c`, the shape used for `tp(b, u)`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the conclusion is the pair
`isolation_free` and `isolation_restrict` from `general_lemma_7_2`
(`GeneralPackage.lean`). `isolation_free` does not use `#q.idx ≤ σ`. -/
def Lemma72SameLevel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (σ μ : Cardinal.{u}) : Prop :=
  ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
    (q : TupleOver K S W hμ A) {uIdx cIdx : Type u}
    (e : q.idx ≃ uIdx ⊕ cIdx),
    q.ν = μ → #q.idx ≤ σ → #q.idx < μ →
    IsRelativelyIsolated q e →
    ∀ (B : W.Object μ hμ)
      (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
      (hf : W.permitted (X := A) (Y := B) f)
      (qB : TupleOver K S W hμ B) (eB : q.idx ≃ qB.idx),
      qB.ν = μ →
      SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
      IsFreeLift (q.marginal e) (qB.marginal (eB.symm.trans e)) f hf (Equiv.refl uIdx) →
      IsFreeLift q qB f hf eB ∧
        ∃ (wι : Type u) (Z : wι → Occurrence K S (W.asSystem hμ A)),
          IsIsolatingFragment q e Z ∧
            General.IsRestrictIsolatingFragment f hf qB (eB.symm.trans e)
              (General.pushParams f Z)

/-- Mixed Lemma 7.2 for bases at `ν ≤ μ`, tuples of size at most `σ` below `ν`
(aec.tex 3119). -/
def Lemma72Mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (σ ν μ : Cardinal.{u}) : Prop :=
  ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible)
    (A : W.Object ν hν) (B : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    {wι : Type u} (Z : wι → Occurrence K S (W.asSystem hν A)),
    ν ≤ μ → #q.idx ≤ σ → #q.idx < ν → q.ν = ν → qB.ν = μ →
    IsIsolatingFragment q e Z →
    SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
    General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
      (Equiv.refl uIdx) →
    General.IsTiedFreeMixed f q qB eB


end
end AEC
