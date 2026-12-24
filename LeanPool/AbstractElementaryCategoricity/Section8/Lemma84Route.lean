/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sStripEmbed

/-!
Shared statements of the Lemma 8.4 proof steps (aec.tex 3407–3417).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A questioned tuple from `C`, included over `A` in a level-`ν` subobject (aec.tex 3407). -/
def Infra84Subobject {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible},
    ν ≤ μ →
    ∀ (C : W.Object μ hμ) (A : W.Object ν hν)
      (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ C)),
      W.permitted (X := A) (Y := C) f →
      ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem hμ C)),
        #ι ≤ ν →
        ∃ (V : W.Object ν hν)
          (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hν V))
          (j : SystemArrow K S (W.asSystem hν V) (W.asSystem hμ C)),
          W.permitted (X := A) (Y := V) i ∧
          W.permitted (X := V) (Y := C) j ∧
          SystemArrow.comp i j = f ∧
          ∀ a, ∃ y : Occurrence K S (W.asSystem hν V),
            t a = ⟨y.1, j.onVertex y.1 y.2⟩

/-- Append a strip to a well-order of size `ν`, retaining size `ν` (aec.tex 3407). -/
def Infra84Strip : Prop :=
  ∀ (J : Type u) [LinearOrder J] [Nonempty J] {ν : Cardinal.{u}},
    ℵ₀ ≤ ν → #J = ν →
    ∃ F : Type u, ∃ _ : LinearOrder F, ∃ _ : Nonempty F, ∃ _ : J ↪o F, #F = ν

/-- The presentation-invariant strip embeds a same-level extension of `G(J)` into `G(J ⊕ₗ F)`
over `G(J)` (aec.tex 3407, 2761). -/
def Infra84Embed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  ∀ (T5 : Set Cardinal.{u}) (_hT5 : EligibleSubclass W.eligible T5),
    ∃ TT : Infra72TestingTail W T5,
      ∀ {ν : Cardinal.{u}} (_hνT : ν ∈ TT.T) (hν : ν ∈ W.eligible)
        (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J]
        (hJ : #J = ν) (hJp : #(stripAppend J (RetFiber ν)) = ν)
        (B : W.Object ν hν)
        (f : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hν B)),
        W.permitted (X := TT.N.pres hν J hJ) (Y := B) f →
        ∃ g : SystemArrow K S (W.asSystem hν B)
            (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp)),
          W.permitted (X := B) (Y := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) g ∧
          ∀ v x, g.onVertex v (f.onVertex v (TT.N.e hν J hJ v x)) =
            TT.N.e hν (stripAppend J (RetFiber ν)) hJp v
              ((W.template.onOrder (stripInl J (RetFiber ν))).onVertex v x)

/-- Corollary 6.7 (aec.tex 2664, 3407): a level-`ν` extension embeds over its base into a
level-`μ` object. -/
def Infra84Cor67 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  ∀ (T5 : Set Cardinal.{u}) (_hT5 : EligibleSubclass W.eligible T5),
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T →
        ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν < μ →
        ∀ (A B : W.Object ν hν) (N : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
          (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N)),
          W.permitted (X := A) (Y := B) f → W.permitted (X := A) (Y := N) i →
          ∃ g : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ N),
            W.permitted (X := B) (Y := N) g ∧ SystemArrow.comp f g = i

/-- Proposition 6.3's bound, with `ν` closed under it (aec.tex 2606, 3415, 3417). -/
def Infra84Bound {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  ∀ (T5 : Set Cardinal.{u}) (_hT5 : EligibleSubclass W.eligible T5),
    ∃ g : Cardinal.{u} → Cardinal.{u}, ∃ T, ∃ _ : Tail W.eligible T,
      T ⊆ T5 ∧ ∀ μ ∈ T, ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ

end
end AEC
