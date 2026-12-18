/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83OrderArrows

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Order embeddings give the componentwise arrows of Definition 8.1, also between such levels.
- excerpt: Order embeddings give the componentwise arrows of Definition 8.1, also between such
  levels. Every marked pair at a level is isomorphic to a value of this template of that size.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Lemma 8.3, second and third sentences (aec.tex 3339), from the values bundle.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): takes the values bundle
`Lemma83Values` (instead of only `(val I).μ = #I`) and the same-level pair isomorphisms on `T`
(`infra_83_value_iso`); clause (2) is `infra_83_order_arrows`, clause (3) takes the value at the
well-order `M.μ.ord.ToType` of size `M.μ`. -/
theorem infra_83_from_values {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (F : TermTemplate K S.doubled) (T : Set Cardinal.{u})
    (val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        #I ∈ T → MarkedPair K S W P)
    (eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier)
    (eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier)
    (hV : Lemma83Values W P F T val eX eY)
    (hT : Tail W.eligible T)
    (hIso : ∀ M N : MarkedPair K S W P, M.μ ∈ T → M.μ = N.μ →
      ∃ arr : MarkedArrow K S W P M N,
        (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
        ∀ v, Function.Bijective (arr.onY.onVertex v)) :
    Lemma83Conclusion W P := by
  classical
  refine ⟨F, T, hT, val, eX, eY, hV.1,
    infra_83_order_arrows W P hpack harr hiso F T val eX eY hV, fun M hM => ?_⟩
  have hinf : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hcard : #(M.μ.ord.ToType) = M.μ := Cardinal.mk_ord_toType M.μ
  have : Nonempty (M.μ.ord.ToType) := by
    rw [← Cardinal.mk_ne_zero_iff, hcard]
    exact (Cardinal.aleph0_pos.trans_le hinf).ne'
  have hI : #(M.μ.ord.ToType) ∈ T := by rw [hcard]; exact hM
  refine ⟨M.μ.ord.ToType, inferInstance, inferInstance, inferInstance, hI, hcard, ?_⟩
  have hlev : M.μ = (val _ hI).μ := ((hV.1 _ hI).1.trans hcard).symm
  exact hIso M (val _ hI) hM hlev

end
end AEC
