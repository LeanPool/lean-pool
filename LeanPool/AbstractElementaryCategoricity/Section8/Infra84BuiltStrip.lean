/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sStripEmbed

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:409-422
- step: Append a strip to H and take the pair-template value at H'.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (aec.tex 3407): "Present (A, U, b) as F^b(H) on a well-order of size ν. ... Append a
universal strip to H, retaining size ν, to obtain H'." The value `(A_{H'}, U_{H'}, b_{H'})` is a
marked pair. The template arrow induced by `H ↪o H'` (`Lemma83Conclusion`, order-embedding
clause) puts `U_H` inside `U_{H'}` over `A_H → A_{H'}` and carries `b` to `b_{H'}`.
`H'` is `H` followed by the universal strip. This is not the joint-type comparison. -/
theorem infra_84_built_strip {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (D : Lemma83Data W P) (_hstrip : Infra84Strip) (F : Infra84Frame W P)
    (hν : F.ν ∈ D.T) (hM : F.M.μ ∈ D.T) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I)
      (hI : #I ∈ D.T), #I = F.ν ∧
      ∃ (pres : MarkedArrow K S W P F.M (D.val I hI)),
        (∀ v, Function.Bijective (pres.onX.onVertex v)) ∧
        (∀ v, Function.Bijective (pres.onY.onVertex v)) ∧
        ∃ (_ : WellFoundedLT (stripAppend I (RetFiber F.M.μ))),
          ∃ (hI' : #(stripAppend I (RetFiber F.M.μ)) ∈ D.T),
            #(stripAppend I (RetFiber F.M.μ)) = F.ν ∧
            ∃ (step : MarkedArrow K S W P (D.val I hI)
                (D.val (stripAppend I (RetFiber F.M.μ)) hI')),
              (∀ v x, step.onX.onVertex v (D.eX I hI v x) =
                D.eX (stripAppend I (RetFiber F.M.μ)) hI' v
                  ((D.template.onOrder (stripInl I (RetFiber F.M.μ))).onVertex (Sum.inl v) x)) ∧
              ∀ v x, step.onY.onVertex v (D.eY I hI v x) =
                D.eY (stripAppend I (RetFiber F.M.μ)) hI' v
                  ((D.template.onOrder (stripInl I (RetFiber F.M.μ))).onVertex (Sum.inr v) x) := by
  obtain ⟨I, linI, wfI, neI, hI, hcard, pres, hbx, hby⟩ := D.present F.M hM
  let := linI
  let := wfI
  let := neI
  have hcardν : #I = F.ν := hcard.trans F.hM
  have hinf : ℵ₀ ≤ F.M.μ := W.eligible_infinite _ F.M.hμ
  have hcardM : #I = F.M.μ := hcard
  have : WellFoundedLT (RetFiber F.M.μ) := inferInstance
  have : WellFoundedLT (stripAppend I (RetFiber F.M.μ)) := inferInstance
  have : Nonempty (stripAppend I (RetFiber F.M.μ)) :=
    stripAppend_nonempty I (RetFiber F.M.μ)
  have hcard' : #(stripAppend I (RetFiber F.M.μ)) = F.ν :=
    (stripAppend_card hinf hcardM).trans F.hM
  have hI' : #(stripAppend I (RetFiber F.M.μ)) ∈ D.T := hcard'.symm ▸ hν
  refine ⟨I, linI, wfI, neI, hI, hcardν, pres, hbx, hby, ?_, hI', hcard', ?_⟩
  · exact inferInstance
  · exact @Lemma83Data.arrows K S W P D I (stripAppend I (RetFiber F.M.μ))
      linI wfI neI inferInstance inferInstance inferInstance
      (stripInl I (RetFiber F.M.μ)) hI hI'

end
end AEC
