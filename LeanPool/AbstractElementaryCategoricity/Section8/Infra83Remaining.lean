/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83FromValues
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ValueIso
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ValuesGeneral

/-!
# Hole tip `infra_83_remaining`

Lemma 8.3: evaluate the doubled template, then read the marked-pair presentation off
those values.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Lemma 8.3 (aec.tex 3339). REPAIR OF STUB DECOMPOSITION (Dec 8 night): take Lemma 8.2's class
of same-level pair isomorphisms (`infra_83_value_iso`), evaluate the template inside it
(`infra_83_values_general`, "on a further class of sufficiently closed eligible levels"), and
read the arrows and isomorphisms off (`infra_83_from_values`). The standing hypotheses of Lemma 8.2
(`[CategoricalUnbounded K]`, `hTA`, `hcompIso`, `hElig`) are threaded. -/
theorem infra_83_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma83Conclusion W P := by
  obtain ⟨T', hT', hIso⟩ := infra_83_value_iso W P hpack harr hiso hcompIso hElig W.eligible hElig
  obtain ⟨F, T, hT, hTT', val, eX, eY, hV⟩ :=
    infra_83_values_general W P hpack harr hfix hiso hTA hcompIso hElig T' (hT'.trans hElig)
  exact infra_83_from_values W P hpack harr hiso F T val eX eY hV hT
    (fun M N hM hMN => hIso M N (hTT' hM) hMN)

end
end AEC
