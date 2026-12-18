/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.ComponentwiseIso
public import LeanPool.AbstractElementaryCategoricity.Section8.HullColorsFormula83
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Homogeneous finite hulls.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, "Homogeneous finite hulls", 3360): "The finite-arity extraction used
in Theorem 2.6 chooses compatible colors at all finite arities while retaining arbitrarily large
homogeneous samples." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated from a
trivially true support stub to a stage of the general `Template83G` (`Lemma83GeneralStages`). -/
theorem infra_83_homogeneous_hulls_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (_hTA : P.TiedAlongGeneral) (_hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) : Nonempty (Hulls83G SL) := by
  -- the model-independent colour extraction (`Hull83.tpB_coherent_colors_demand`), applied to
  -- the arbitrarily large admissible samples under the joint size/saturation demand
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): with the chart-slot formulas, by the formula form
  -- `Hull83.tpB_coherent_colors_formula2_demand` (ordinal-indexed samples)
  obtain ⟨c, hcW, hJ, hcoh, hθ, hρ⟩ :=
    Hull83.tpB_coherent_colors_formula2_demand SL.sat SL.slotθ SL.slotρ SL.large
  exact ⟨⟨c, fun n κ => (hcW n κ).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩, hcoh, hcW, hJ, hθ, hρ⟩⟩

end
end AEC
