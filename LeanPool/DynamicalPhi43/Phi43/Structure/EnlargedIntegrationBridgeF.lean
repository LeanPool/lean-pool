/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.Phi43.Structure.EnlargedIntegrationExtensionF
public import LeanPool.DynamicalPhi43.RegularityStructures.Abstract.IntExt.OldSymbols

/-!
# The concrete integration bridge for the enlarged Φ⁴₃ structure

The planted completion is presented both by the explicit coordinate map
`phi43IntegrationF` and by the abstract `IntExt.intExt` construction.  This
module records their equality and names the lifted integration sector used by
the abstract model-extension API.  The structural integration axiom on the
larger Xi-free block is supplied by `EnlargedIntegrationAxiomsF`.

Hairer [Hai14, Definition 5.7, Theorem 5.14].
-/

@[expose] public noncomputable section

namespace RegularityStructures.Phi43

/-- The old integration sector lifted into the planted completion. -/
def phi43IntegrationSectorF : Submodule ℝ (SymbolF → ℝ) :=
  IntExt.liftedSector SymbolF.old phi43IntegrationSector phi43PlantD

theorem phi43IntegrationExtensionF_intExt_on_sector
    {a : SymbolF → ℝ} (ha : a ∈ phi43IntegrationSectorF) :
    IntExt.intExt SymbolF.old phi43PlantNew phi43PlantD phi43AbstractIntegration a =
      phi43IntegrationF a := by
  obtain ⟨v, _, hva⟩ := Submodule.mem_map.1 ha
  rw [← hva]
  simpa only [phi43OldEmbF_eq_liftOld] using phi43IntegrationExtension_old_bridge v

end RegularityStructures.Phi43

end
