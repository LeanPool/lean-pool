/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SolomonScattered
public import LeanPool.TopologyByExample.Theorems.DispersionTail

/-!
# The dispersion tail over Solomon's scattered space

Applying `TopologyByExample.DispersionTail` to `TopologyByExample.SolomonScattered` produces a
ZFC example of a `T₀`, non-`T₁`, non-normal, strongly connected, scattered, non-countably
metacompact space with a closed dispersion point that is neither locally connected nor path
connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The dispersion tail over Solomon's scattered space. -/
abbrev DispersionTailSolomonScattered : Type := DispersionTail SolomonScattered

namespace DispersionTailSolomonScattered

/-- `DispersionTailSolomonScattered` is nonempty. -/
theorem nonempty : Nonempty DispersionTailSolomonScattered := inferInstance

/-- `DispersionTailSolomonScattered` is nontrivial. -/
theorem nontrivial : Nontrivial DispersionTailSolomonScattered := inferInstance

/-- `DispersionTailSolomonScattered` is `T₀`. -/
theorem t0Space : T0Space DispersionTailSolomonScattered := inferInstance

/-- `DispersionTailSolomonScattered` is not `T₁`. -/
theorem not_t1Space : ¬T1Space DispersionTailSolomonScattered := DispersionTail.not_t1Space

/-- `DispersionTailSolomonScattered` is not normal. -/
theorem not_normalSpace : ¬NormalSpace DispersionTailSolomonScattered :=
  DispersionTail.not_normalSpace

/-- `DispersionTailSolomonScattered` has a closed point. -/
theorem hasClosedPoint : HasClosedPoint DispersionTailSolomonScattered := inferInstance

/-- `DispersionTailSolomonScattered` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace DispersionTailSolomonScattered :=
  inferInstance

/-- `DispersionTailSolomonScattered` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint DispersionTailSolomonScattered := inferInstance

/-- `DispersionTailSolomonScattered` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace DispersionTailSolomonScattered :=
  DispersionTail.not_locallyConnectedSpace

/-- `DispersionTailSolomonScattered` is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace DispersionTailSolomonScattered :=
  DispersionTail.not_pathPreconnectedSpace

/-- `DispersionTailSolomonScattered` is scattered. -/
theorem scatteredSpace : ScatteredSpace DispersionTailSolomonScattered :=
  DispersionTail.scatteredSpace_iff.mpr SolomonScattered.scatteredSpace

/-- `DispersionTailSolomonScattered` is not countably metacompact. -/
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace DispersionTailSolomonScattered :=
  DispersionTail.not_countablyMetacompactSpace_of_not
    SolomonScattered.not_countablyMetacompactSpace

end DispersionTailSolomonScattered

end TopologyByExample
