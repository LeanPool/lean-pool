/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SolomonZeroDimension
public import LeanPool.TopologyByExample.Spaces.SolomonCovering

/-!
# The principal properties of Solomon's scattered space

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.SolomonScattered

/-- Solomon's space is Hausdorff. -/
theorem t2Space : T2Space SolomonScattered := inferInstance

/-- Solomon's space is completely regular. -/
theorem completelyRegularSpace : CompletelyRegularSpace SolomonScattered := inferInstance

/-- Solomon's space is scattered. -/
theorem scatteredSpace : ScatteredSpace SolomonScattered := inferInstance

/-- Solomon's space is totally separated. -/
theorem totallySeparatedSpace : TotallySeparatedSpace SolomonScattered := inferInstance

/-- Solomon's space is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ ZeroDimensionalSpace SolomonScattered :=
  Solomon.not_zeroDimensionalSpace

/-- Solomon's space is not normal. -/
theorem not_normalSpace : ¬ NormalSpace SolomonScattered := Solomon.not_normalSpace

/-- Solomon's space is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬ CountablyMetacompactSpace SolomonScattered :=
  Solomon.not_countablyMetacompactSpace

end TopologyByExample.SolomonScattered
