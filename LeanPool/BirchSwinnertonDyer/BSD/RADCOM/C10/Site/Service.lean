/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Calib
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Variation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Site.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.OfSky
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FullScale

/-!
# Existence of sites

Input: query laws, widths of kernels, calibrated volumes, first variation,
and regularity upgrade for endpoint inputs.
Output: positive-length pair intervals and their extensions to arbitrarily
many pairs, with common numerical output data, attaining any precision.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- The hypothesis that every kit with the required laws and calibration has sites. -/
public class SitesService : Prop where
  sites (s : Kit) [s.N.FullScale] [s.OfSky] [s.Calib]
    [s.Law] [s.FirstVar] [s.EndpointLaw] : s.HasSites

end OAI.NumberTheory.BSD.RADCOM.C10
