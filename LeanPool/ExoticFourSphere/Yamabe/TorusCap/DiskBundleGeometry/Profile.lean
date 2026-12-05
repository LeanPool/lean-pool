/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.AlgebraData
import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.TaperCigarProfile

/-!
# Disk Bundle Geometry: Profile
-/

namespace ExoticFourSphere

namespace Yamabe.TorusCap.DiskBundleGeometry

open Surgery.Drilling.CigarProfile

public theorem profileIdentities : DiskBundle.ProfileBounds :=
  ⟨lenMer_pos, lenU_pos, lenV_pos, profile_spec, deriv_small, deriv_large, gauss_small,
    gauss_large, gauss_nonneg, gauss_pos, continuous_gauss, deriv2_profile⟩

end Yamabe.TorusCap.DiskBundleGeometry

end ExoticFourSphere
