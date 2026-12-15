/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.Phi43.BPHZ.ProductIPsiPsiBound
public import LeanPool.DynamicalPhi43.Phi43.BPHZ.ProductIPsiPsiSubBound
public import LeanPool.DynamicalPhi43.Phi43.BPHZ.ProductIPsiPsiSqSubBound

/-!
# The product moments (`I(Ψ)Ψ`, `I(Ψ)Ψ²`)

Aggregator for `regPi_iPsiPsi_lintegral_enorm_pow_le`, `regPi_iPsiPsiSq_lintegral_enorm_pow_le`,
`regPi_iPsiPsi_sub_lintegral_enorm_pow_le` and `regPi_iPsiPsiSq_sub_lintegral_enorm_pow_le`, the
four product families of `BphzCauchyMoments`.
-/
