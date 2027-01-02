/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.Pupil.Spin
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.Pupil.Spectrum

/-!
# Supply KernelAPI
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Pupil

instance : KernelAPI where
  scaled_nonneg := scaled_nonneg
  scaled_le_starBeta := scaled_le_starBeta
  scaled_anti := scaled_anti
  scaled_cont := scaled_cont
  scaled_cont_full := scaled_cont_full
  scaled_limit := scaled_limit
  beta_nonneg := beta_nonneg
  measurable_scaled := measurable_scaled
  measurable_kernel := measurable_kernel
  measurable_slice := measurable_slice
  measurable_betaSite := measurable_betaSite
  volume_site := volume_site
  flux_scale := flux_scale
  bose_split := bose_split
  flux_split := flux_split
  bose_integrableOn := bose_integrableOn
  bose_integrable := bose_integrable
  bose_PL0 := bose_PL0
  bose_PL := bose_PL
  lens_finite := lens_finite
  spectrum_finite := spectrum_finite
  spectrum_integrable := spectrum_integrable
  spectrum_star := spectrum_star
  spectrum_shift _ := spectrum_shift _ _ _
  bose_hinge u _ h := bose_hinge u h
  partition_full := partition_full
  partition_zero := partition_zero
  lens_mass := lens_mass
  bose_hom := bose_hom

end OAI.NumberTheory.HeckeWeil.Prism.Pupil
