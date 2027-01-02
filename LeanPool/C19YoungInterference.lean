/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19YoungInterference.Causality
public import LeanPool.C19YoungInterference.OutgoingScreen
public import LeanPool.C19YoungInterference.Propagation
public import LeanPool.C19YoungInterference.ScreenWitness
public import LeanPool.C19YoungInterference.HelmholtzComparison

/-!
# Local Young interference on the C19 lattice

Source: url:https://github.com/gpartin/LeanYoungInterferenceDerivation/tree/2c317021fdc68409bb4e099621270bee611c219a
Authors: G. D. Partin
Status: verified
Main declarations: `YoungInterference.ScreenWitness.live_controls`,
  `YoungInterference.OutgoingScreen.screen_family`, `YoungInterference.OutgoingScreen.far_family`,
  `YoungInterference.HelmholtzComparison.outgoing_tone_eq_helmholtz`,
  `YoungInterference.HelmholtzComparison.pair_tone_eq_helmholtz`,
  `YoungInterference.HelmholtzComparison.kernel_screen_power_eq_native`,
  `YoungInterference.HelmholtzComparison.native_screen_family_helmholtz`,
  `YoungInterference.HelmholtzComparison.kernel_screen_midline_controls`
Tags: mathematical-physics, lattice-waves, wave-optics
MSC: 78A05, 65M12
-/
