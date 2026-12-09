/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakKAM.Extension
public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakKAM.ExtensionNorm

/-! # Part 11a, finite measure: prefixes of extension chains

A prefix of an extension chain contains the same compact sets and frequency increments at the
stages it retains. This allows one cutoff sequence to serve all prefixes.
-/

@[expose] public noncomputable section
open Set Real MeasureTheory Filter Function
open scoped BigOperators Topology
namespace KAM.Planetary
open KAM KAM.Kepler
variable {n μ : ℕ} {t C₁ : ℝ}

theorem SelectionExtensionChain.mono {d : SelectionData n} {a : SelectionSchedule n}
    {c : SelectionChain n} {ν j : ℕ} (hc : SelectionExtensionChain d a c ν) (hj : j ≤ ν) :
    SelectionExtensionChain d a c j where
  initial := hc.initial
  compact i hi := hc.compact i (hi.trans hj)
  nonempty i hi := hc.nonempty i (hi.trans hj)
  nested i hi := hc.nested i (lt_of_lt_of_le hi hj)
  holomorphic i hi := hc.holomorphic i (lt_of_lt_of_le hi hj)
  real i hi := hc.real i (lt_of_lt_of_le hi hj)
  bound i hi := hc.bound i (lt_of_lt_of_le hi hj)

end KAM.Planetary
