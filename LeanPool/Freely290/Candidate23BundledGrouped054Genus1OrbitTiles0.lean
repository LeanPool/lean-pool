/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23BundledGrouped054Genus1OrbitData

/-! # Candidate 23 bundled grouped 054 genus 1 orbit tiles 0

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23BundledGrouped054Genus1Q27OrbitsTile0 :
    finiteBoolTile candidate23BundledGrouped054Genus1Q27OrbitsTest 5 0 = true := by
  decide +kernel
theorem candidate23BundledGrouped054Genus1Q27OrbitsTile1 :
    finiteBoolTile candidate23BundledGrouped054Genus1Q27OrbitsTest 5 32 = true := by
  decide +kernel
theorem candidate23BundledGrouped054Genus1Q27OrbitsTile2 :
    finiteBoolTile candidate23BundledGrouped054Genus1Q27OrbitsTest 5 64 = true := by
  decide +kernel
theorem candidate23BundledGrouped054Genus1Q27OrbitsTile3 :
    finiteBoolTile candidate23BundledGrouped054Genus1Q27OrbitsTest 5 96 = true := by
  decide +kernel
theorem candidate23BundledGrouped054Genus1Q27OrbitsTile4 :
    finiteBoolTile candidate23BundledGrouped054Genus1Q27OrbitsTest 5 128 = true := by
  decide +kernel
theorem candidate23BundledGrouped054Genus1Q27OrbitsTile5 :
    finiteBoolTile candidate23BundledGrouped054Genus1Q27OrbitsTest 5 160 = true := by
  decide +kernel

end Freely290
