/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23BundledGrouped054Genus1OrbitData

/-! # Candidate 23 bundled grouped 054 genus 1 orbit tiles 6

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23BundledGrouped054Genus1Q27OrbitsTile36 :
    finiteBoolTile candidate23BundledGrouped054Genus1Q27OrbitsTest 5 1152 = true := by
  decide +kernel

end Freely290
