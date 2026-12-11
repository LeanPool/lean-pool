/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ClippedHullGrid
public import LeanPool.BlaschkeLebesgue.Certificates.ClippedHullSignSoundness

/-! # Assembly of the clipped-hull derivative cover

The computational premises are discharged only by the complete kernel suite.
-/

public noncomputable section

namespace BlaschkeLebesgue.Certificates.ClippedHull

open ClippedDifferential

/-- The sign conditions used to compare six edge contributions across radii. -/
@[expose] def EdgeSigns : Prop :=
  ∀ {R x : ℝ}, 60849 / 100000 ≤ R → R ^ 2 ≤ 3 / 8 → 23 / 25 ≤ x → x ≤ 1 →
    combinedDx R x < 0 ∧
    (∃ d, HasDerivAt (combinedDx R) d x ∧ d < 0) ∧
    (∃ d, HasDerivAt (fun t ↦ combinedDx t x) d R ∧ 0 < d)

/-- The regular clipped-hull baseline increases with radius. -/
@[expose] def BaselineSigns : Prop :=
  ∀ {R : ℝ}, 60849 / 100000 ≤ R → R ^ 2 ≤ 3 / 8 →
    ∃ d, HasDerivAt ClippedFormula.combinedBaseline d R ∧ 0 < d

end BlaschkeLebesgue.Certificates.ClippedHull
