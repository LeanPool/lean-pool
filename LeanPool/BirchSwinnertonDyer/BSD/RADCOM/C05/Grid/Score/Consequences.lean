/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Scales
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Sections
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Rigidity
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Cat.TestOps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Balanced
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Score
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Detection
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Sections.Consequences

/-! # Consequences of `ScoreDetection` -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

variable {T : Tower} {C : Sheet} {k : Kinds}
variable {s t : Shape k} {W : Grid T C} {m : ℝ}
variable {F P Q : Face} {A B : HMat ℕ}

open scoped Classical in
theorem ScoreTest.Balanced.detect {S : ScoreTest}
    (v : S.Balanced s) (T : Tower) [T.Laws]
    [C.Length] [C.Complete] [C.HonestMeets] [C.Ab]
    [C.Linear KB] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
    (scales : Scales C) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ ⦃W : Grid T C⦄ ⦃m⦄, W.IsGrid s false m → 0 < m →
      ε ≤ S.eval W m → W.ratio s m ∅ s.I ≤ 1 - δ :=
  ScoreDetection.detect v T scales pos

end OAI.NumberTheory.BSD.RADCOM.C05
