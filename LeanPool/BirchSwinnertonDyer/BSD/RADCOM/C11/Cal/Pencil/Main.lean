/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Cal.Pencil.Select
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Service.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Service.Pencil
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Cal.Pencil.Cover
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Cal.Frame.Tests
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.RawTest
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.TestLaw
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.Side
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Degree.BasicProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Degree.PencilProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Service.Basic.Consequences

/-!
# Pencil selection for Stage A

The trace is a positive test of the realified primary degree.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]
  {A : StageA C} {β : Beta} {K γ ε : ℝ}

private lemma reels (h : A.Valid β K γ ε) :
    Reels A ((A.raw.realLetter β).test (A.hTrace β)) where
  sound := by
    have law : (A.raw.realLetter β).MatrixLaw := h.raw.realLetter_law
    refine ⟨law.test (A.hTrace_nonneg β), fun f => ?_, fun a => ?_⟩
    · refine law.integral (A.hTrace_nonneg β) fun p => ?_
      rw [Quat.realLetter_probe]
      exact (h.integral.letter _).B f
    · refine law.integral (A.hTrace_nonneg β) fun p => ?_
      rw [Quat.realLetter_probe]
      exact (h.integral.letter _).σ a
  reg _ := Iff.rfl
  trace Y hy :=
    (((A.primary_fin β Y).mpr hy).adm_of_bot h.good.deg_bot).fd_test (A.hTrace β)
      |>.trans (h.tr_eq hy)

public instance select : Selection :=
  selection fun h => ⟨cover h, _, reels h⟩

end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
