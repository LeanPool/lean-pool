/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Tailored.Compose
public import LeanPool.AldousLyons.MIPRE.Tailored.Class
public import LeanPool.AldousLyons.MIPRE.Background.Tailored.Intro.Inhabit
public import LeanPool.AldousLyons.MIPRE.Background.Tailored.Repetition.Stage

/-!
# `TMIP* = RE` from tailored answer reduction

The proved question-reduction and repetition stages combine with a
`TailoredAnswerReduction 5` to give compression with a non-strict tensor-product value gap.
This gives the computable synchronous-value halting reduction and the equivalence with
`RE` for the computable tailored class with full tensor-product soundness. These
formulations adapt the result of Paper II, Theorems 1.1 and 2.31.
-/

@[expose] public section

namespace MIPRE.Tailored

open TailoredGameValue

/-- **Tailored compression from answer reduction**: the composition with the inhabited question
reduction and parallel repetition. -/
noncomputable def TailoredGapCompression.ofAnswerReduction (A : TailoredAnswerReduction 5) :
    TailoredGapCompression 7 :=
  .ofTailoredPipeline Intro.Inhabit.tailoredIntrospection A (tailoredRepetition 7)

/-- Tailored answer reduction gives the computable synchronous-value halting reduction
with the non-strict bound of Paper II, Theorem 1.1. -/
theorem tailored_halting_reduction_of_answerReduction (A : TailoredAnswerReduction 5) :
    TailoredHaltingReduction :=
  tailored_halting_reduction_of (TailoredGapCompression.ofAnswerReduction A)

/-- Tailored answer reduction gives the equivalence with `RE` for the computable
tailored class with full tensor-product soundness. -/
theorem tmipStarComputable_eq_re_of_answerReduction (A : TailoredAnswerReduction 5) :
    TMIPStarComputable = IsRE :=
  tmipStarComputable_eq_re_of (TailoredGapCompression.ofAnswerReduction A)

end MIPRE.Tailored

end
