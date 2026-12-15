/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.TailoredGameValue
public import LeanPool.AldousLyons.MIPRE.Background.Tailored.Sofic
public import LeanPool.AldousLyons.MIPRE.Background.Tailored.AnswerReduction.ArContract
public import LeanPool.AldousLyons.MIPRE.Tailored.ClassVerifier

/-!
# `TMIP* = RE`, and the Aldous–Lyons conjecture is false

The computable synchronous-value formulation of the tailored halting reduction of
Bowen, Chapman and Vidick (arXiv:2501.00173, Theorems 1.1 and 2.31) is
`TailoredGameValue.tailored_halting_reduction`. Its Mathlib-based specification
`TailoredGameValue.TailoredHaltingReduction` uses the non-strict one-half bound of Theorem 1.1.
Tailored compression is built from question reduction
(`Intro.Inhabit.tailoredIntrospection`), answer reduction
(`AnsRed.Typed.tailoredAnswerReduction`) and parallel repetition (`tailoredRepetition`), and the
class theorems follow for the computable and polynomial-time tailored classes with soundness
over all finite-dimensional tensor-product strategies. Paper II uses the synchronous quantum
value for soundness (arXiv:2501.00173, Definition 2.21 and Theorem 2.31).

With paper I (*The Aldous–Lyons Conjecture I: Subgroup Tests*, Bowen–Chapman–Lubotzky–Vidick,
arXiv:2408.00110), the sofic value of subgroup tests is not approximable and the Aldous–Lyons
conjecture is false: `SubgroupTestValue.aldous_lyons_false` is the negation of the Mathlib-only
statement `SubgroupTestValue.AldousLyons` of `MIPRE/SubgroupTestValue.lean` (blueprint
`thm:aldous-lyons-false`).
-/

@[expose] public section

/-- **Tailored gap compression** (blueprint `thm:tailored-compression-target`), inhabited. -/
noncomputable def MIPRE.Tailored.tailoredGapCompression : MIPRE.Tailored.TailoredGapCompression 7 :=
  .ofAnswerReduction MIPRE.Tailored.AnsRed.Typed.tailoredAnswerReduction

namespace TailoredGameValue

/-- Computable synchronous-value formulation of Paper II's halting reduction (arXiv:2501.00173,
Theorems 1.1 and 2.31). The games have a perfect ZPC strategy on halting inputs and synchronous
value at most `1/2` on nonhalting inputs, using the bound of Theorem 1.1. -/
theorem tailored_halting_reduction : TailoredHaltingReduction :=
  MIPRE.Tailored.tailored_halting_reduction_of_answerReduction
    MIPRE.Tailored.AnsRed.Typed.tailoredAnswerReduction

end TailoredGameValue

namespace MIPRE.Tailored

/-- **The halting problem reduces to tailored games with full tensor-product soundness.** -/
theorem tailored_halting_reduction_quantum :
    ∃ g : Nat.Partrec.Code → TailoredGameValue.TailoredGameData, Computable g ∧
      ∀ c : Nat.Partrec.Code,
        (HaltingGameValue.HaltsOnEmptyInput c → (g c).HasPerfectZPC) ∧
        (¬ HaltingGameValue.HaltsOnEmptyInput c → quantumValue (g c).game ≤ 1 / 2) :=
  tailored_halting_reduction_quantum_of tailoredGapCompression

/-- The computable tailored class with full tensor-product soundness equals `RE`.
This is a class variant of Paper II, Theorem 2.31. -/
theorem tmipStarComputable_eq_re : TMIPStarComputable = IsRE :=
  tmipStarComputable_eq_re_of tailoredGapCompression

/-- The polynomial-time tailored class with full tensor-product soundness equals `RE`.
This is a class variant of Paper II, Theorem 2.31. -/
theorem tmipStar_eq_re : TMIPStar = IsRE :=
  tmipStar_eq_re_of tailoredGapCompression

end MIPRE.Tailored

namespace SubgroupTestValue

/-- **The sofic value of subgroup tests is not approximable** (paper I, Corollary I:2144,
measure-free). -/
theorem not_sofValueApproximable : ¬ SofValueApproximable :=
  MIPRE.Tailored.Sofic.not_sofValueApproximable TailoredGameValue.tailored_halting_reduction

/-- **The Aldous–Lyons conjecture is false** (paper I, Corollary I:2144, with paper II's main
theorem; blueprint `thm:aldous-lyons-false`). -/
theorem aldous_lyons_false : ¬ AldousLyons :=
  MIPRE.Tailored.Sofic.aldous_lyons_false TailoredGameValue.tailored_halting_reduction

end SubgroupTestValue

end
