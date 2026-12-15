/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DescriptiveCounting.Problems.Sat.CountingHardness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sharpSat_sharpTseitin :
    ∀ {L : FirstOrder.Language.{0, 0}} (B : DescriptiveComplexity.SOBlock)
      (φ : (L.sum B.lang).Sentence) (A : Type) [L.Structure A] [LinearOrder A]
      [Finite A] [Nonempty A],
      DescriptiveComplexity.SharpSAT.Count
          ((DescriptiveComplexity.sharpTseitinInterp B φ).Map A) =
        DescriptiveComplexity.witnessCount B φ A :=
  _root_.DescriptiveComplexity.sharpSat_sharpTseitin

public theorem problem_sharpSat_sharpP_parsimoniousComplete :
    DescriptiveComplexity.SharpP.ParsimoniousComplete DescriptiveComplexity.SharpSAT :=
  _root_.DescriptiveComplexity.sharpSat_sharpP_parsimoniousComplete

public theorem problem_sharpSat_sharpP_complete :
    DescriptiveComplexity.SharpP.Complete DescriptiveComplexity.SharpSAT :=
  _root_.DescriptiveComplexity.sharpSat_sharpP_complete
