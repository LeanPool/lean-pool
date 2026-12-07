/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsTrack
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.TrackCompile
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformCorollaries

/-!
# Holzer, Theorem 6 (Hartmanis), forward half: heads to logspace

The numeric simulation of a head machine (`headsToLogspace_of_compile`) composed
with the proved track compiler (`trackCompile_holds`) gives the frozen
statement `HolzerHeadsToLogspaceStatement`: every uniform `kDFA` language is in
`L` and every uniform `kNFA` language is in `NL`.  Corollaries 9, 25 and 27
then no longer assume this half.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- Holzer, Theorem 6 (Hartmanis), forward half: `⋃ₖ 2DFA(k) ⊆ L` and
`⋃ₖ 2NFA(k) ⊆ NL`. -/
theorem holzerHeadsToLogspace_holds : HolzerHeadsToLogspaceStatement :=
  headsToLogspace_of_compile Logspace.trackCompile_holds

/-- Holzer, Corollary 9, with the forward half of Theorem 6 proved. -/
theorem holzerCorollaryNine_of_theoremEight (uNC : Set (Set (List Bool)))
    (Red : Set (List Bool → List Bool)) (mode : HolzerTrajectory)
    (h8 : HolzerTheoremEightStatement uNC mode)
    (h7 : HolzerLemmaSevenStatement Red) (hcl : HolzerReductionClosed uNC Red) :
    (uNC = LogspaceL ↔ HolzerUniformClass Bool 2 true true ⊆ HolzerDiUnion mode) ∧
      (uNC = LogspaceNL ↔ HolzerUniformClass Bool 2 false true ⊆ HolzerDiUnion mode) :=
  HolzerCorollaryNineStatement_holds uNC Red mode holzerHeadsToLogspace_holds h8 h7 hcl

/-- Holzer, Corollary 25, with the forward half of Theorem 6 proved. -/
theorem holzerCorollaryTwentyFive_of_theoremTwentyFour
    (Red : Set (List Bool → List Bool))
    (h24 : HolzerTheoremTwentyFourStatement)
    (h7 : HolzerLemmaSevenStatement Red)
    (hcl : HolzerReductionClosed (HolzerAdvicePoly LogspaceL) Red) :
    (HolzerAdvicePoly LogspaceL = HolzerAdvicePoly LogspaceNL ↔
      HolzerUniformClass Bool 2 false true ⊆
        HolzerAdvicePoly (HolzerUniformClass Bool 2 true false)) :=
  HolzerCorollaryTwentyFiveStatement_holds Red holzerHeadsToLogspace_holds h24 h7 hcl

/-- Holzer, Corollary 27, with the forward half of Theorem 6 proved. -/
theorem holzerCorollaryTwentySeven_of_theoremTwentySix
    (Red : Set (List Bool → List Bool)) (mode : HolzerTrajectory)
    (h26 : HolzerTheoremTwentySixStatement mode)
    (h7 : HolzerLemmaSevenStatement Red)
    (hcl : HolzerReductionClosed HolzerNCOneClass Red) :
    ((HolzerNCOneClass = HolzerAdvicePoly LogspaceL ↔
        HolzerUniformClass Bool 2 true true ⊆
          HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode)) ∧
     (HolzerNCOneClass = HolzerAdvicePoly LogspaceNL ↔
        HolzerUniformClass Bool 2 false true ⊆
          HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode))) :=
  HolzerCorollaryTwentySevenStatement_holds Red mode holzerHeadsToLogspace_holds h26 h7 hcl

end Agafonov.Holzer
