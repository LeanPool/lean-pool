/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MatchingLogic.EntryIII.Conclusion
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_global_completeness_entryIII :
    ∀ {S : MatchingLogic.Signature} {Var : Type} [DecidableEq Var] [Denumerable Var]
      {Gamma : Set (MatchingLogic.Pattern S Var)} {phi : MatchingLogic.Pattern S Var},
      (∀ gamma ∈ Gamma, MatchingLogic.Closed gamma) →
        MatchingLogic.Closed phi →
          (MatchingLogic.GlobalCons Gamma phi ↔ MatchingLogic.Provable Gamma phi) :=
  _root_.MatchingLogic.global_completeness_entryIII
