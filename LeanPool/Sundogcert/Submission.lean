/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Sundogcert.Certificate
public import LeanPool.Sundogcert.SATReductionMain
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sat_iff_decodes :
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (φ : Sundog.SATNPHard.Formula n m),
      Sundog.SATNPHard.Satisfiable φ ↔
        Sundog.DecodingNPHard.Decodes
          (Sundog.MatchingNPHard.reduce3DM (Sundog.SATReduction.reduce φ)) (2 * m * n) :=
  _root_.Sundog.SATReductionMain.sat_iff_decodes

public theorem problem_accept_sound.{u_1} :
    ∀ {F : Type u_1} [Field F] [Fintype F] [DecidableEq F]
      (S : Sundog.Certificate.Scheme F) (V : Sundog.Certificate.Verifier S)
      (y : Fin S.n → F),
      Sundog.Certificate.Verifier.run S V y = Sundog.Certificate.Verdict.accept →
        Sundog.Certificate.Safe S y :=
  _root_.Sundog.Certificate.accept_sound
