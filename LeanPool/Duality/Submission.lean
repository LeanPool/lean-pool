/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Duality.FarkasSpecial
public import LeanPool.Duality.LinearProgrammingB
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_extendedFarkas.{u_1, u_2, u_3} :
    ∀ {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      {I : Type u_2} {J : Type u_3} [Fintype I] [Fintype J]
      (A : Matrix.{u_2, u_3, u_1} I J (Extend F)) (b : I → Extend F),
      Not
          (Exists fun (i : I) ↦
            And (Exists fun (j : J) ↦ Eq (A i j) Bot.bot)
              (Exists fun (j : J) ↦ Eq (A i j) Top.top)) →
        Not
            (Exists fun (j : J) ↦
              And (Exists fun (i : I) ↦ Eq (A i j) Bot.bot)
                (Exists fun (i : I) ↦ Eq (A i j) Top.top)) →
          Not
              (Exists fun (i : I) ↦
                And (Exists fun (j : J) ↦ Eq (A i j) Top.top) (Eq (b i) Top.top)) →
            Not
                (Exists fun (i : I) ↦
                  And (Exists fun (j : J) ↦ Eq (A i j) Bot.bot) (Eq (b i) Bot.bot)) →
              Ne (Exists fun (x : J → NNeg F) ↦ LE.le (A.mulWeig x) b)
                (Exists fun (y : I → NNeg F) ↦
                  And (LE.le ((Neg.neg A.transpose).mulWeig y) 0) (LT.lt (dotWeig b y) 0)) :=
  _root_.extendedFarkas

public theorem problem_strongDuality.{u_1, u_2, u_3} :
    ∀ {I : Type u_1} {R : Type u_2} {J : Type u_3} [Fintype J] [Field R]
      [LinearOrder R] [IsStrictOrderedRing R] [Fintype I]
      (P : StandardLP I J R),
      Or P.IsFeasible P.dualize.IsFeasible → OppositesOpt P.optimum P.dualize.optimum :=
  _root_.StandardLP.strongDuality
