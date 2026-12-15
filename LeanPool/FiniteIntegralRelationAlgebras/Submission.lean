/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FiniteIntegralRelationAlgebras.Atoms1.Total
public import LeanPool.FiniteIntegralRelationAlgebras.Atoms2.Total
public import LeanPool.FiniteIntegralRelationAlgebras.Atoms3.Total
public import LeanPool.FiniteIntegralRelationAlgebras.Atoms4.Total
public import LeanPool.FiniteIntegralRelationAlgebras.Atoms5.Total
public import LeanPool.FiniteIntegralRelationAlgebras.Atoms6.Total
public import LeanPool.FiniteIntegralRelationAlgebras.Atoms7.Total
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_card_ofAtoms_one :
    Nat.card (FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.ofAtoms 1) = 1 :=
  _root_.FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.card_ofAtoms_one

public theorem problem_card_ofAtoms_two :
    Nat.card (FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.ofAtoms 2) = 2 :=
  _root_.FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.card_ofAtoms_two

public theorem problem_card_ofAtoms_three :
    Nat.card (FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.ofAtoms 3)
      = 10 :=
  _root_.FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.card_ofAtoms_three

public theorem problem_card_ofAtoms_four :
    Nat.card (FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.ofAtoms 4) =
      102 :=
  _root_.FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.card_ofAtoms_four

public theorem problem_card_ofAtoms_five :
    Nat.card (FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.ofAtoms 5) =
      4412 :=
  _root_.FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.card_ofAtoms_five

public theorem problem_card_ofAtoms_six :
    Nat.card (FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.ofAtoms 6) =
      4886349 :=
  _root_.FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.card_ofAtoms_six

public theorem problem_card_ofAtoms_seven :
    Nat.card (FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.ofAtoms 7) =
      344809166311 :=
  _root_.FiniteIntegralRelationAlgebras.RelationAlgebra.IntegralAtom.IsoClass.card_ofAtoms_seven
