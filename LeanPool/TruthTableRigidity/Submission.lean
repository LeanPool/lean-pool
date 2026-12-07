/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TruthTableRigidity.Inverse
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_eq_refl_of_inducedOn_comeager :
    ∀ {π : TT.TTDegree ≃o TT.TTDegree} {D : Set OAI.TuringRigidity.Oracle},
      D ∈ residual OAI.TuringRigidity.Oracle →
        ∀ {F : OAI.TuringRigidity.Oracle → OAI.TuringRigidity.Oracle},
          ContinuousOn F D →
            (∀ X ∈ D, TT.ttDegree (F X) = (π : TT.TTDegree → TT.TTDegree) (TT.ttDegree X)) →
              π = OrderIso.refl TT.TTDegree :=
  _root_.TT.eq_refl_of_inducedOn_comeager

public theorem problem_eq_refl_of_inducedByBaireMeasurable' :
    ∀ {π : TT.TTDegree ≃o TT.TTDegree},
      TT.InducedByBaireMeasurable π → π = OrderIso.refl TT.TTDegree :=
  _root_.TT.eq_refl_of_inducedByBaireMeasurable'
