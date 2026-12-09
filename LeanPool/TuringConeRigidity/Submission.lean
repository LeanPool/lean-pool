/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TuringConeRigidity.TuringTwoConeMain
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_cones_orderIso_iff :
    ∀ (a b : OAI.TuringRigidity.Degree),
      Nonempty ((↑(Set.Ici a) : Type) ≃o (↑(Set.Ici b) : Type)) ↔ a = b :=
  _root_.OAI.TuringRigidity.TwoConeMain.cones_orderIso_iff

public theorem problem_cone_iso_apply_val :
    ∀ {a b : OAI.TuringRigidity.Degree} (e : (↑(Set.Ici a) : Type) ≃o (↑(Set.Ici b) : Type))
      (x : (↑(Set.Ici a) : Type)),
      (↑((e : (↑(Set.Ici a) : Type) → (↑(Set.Ici b) : Type)) x) :
          OAI.TuringRigidity.Degree) =
        (↑x : OAI.TuringRigidity.Degree) :=
  _root_.OAI.TuringRigidity.TwoConeMain.cone_iso_apply_val
