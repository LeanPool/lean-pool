/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SyntheticEuclid4.SyntheticEuclid4
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_pythagoras.{u_1} :
    ∀ [_I : SyntheticEuclid4.IncidenceGeometry.{u_1}]
      {a b c d e f g h k : SyntheticEuclid4.IncidenceGeometry.Point}
      {L M N O P Q R S T U W V : SyntheticEuclid4.IncidenceGeometry.Line},
      SyntheticEuclid4.triangle a b c →
        SyntheticEuclid4.IncidenceGeometry.angle c a b =
            SyntheticEuclid4.IncidenceGeometry.rightangle.{u_1} →
          SyntheticEuclid4.square c d e b →
            SyntheticEuclid4.square a g f b →
              SyntheticEuclid4.square a h k c →
                SyntheticEuclid4.paragram b c d e L O P Q →
                  SyntheticEuclid4.paragram g a b f T N R S →
                    SyntheticEuclid4.paragram h a c k U M W V →
                      SyntheticEuclid4.diffside a d L →
                        SyntheticEuclid4.diffside b h M →
                          SyntheticEuclid4.diffside c g N →
                            SyntheticEuclid4.IncidenceGeometry.area b c d +
                                SyntheticEuclid4.IncidenceGeometry.area b d e =
                              SyntheticEuclid4.IncidenceGeometry.area a b f +
                                    SyntheticEuclid4.IncidenceGeometry.area a g f +
                                  SyntheticEuclid4.IncidenceGeometry.area a h k +
                                SyntheticEuclid4.IncidenceGeometry.area a c k :=
  _root_.SyntheticEuclid4.pythagoras

public theorem problem_pythagoras_converse.{u_1} :
    ∀ [_I : SyntheticEuclid4.IncidenceGeometry.{u_1}]
      {a b c d e f g h k : SyntheticEuclid4.IncidenceGeometry.Point}
      {L M N O P Q R S T U W V : SyntheticEuclid4.IncidenceGeometry.Line},
      SyntheticEuclid4.triangle a b c →
        SyntheticEuclid4.square c d e b →
          SyntheticEuclid4.square a g f b →
            SyntheticEuclid4.square a h k c →
              SyntheticEuclid4.paragram b c d e L O P Q →
                SyntheticEuclid4.paragram g a b f T N R S →
                  SyntheticEuclid4.paragram h a c k U M W V →
                    SyntheticEuclid4.diffside a d L →
                      SyntheticEuclid4.diffside b h M →
                        SyntheticEuclid4.diffside c g N →
                          SyntheticEuclid4.IncidenceGeometry.area b c d +
                                SyntheticEuclid4.IncidenceGeometry.area b d e =
                              SyntheticEuclid4.IncidenceGeometry.area a b f +
                                    SyntheticEuclid4.IncidenceGeometry.area a g f +
                                  SyntheticEuclid4.IncidenceGeometry.area a h k +
                                SyntheticEuclid4.IncidenceGeometry.area a c k →
                            SyntheticEuclid4.IncidenceGeometry.angle b a c =
                              SyntheticEuclid4.IncidenceGeometry.rightangle.{u_1} :=
  _root_.SyntheticEuclid4.pythagoras_converse
