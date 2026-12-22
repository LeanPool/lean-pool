/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayLoss.Objective

/-! Check the canonical support of the coefficient rows. -/

@[expose] public section

namespace EN.Certificate.ReplayCertifiedSupport.Objective

open EN.Certificate.ReplayLoss

theorem termCanonical0 : ReplayCanonicalSupport terms0 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs0 witnesses0 terms0
    termWitnesses0

theorem termCanonical1 : ReplayCanonicalSupport terms1 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs1 witnesses1 terms1
    termWitnesses1

theorem termCanonical2 : ReplayCanonicalSupport terms2 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs2 witnesses2 terms2
    termWitnesses2

theorem termCanonical3 : ReplayCanonicalSupport terms3 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs3 witnesses3 terms3
    termWitnesses3

theorem termCanonical4 : ReplayCanonicalSupport terms4 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs4 witnesses4 terms4
    termWitnesses4

theorem termCanonical5 : ReplayCanonicalSupport terms5 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs5 witnesses5 terms5
    termWitnesses5

theorem termCanonical6 : ReplayCanonicalSupport terms6 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs6 witnesses6 terms6
    termWitnesses6

theorem termCanonical7 : ReplayCanonicalSupport terms7 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs7 witnesses7 terms7
    termWitnesses7

theorem termCanonical8 : ReplayCanonicalSupport terms8 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs8 witnesses8 terms8
    termWitnesses8

theorem termCanonical9 : ReplayCanonicalSupport terms9 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs9 witnesses9 terms9
    termWitnesses9

theorem termCanonical10 : ReplayCanonicalSupport terms10 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs10 witnesses10 terms10
    termWitnesses10

theorem termCanonical11 : ReplayCanonicalSupport terms11 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs11 witnesses11 terms11
    termWitnesses11

theorem termCanonical12 : ReplayCanonicalSupport terms12 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs12 witnesses12 terms12
    termWitnesses12

theorem termCanonical13 : ReplayCanonicalSupport terms13 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs13 witnesses13 terms13
    termWitnesses13

theorem termCanonical14 : ReplayCanonicalSupport terms14 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs14 witnesses14 terms14
    termWitnesses14

theorem termCanonical15 : ReplayCanonicalSupport terms15 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs15 witnesses15 terms15
    termWitnesses15

theorem termCanonical16 : ReplayCanonicalSupport terms16 :=
  replayObjectiveWithWitnesses_canonical targets targetsValid inputs16 witnesses16 terms16
    termWitnesses16

theorem canonical : ReplayCanonicalSupport allTerms :=
  termCanonical0.append (termCanonical1.append (termCanonical2.append (termCanonical3.append
    (termCanonical4.append (termCanonical5.append (termCanonical6.append (termCanonical7.append
    (termCanonical8.append (termCanonical9.append (termCanonical10.append
    (termCanonical11.append (termCanonical12.append (termCanonical13.append
    (termCanonical14.append (termCanonical15.append (termCanonical16.append
    (ReplayCanonicalSupport.of_rows [] (by simp))))))))))))))))))

end EN.Certificate.ReplayCertifiedSupport.Objective
