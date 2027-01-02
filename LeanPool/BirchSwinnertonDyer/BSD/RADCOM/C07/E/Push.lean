/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Rotation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Ops
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Profile kernel calculus along strong maps and tensoring (signature)

Kernel identification on generic slots and tapes. Invariance of charges
and heights (even infinite) implies invariance of tests; thus the
separation hypothesis is preserved.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : PhaseRF W S G)

/-- Compatibility of profile kernels, charges, heights, regularity and tests with a strong map `f`.
-/
structure PushLaw {V : Coh} [V.Here] (f : W.Strong V) [f.Here] : Prop where
  slotKer (B w P) :
    (F.push f).slotKer B w P = f.g.cut (F.slotKer B w P)
  ker (w P) :
    (F.push f).ker w P = f.g.cut (F.ker w P)
  charge (B w P) : (F.push f).charge B w P = F.charge B w P
  h (w P) : (F.push f).h w P = F.h w P
  regular (P) : (F.push f).Regular P ↔ F.Regular P
  test (P) : (F.push f).Test P ↔ F.Test P
  separates : (F.push f).Separates ↔ F.Separates
  seeded {R} : F.Seeded R → (F.push f).Seeded (R.push f)
  prefull {R} : F.Prefull R → (F.push f).Prefull (R.push f)
  ready {R} : F.Ready R → (F.push f).Ready (R.push f)

/-- Compatibility of profile kernels, charges, heights, regularity and tests with right tensoring by
`A`. -/
structure RightLaw (A : W.C.Ob) : Prop where
  slotKer (B w P) :
    (F.right A).slotKer B w P = F.slotKer B w P * (W.η.ob A).full
  ker (w P) :
    (F.right A).ker w P = F.ker w P * (W.η.ob A).full
  charge (B w P) : (F.right A).charge B w P = F.charge B w P
  h (w P) : (F.right A).h w P = F.h w P
  regular (P) : (F.right A).Regular P ↔ F.Regular P
  test (P) : (F.right A).Test P ↔ F.Test P
  separates : (F.right A).Separates ↔ F.Separates
  seeded {R} : F.Seeded R → (F.right A).Seeded R
  prefull {R} : F.Prefull R → (F.right A).Prefull R
  ready {R} : F.Ready R → (F.right A).Ready R

/-- Theorem interface: profile kernels are compatible with strong maps and with tensoring by
positive-rank neutral objects. -/
class PushThm : Prop where
  push {W V : Coh} [W.Here] [V.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    (h : F.Valid) (f : W.Strong V) [f.Here] : F.PushLaw f
  right {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    (h : F.Valid) {A} (ha : W.Neutral A) (hp : 0 < W.r A) : F.RightLaw A

variable {F} {R : Rotation (W.evalBase S) G} {V : Coh} [V.Here]

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
