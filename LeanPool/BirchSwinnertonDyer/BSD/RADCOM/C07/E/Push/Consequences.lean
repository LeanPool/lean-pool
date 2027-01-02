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
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Push
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.PushProof

/-! # Consequences of `PushThm` -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : PhaseRF W S G)

variable {F} {R : Rotation (W.evalBase S) G} {V : Coh} [V.Here]

theorem Valid.pushLaw (h : F.Valid) (f : W.Strong V) [f.Here] : F.PushLaw f :=
  PushThm.push h f

theorem Valid.rightLaw (h : F.Valid) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    F.RightLaw A :=
  PushThm.right h ha hp

theorem Seeded.push (h : F.Seeded R) (f : W.Strong V) [f.Here] :
    (F.push f).Seeded (R.push f) :=
  (h.pushLaw f).seeded h

theorem Seeded.right (h : F.Seeded R) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    (F.right A).Seeded R :=
  (h.rightLaw ha hp).seeded h

theorem Prefull.push (h : F.Prefull R) (f : W.Strong V) [f.Here] :
    (F.push f).Prefull (R.push f) :=
  (h.pushLaw f).prefull h

theorem Prefull.right (h : F.Prefull R) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    (F.right A).Prefull R :=
  (h.rightLaw ha hp).prefull h

theorem Ready.push (h : F.Ready R) (f : W.Strong V) [f.Here] :
    (F.push f).Ready (R.push f) :=
  (h.pushLaw f).ready h

theorem Ready.right (h : F.Ready R) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    (F.right A).Ready R :=
  (h.rightLaw ha hp).ready h

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
