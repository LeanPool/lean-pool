/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Probe
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Unary
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.KB

/-! # Raw systems and guards -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open C11

variable {C : Sheet} [C.Tensor] {W : C.Ob} {σ : Type}

/-- A raw system: a quaternionic chart system together with an Euler form. -/
structure C11.Raw (W : C.Ob) (σ : Type) extends Quat W σ where
  /-- The quaternionic Euler form on the letter coordinates. -/
  e : QEuler σ

/-- A predicate on raw systems over a sheet. -/
structure C11.Guard (C : Sheet) [C.Tensor] where
  /-- The predicate selecting the guarded raw systems. -/
  Holds {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] : Raw W σ → Prop

namespace QEuler

/-- The correction coefficient given by the word Euler form on the covariance of the combined
probes. -/
def correction [Finite σ] (e : QEuler σ) : Corr (QCol σ) where
  val {I} _ _ _ p := e.word I (combine p).cov (combine p).cov

/-- The word Euler form scaled by the number of column indices. -/
def amp [Finite σ] (e : QEuler σ) (I : Type) [Fintype I]
    (A : (W.word I).Col) : QEuler (I × σ) :=
  (Nat.card A.I : ℝ) • e.word I

theorem correction_on [Finite σ] (e : QEuler σ)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → QCol σ) (A : (W.word I).Col) :
    e.correction.on p A = e.amp I A (combine p).cov (combine p).cov := rfl

end QEuler

namespace C11.Quat

variable (w : Quat W σ)

/-- The word charts realified at `β` as real forms on four coordinates per index. -/
def real [Fintype σ] [DecidableEq σ] (β : Beta)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart (W.word I).columnShell (β.Form ((I × σ) × Fin 4)) :=
  (w.chart I).map β.realify

/-- The realified chart on the letter object. -/
def realLetter [Fintype σ] [DecidableEq σ] (β : Beta) :
    Chart W.columnShell (β.Form (σ × Fin 4)) :=
  w.letter.map β.realify

/-- Word-family laws of a raw system: chart laws, spectator and scalar properties. -/
structure Law [C.Length] [C.Rectangle] [C.Linear KB] [Finite σ] : Prop where
  law : w.words.Law
  spectator : w.words.Spectator
  scalars : w.words.Scalars KB

end C11.Quat

namespace C11.Raw

variable [C.Length] [C.Complete] [C.Rectangle] [C.Linear KB]
variable [Fintype σ] [DecidableEq σ]

/-- A raw system with rank one, zero total degree, symmetric Euler form and the energy inequality
after realification. -/
structure Valid (w : Raw W σ) (β : Beta) : Prop extends w.toQuat.Law where
  rk : W.rk = 1
  total : w.words.ZeroTotal
  symmetric : w.e.IsSymm
  ei (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (W.word I).Col) :
    ((w.real β I).lat A).EIGood (β.qe (w.e.amp I A))

end C11.Raw

end OAI.NumberTheory.BSD.RADCOM
