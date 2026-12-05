/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# Pointwise exterior operations: core definitions

All modules are over ℝ and normed. The type `Alternating E V n` of homogeneous degree n
forms is abbrev for Mathlib's ContinuousAlternatingMap, indexed by Fin n.
Use `Alternating.of0`, `Alternating.of1` to convert vectors or CLMs, with inverses `to0`, `to1`.
`GradedForm E V` is sequences thereof; this variant is convenient for algebra computations
(no cast headaches), or when one actually needs mixed forms.

`Alternating.wedge B α β` pairs V-valued and U-valued forms along a continuous bilinear map B.
There are also `pull` (precompose domain), `map` (postcompose), `contract` (ι, insert as first arg).

This definitions file avoids dependencies even in Manifolds; downstream APIs ideally import
only this much at their public boundary.
-/

namespace ExoticFourSphere

public section

noncomputable section

namespace Yamabe.Manifolds

variable {E F G U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

@[expose] section

/-- Abbreviation for `E [⋀^Fin n]→L[ℝ] V`. -/
abbrev Alternating (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] V

/-- The condition `∀ n : ℕ, Alternating E V n`. -/
abbrev GradedForm (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ∀ n : ℕ, Alternating E V n

namespace Alternating

/-- Equiv 0 defined by `ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)`. -/
def equiv0 : V ≃ₗᵢ[ℝ] Alternating E V 0 :=
  ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)

/-- Of 0 defined by `equiv0 v`. -/
def of0 (v : V) : Alternating E V 0 := equiv0 v

/-- To 0 defined by `equiv0.symm a`. -/
def to0 (a : Alternating E V 0) : V := equiv0.symm a

/-- The equiv 1 continuous linear map of type `(E →L[ℝ] V) ≃ₗᵢ[ℝ] Alternating E V 1`. -/
def equiv1 : (E →L[ℝ] V) ≃ₗᵢ[ℝ] Alternating E V 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE 0

/-- Of 1 defined by `equiv1 f`. -/
def of1 (f : E →L[ℝ] V) : Alternating E V 1 := equiv1 f

/-- To 1 defined by `equiv1.symm a`. -/
def to1 (a : Alternating E V 1) : E →L[ℝ] V := equiv1.symm a

/-- The pull l continuous linear map of type `Alternating F V n →L[ℝ] Alternating E V n`. -/
def pullL (f : E →L[ℝ] F) : Alternating F V n →L[ℝ] Alternating E V n :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM f

/-- The value of `a.compContinuousLinearMap f`. -/
def pull (f : E →L[ℝ] F) (a : Alternating F V n) : Alternating E V n :=
  a.compContinuousLinearMap f

/--
The map l continuous linear map of type
`(U →L[ℝ] V) →L[ℝ] Alternating E U n →L[ℝ] Alternating E V n`.
-/
def mapL : (U →L[ℝ] V) →L[ℝ] Alternating E U n →L[ℝ] Alternating E V n :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E U V (Fin n)

/-- The value of `f.compContinuousAlternatingMap a`. -/
def map (f : U →L[ℝ] V) (a : Alternating E U n) : Alternating E V n :=
  f.compContinuousAlternatingMap a

/--
The contract l used in `Alternating`, with type
`E →L[ℝ] Alternating E V (n + 1) →L[ℝ] Alternating E V n`.
-/
def contractL : E →L[ℝ] Alternating E V (n + 1) →L[ℝ] Alternating E V n :=
  ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap.flip

/-- Contract defined by `a.curryLeft x`. -/
def contract (x : E) (a : Alternating E V (n + 1)) : Alternating E V n :=
  a.curryLeft x

/-- Cast degree defined by `h ▸ a`. -/
def castDegree (h : m = n) (a : Alternating E V m) : Alternating E V n := h ▸ a

/-- Include in mixed forms, as a homogeneous form. -/
def toGraded (a : Alternating E V n) : GradedForm E V := Pi.single n a

end Alternating

namespace GradedForm

/-- Sends `n` to `Alternating.pull f (a n)`. -/
def pull (f : E →L[ℝ] F) (a : GradedForm F V) : GradedForm E V := fun n => Alternating.pull f (a n)

/-- Sends `n` to `Alternating.map f (a n)`. -/
def map (f : U →L[ℝ] V) (a : GradedForm E U) : GradedForm E V := fun n => Alternating.map f (a n)

/-- The contract given by `fun n => Alternating.contract x (a (n + 1))`. -/
def contract (x : E) (a : GradedForm E V) : GradedForm E V := fun n =>
  Alternating.contract x (a (n + 1))

/-- Sends `n` to `(-1 : ℝ)^n • a n`. -/
def parity (a : GradedForm E V) : GradedForm E V := fun n => (-1 : ℝ)^n • a n

/-- Raw wedge evaluation, recursively via insertion at the first argument. -/
def wedgeRaw (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    (n : ℕ) → (Fin n → E) → W
| 0, _ => B (a 0 0) (b 0 0)
| n + 1, v =>
  wedgeRaw B (contract (v 0) a) b n (fun i => v i.succ) +
  wedgeRaw B (parity a) (contract (v 0) b) n (fun i => v i.succ)

end GradedForm

end

namespace GradedForm

/--
Sends `n` to `Classical.epsilon fun (w : Alternating E W n) => ∀ v, w v = wedgeRaw B a b n v`.
-/
def wedge (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    GradedForm E W := fun n =>
  Classical.epsilon fun (w : Alternating E W n) => ∀ v, w v = wedgeRaw B a b n v

lemma _wedgeSpec (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V)
    (h : ∃ w : Alternating E W n, ∀ v, w v = wedgeRaw B a b n v) :
    ∀ v, wedge B a b n v = wedgeRaw B a b n v :=
  Classical.epsilon_spec h

end GradedForm

namespace Alternating

/-- Wedge defined by `GradedForm.wedge B a.toGraded b.toGraded (m+n)`. -/
@[expose] def wedge (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    Alternating E W (m + n) :=
  GradedForm.wedge B a.toGraded b.toGraded (m + n)

/-- Scalar wedge. -/
@[expose] def scalarWedge (a : Alternating E ℝ m) (b : Alternating E V n) : Alternating E V (m+n) :=
  wedge (ContinuousLinearMap.lsmul ℝ ℝ) a b

end Alternating

end Yamabe.Manifolds

end

end

end ExoticFourSphere
