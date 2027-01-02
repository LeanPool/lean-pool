/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Iso
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Raw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Power.Append
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.VarianceDefs

/-! # Word operations and validity of guards -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {C : Sheet} [C.Tensor] {W : C.Ob}

/-- The chain on the word of size `I` obtained by appending chains `b` on the letter to the chain
`a` on the word of size `J`. -/
def FChain.wordAppend [C.Rectangle] {I J : Type} [Fintype I] [Fintype J]
    (a : FChain (W.word J).Lat) (b : a.ι → FChain W.Lat)
    (e : J ⊕ Unit ≃ I) : FChain (W.word I).Lat :=
  a.append b (W.word I) (W.wordSplit e).inv
    (W.wordAppend_inv_on e) (W.wordSplit_iso e).inv.epi

namespace C11

section

variable {I J : Type} {U : Type*}

/-- The function on `I` given by `p` on `J` and the value `q` on the extra index. -/
def appendFn (p : J → U) (q : U) (e : J ⊕ Unit ≃ I) : I → U :=
  Sum.elim p (fun _ => q) ∘ e.symm

@[simp] theorem appendFn_inl (p : J → U) (q : U) (e : J ⊕ Unit ≃ I) (j : J) :
    appendFn p q e (e (.inl j)) = p j := by simp [appendFn]

@[simp] theorem appendFn_inr (p : J → U) (q : U) (e : J ⊕ Unit ≃ I) (k : Unit) :
    appendFn p q e (e (.inr k)) = q := by simp [appendFn]

end

section

variable {σ : Type} [Finite σ]

/-- The quaternionic chart system of the word `W.word J`, with probe coordinates `J × σ`. -/
def Quat.group (w : Quat W σ) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    Quat (W.word J) (J × σ) where
  chart I _ _ _ :=
    { D := fun A =>
      ((w.chart (I × J)).D (A.flatten (.refl _))).map fun g =>
        g.select (Equiv.prodAssoc I J σ).symm }

/-- The raw system on the word `W.word J`, with grouped charts and Euler form. -/
def Raw.group (w : Raw W σ) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    Raw (W.word J) (J × σ) where
  toQuat := w.toQuat.group J
  e := w.e.word J

end

/-- Horizontal values: extended-real functions of probes and chains, for the letter and for every
word. -/
structure HV (W : C.Ob) (σ : Type) where
  /-- The horizontal value on chains of the letter. -/
  letter : QCol σ → FChain W.Lat → EReal
  /-- The horizontal value on chains of words. -/
  word {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (I → QCol σ) → FChain (W.word I).Lat → EReal

variable [C.Length] [C.Complete] [C.Rectangle]

/-- Validity of horizontal values for a raw system: nonnegativity on regular chains and upper
bounds. -/
structure HV.Valid {σ : Type} [Finite σ]
    (v : HV W σ) (w : Raw W σ) (β : Beta) : Prop where
  word_nonneg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → QCol σ) (c) :
    (w.words.chart p).single.ChainReg c → 0 ≤ v.word p c
  letter_nonneg (x) (c) :
    (w.words.letter x).single.ChainReg c → 0 ≤ v.letter x c
  word_le {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → QCol σ) (c) :
    (w.words.chart p).single.ChainReg c → (w.words.chart p).single.withinV c ≤ v.word p c
  word_zero {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (c) :
    (w.words.chart (I := I) 0).single.ChainReg c → v.word (I := I) 0 c = 0
  letter_zero (c) :
    (w.words.letter 0).single.ChainReg c → v.letter 0 c = 0
  upper (x) (c) :
    (w.words.letter x).single.ChainReg c →
    (β.val : EReal) * v.letter x c ≤
      (w.words.letter x).single.withinV c +
        (((1 - β.val) * (w.words.letter x).single.betweenV c - w.e x.cov x.cov : ℝ) : EReal)
  append {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (p : J → QCol σ) (x) (e : J ⊕ Unit ≃ I) (a) (b : _ → _) :
    (w.words.chart p).single.ChainReg a →
    (∀ i, (w.words.letter x).single.ChainReg (b i)) →
    v.word (appendFn p x e) (a.wordAppend b e) =
      v.word p a + ∑ i, (a.mass i : EReal) * v.letter x (b i)

/-- A valid guard is closed under grouping and provides valid horizontal values for every guarded
system. -/
structure Guard.Valid [C.Linear KB] (G : Guard C) (β : Beta) : Prop where
  group {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] {w : Raw W σ} :
    w.Valid β → G.Holds w →
      ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J], G.Holds (w.group J)
  hv {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] {w : Raw W σ} :
    w.Valid β → G.Holds w → ∃ v : HV W σ, v.Valid w β

end C11
end OAI.NumberTheory.BSD.RADCOM
