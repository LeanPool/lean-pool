/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.GradeAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.System
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Arith
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Present
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.BuildEm

/-! # Interface for results on systems -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {ι : Type} {ν : ι → ℝ}

/-- Filtration presentation. -/
instance (G : Geo s) [ProjLaw G] [Conical G]
    (A : Reg s) : Flags (Em G A) := recognized _

namespace Sys

/-- Arithmetic on emitters and minimizer compatibility. -/
class Results (S : Sys s ν) : Prop where
  /-- Arithmetic of emitters. -/
  arithmetic (A : Reg s) : Arithmetic ν (S.emR (A := A)) S.emH
  /-- The state-space minimizer respects products. -/
  hn_tensor {A B} (V : Finset ι) (p : ∀ v, S.L v A) (q : ∀ v, S.L v B)
      (f : S.G A) (g : S.G B) :
    S.hn V (fun v => p v ⊗ₑ q v) (f ⊗ₑ g) = S.hn V p f ⊗ₑ S.hn V q g
  /-- The state-space minimizer respects gates. -/
  hn_act {A B} (V : Finset ι) (g : Gate A B) (p : ∀ v, S.L v A) (f : S.G A) :
    S.hn V (fun v => g.act (p v)) (g.act f) = g.act (S.hn V p f)
  /-- Minimizer agrees with full state-space minimizer when using emitter references. -/
  val_emHN {A} (V : Finset ι) (p : ∀ v, Em (S.L v) A) (f : Em S.G A) :
    (S.emHN V p f).val = S.hn V (fun v => (p v).val) f.val

  hn_emit {A B} {V : Finset ι} {p : ∀ v, S.L v A} {q : ∀ v, S.L v B}
      {f : S.G A} {g : S.G B} {r : Value A B}
      (hpq : ∀ v ∈ V, Emit (p v) r (q v)) (hfg : Emit f r g) :
    Emit (S.hn V p f) r (S.hn V q g)

  good_mono {μ : ι → ℝ} (h : 0 ≤ μ) (h' : μ ≤ ν) (A : Reg s) :
    GoodHeight μ (S.R (A := A)) S.h
  aug_split_mono {μ : ι → ℝ} (h : 0 ≤ μ) (h' : μ ≤ ν)
      {A B} (V : Finset ι) (p : ∀ v, S.L v A) (q : ∀ v, S.L v B)
      (f : S.G A) (g : S.G B) (x : S.G (A ×ₑ B)) :
    let c := aug μ S.R S.h V (fun v => p v ⊗ₑ q v) (f ⊗ₑ g)
    c ((split x).1 ⊗ₑ (split x).2) ≤ c x

export Results (arithmetic hn_tensor hn_act val_emHN hn_emit good_mono aug_split_mono)

end Sys

/-- Extension of `GradeAPI` providing the results `S.Results` for every system `S`. -/
class SysAPI : Prop extends GradeAPI where
  inst {s : Scale} {ι : Type} {ν : ι → ℝ} (S : Sys s ν) : S.Results

attribute [instance] SysAPI.inst

end OAI.NumberTheory.HeckeWeil.Ent
