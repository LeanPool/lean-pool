/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.MapAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.SystemAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.BuildEm
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveSystem
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.SystemAPI.Consequences

/-! # Interface for integral results -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

/-- Image on indicators. -/
def pullObj [ProjLaw G] [Conical G] (f : Value A B)
    (U : Obj (Em G B)) : Obj (Em G A) :=
  cut (pull 0 f (ind U)) 1

/-- Images induced on generic objects. -/
class ObjResults (G : Geo s) {A B : Reg s} (f : Value A B) : Prop where
  ind_pullObj [ProjLaw G] [Conical G]
      (hf : Quasi f) (U : Obj (Em G B)) :
    ind (pullObj f U) = pull 0 f (ind U)
  gap_pullObj [ProjLaw G] [Conical G]
      (hf : Quasi f) (U V : Obj (Em G B)) :
    gap (pullObj f U) (pullObj f V) ≤ gap U V
  len_pullObj [ProjLaw G] [Conical G]
      (hf : Quasi f) (U : Obj (Em G B)) :
    len (pullObj f U) ≤ len U

namespace Quasi
export ObjResults (ind_pullObj gap_pullObj len_pullObj)
end Quasi

variable {ι : Type} {ν : ι → ℝ}

namespace Sys

/-- Compatibility and height inequality for generic images. -/
class IntegralResults (S : Sys s ν) {A B : Reg s} (f : Value A B) : Prop where
  include_spec (hf : Quasi f) (v) (X : (S.arith B).L)
      {t} (ht : 0 ≤ t) :
    pull 0 f ((S.arith B).spec v X t) ≤ (S.arith A).spec v (pullObj f X) t
  determinant (hf : Quasi f) (X : (S.arith B).L)
      (V : Finset ι) (t : ι → ℝ) (ht : ∀ v ∈ V, 0 ≤ t v) :
    (S.arith A).ht (pullObj f X) +
      (↑(∑ v ∈ V, ν v * (t v * len (pullObj f X) -
        len (pull 0 f ((S.arith B).spec v X (t v)))) : ℝ) : WithTop ℝ) ≤
      (S.arith B).ht X

export IntegralResults (include_spec determinant)

end Sys

/-- Determinant bound API. -/
class IntegralAPI : Prop extends SysAPI, MapAPI where
  obj {s : Scale} (G : Geo s) [EA G] {A B : Reg s} (f : Value A B) : ObjResults G f
  sys {s : Scale} {ι : Type} {ν : ι → ℝ} (S : Sys s ν) [S.FullEA] {A B : Reg s} (f : Value A B) :
    S.IntegralResults f

attribute [instance] IntegralAPI.obj IntegralAPI.sys

end OAI.NumberTheory.HeckeWeil.Ent
