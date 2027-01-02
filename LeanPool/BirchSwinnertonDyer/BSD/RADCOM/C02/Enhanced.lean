/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.IntegralAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Arrow
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.BuildEm
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveImage
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveIntegral

/-! # The `Enhanced` interface for object pullbacks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

/-- Right adjoint to image, for generic indicators. -/
def pushObj [ProjLaw G] [Conical G] (f : Value A B)
    (Y : Obj (Em G A)) : Obj (Em G B) :=
  cut (push 1 f (ind Y)) 1

/-- Interface of identities for `pullObj` on objects of `Em G A`, such as behaviour under identity,
zero and bottom. -/
class Enhanced : Prop where
  pullObj_id
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A : Reg s} (X : Obj (Em G A)) :
    pullObj (Value.id _) X = X
  pullObj_zero
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} (X : Obj (Em G B)) :
    pullObj (0 : Value A B) X = ⊥
  pullObj_bot
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f) :
    pullObj f (G := G) ⊥ = ⊥
  pullObj_tiny
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      {g : Value A B} (ht : Tiny (f - g)) (X : Obj (Em G B)) :
    pullObj f X = pullObj g X
  pullObj_add
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      {g : Value A B} (hg : Quasi g) (X : Obj (Em G B)) :
    pullObj (f + g) X ≤ pullObj f X ⊔ pullObj g X
  pullObj_comp
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      {C} {g : Value C A} (hg : Quasi g) (X : Obj (Em G B)) :
    pullObj (f ∘ₑ g) X = pullObj g (pullObj f X)
  ind_pushObj
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f) (Y : Obj (Em G A)) :
    ind (pushObj f Y) = push 1 f (ind Y)
  gap_pullObj_pushObj
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      (X : Obj (Em G B)) (Y : Obj (Em G A)) :
    gap (pullObj f X) Y = gap X (pushObj f Y)
  enhanced
      {s : Scale} {ι : Type} {ν : ι → ℝ} (S : Sys s ν) [S.FullEA]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      (X : (S.arith B).L) (Y : (S.arith A).L)
      (V : Finset ι) (t : ι → ℝ) (ht : ∀ v ∈ V, 0 ≤ t v) :
    (S.arith B).eht (X ⊓ pushObj f Y) + (S.arith A).eht (pullObj f X ⊔ Y) +
      ENNReal.ofReal (∑ v ∈ V, ν v * (t v * gap (pullObj f X) Y -
        gap (pull 0 f ((S.arith B).spec v X (t v))) ((S.arith A).spec v Y (t v)))) ≤
      (S.arith B).eht X + (S.arith A).eht Y

export Enhanced (pullObj_id pullObj_zero)

open OAI.NumberTheory.BSD.RADCOM.First

variable {f : Value A B}

namespace Quasi
export Enhanced (pullObj_bot pullObj_tiny pullObj_add pullObj_comp ind_pushObj
  gap_pullObj_pushObj)

variable [ProjLaw G] [EA G]

/-- Action on local windows for any quasi-additive map of labels. -/
def winPull (hf : Quasi f) (t : ℝ) :
    Pull (Win (Em G B) t) (Win (Em G A) t) where
  map x := ⟨pull 0 f x.val, hf.pull_cap (le_max_right ..) x.cap⟩
  comap y := ⟨push (max t 0) f y.val, hf.push_cap (le_max_right ..) y.cap⟩
  gap_map x y := hf.gap_pull_push y.cap.1 x.cap.2

lemma val_winPull (hf : Quasi f) (t : ℝ) (x : Win (Em G B) t) :
    ((hf.winPull t).map x).val = pull 0 f x.val :=
  rfl

end Quasi

namespace Sys
export Enhanced (enhanced)

variable
    {ι : Type} {ν : ι → ℝ} (S : Sys s ν) [S.FullEA]

end Sys
end OAI.NumberTheory.HeckeWeil.Ent
