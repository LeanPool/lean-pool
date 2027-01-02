/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Exact
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Label.LimDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkOps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.MapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Installing bipartite tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Task interface for installing bipartite tests. -/
class InstallTask : Prop where
  install
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    (char : ℚ →+* (1 : C.Ob).End)
    (epiLift : EpiLift C)
    (exactComm : ExactComm C)
    (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (bi : Bi K)
    (X : F.UPLink) (hX : 0 < X.tgt.rk)
    (L : Label (X.tgt * X.tgt).End K) (hL : L.IsCocycle) :
    ∃ S A H : F.UPLink, 0 < S.tgt.rk ∧ 0 < A.tgt.rk ∧ 0 < H.tgt.rk ∧
    let B := X * S * A
    ∃ T : ∀ i, Label (B.src i * B.src i * H.src i).End K,
      (∀ i, Test (T i)) ∧
      (B * B * H).Lim T ((Slot.ampTest (X.tgt * S.tgt) A.tgt H.tgt).lab
        ((Slot.amp X.tgt S.tgt).lab L))

end OAI.NumberTheory.BSD.RADCOM.Split
