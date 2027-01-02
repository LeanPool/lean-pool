/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Test
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Sync
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.VenueTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Label.LimDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkOps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.MapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Splitting from bipartite tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Task interface producing splittings from bipartite tests. -/
class ExecuteTask : Prop where
  execute
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym]
    [Splitting C] (tail : Tail C)
    (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (align : Exchange.Alignable K)
    (B H : F.UPLink) (hB : 0 < B.tgt.rk) (hH : 0 < H.tgt.rk)
    (L : Label (B.tgt * B.tgt).End K) (hL : L.IsCocycle)
    (T : ∀ i, Label (B.src i * B.src i * H.src i).End K) (hT : ∀ i, Test (T i))
    (lim : (B * B * H).Lim T ((Slot.right _ H.tgt).lab L)) :
    ∃ M, L.Splits M

end OAI.NumberTheory.BSD.RADCOM.Split
