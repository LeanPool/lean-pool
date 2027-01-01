/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaussA
public import LeanPool.MandelbrotLocalConnectivity.HypJC
public import LeanPool.MandelbrotLocalConnectivity.MilSTop
public import LeanPool.MandelbrotLocalConnectivity.MrB
public import LeanPool.MandelbrotLocalConnectivity.QchA

/-! # The top theorem without [McM94, Theorem 8.1] and [Sch04]

What the chain uses of these two sources is one statement: a parameter that is the only one with
its itinerary is not joined to another parameter in its rational fiber `RFiber`. This is the field
`rfiber` of `LiteratureB`; it is proved in `MLC/FbrK.lean`
(`Fbr.itin_fiber`), paper proof in `notes-review/Fibers-proof.md`. The theorems of the two sources
themselves are NOT proved: see Section 10 of the note. -/

public section

namespace MLC
open MLC.Fib MLC.StarRot
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Lit

/-- the surface and plane facts, all proved -/
lemma Fbr.base : BaseFacts :=
  have hUn := Uz.planeUnif
  have hRM := MilS.itf.riem
  ⟨hUn, hRM, Mr.smoothMRMT, Cara.caratheodory schoenflies, HypJ.hypJordan hRM schoenflies,
    schoenflies, Gauss.area hUn, Gauss.gaussBonnet fun S hS => (Gauss.area hUn S hS).le,
    Near.schottky hUn, Flw.flower, Qch.charts⟩

end MLC
