/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Record
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Variation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-! # Spectator stability service class -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- The hypothesis that recorded degrees on a directed portfolio are stable under adding spectator
slots. -/
class SpectatorService : Prop where
  stable
      {s : Kit} [s.Law] [s.CostLimit] [s.Recovery]
      {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Biexact]
      [G.Length] [G.Complete] [G.ProductLength]
      {Φ : s.N.Map G} [Φ.Sym] [Φ.PP] {S : Slots Φ}
      {Ω : Samples} {I : Type 1} [Preorder I] [Nonempty I] [IsDirectedOrder I]
      {d : Portfolio s Ω I} {r : d.Record Φ} (hr : r.StageLaw S)
      {C C' J D E : Type} [Fintype C] [Fintype C'] [Fintype J]
      [Fintype D] [Fintype E] [Nonempty C] [Nonempty C'] [Nonempty J]
      [Nonempty D] [Nonempty E] {y : Φ.Link} (z : Φ.Link)
      (e : C ⊕ C' ≃ J) (a : D ↪ C) (b : E ↪ J) (j : D ↪ E)
      {Y : HMat D} {ι : Type} [Fintype ι] {p : Pens ι G.Cut} :
    (∀ d, b (j d) = e (.inl (a d))) → 0 ≤ Y →
    p.Nonneg → (∀ i, S.Vis C y (p.tgt i)) → ∀ t,
      ((S.read b (y * z)).v (Y.push (QMat.select j).adj)).P
        (p.map (S.cylinder e y z)) t =
      ((S.read a y).v Y).P p t * (S.host C' z).rk

end OAI.NumberTheory.BSD.RADCOM.C10
