/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Kiln.Stamp

/-! # Forking batches into coins -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
attribute [local implicit_reducible] Shape.code

namespace Pick

variable (F : Frame) {a b : Shape F.g} (x : Bundle F.C.tokens (a.prod b))

/-- The equivalence between `Fin x.l.size` and the index type of `x.l`. -/
abbrev io : Fin x.l.size ≃ x.l.I := (Fintype.equivFin _).symm

/-- Normalize for Inventory split (slot indexing, coded shapes). -/
abbrev fork : F.C.Fork where
  n := x.l.size
  arg j := x.l.slot (io F x j)
  K := a.code
  I := b.code
  e := (LinearEquiv.piCongrLeft _ (fun j => (F.C.tokens.shape (x.l.slot j)).Sig)
      (io F x)).trans (x.coords.symm.trans (a.codeIso.prodCongr b.codeIso))

/-- The coin of shape `a` given by the `k` part of the fork of `x`. -/
abbrev k : Coin F a := ⟨(fork F x).k,a.codeIso.symm⟩
/-- The coin of shape `b` given by the `i` part of the fork of `x`. -/
abbrev i : Coin F b := ⟨(fork F x).i,b.codeIso.symm⟩

/-- The reindexing from the context of the fork's input to the context of `x`. -/
def unfoldView : (fork F x).input.ctx.Reindex x.ctx where
  a := io F x
  b := Equiv.arrowCongr (.refl _) (a.codeIso.prodCongr b.codeIso).symm.toEquiv
  ha _ := rfl
  hb _ _ := rfl

theorem total (g : F.C.Tok → ℝ) :
    (fork F x).src.total g = x.l.total g :=
  (io F x).sum_comp (fun j => g (x.l.slot j))

theorem vol : (fork F x).shape.vol = (a.prod b).vol := by
  rw [Shape.vol_eq_of_iso (fork F x).e]
  exact (Shape.vol_eq_of_iso (a.codeIso.prodCongr b.codeIso)).symm

theorem dmax_src : dmax F (fork F x).src = dmax F x.l := by
  apply eq_of_forall_ge_iff; intro d
  rw [dmax_le,dmax_le,← (io F x).forall_congr_right]
  rfl

theorem depth : ((fork F x).depth : ℝ) = dmax F x.l + 1 := by
  rw [← dmax_src,Catalog.Fork.depth,Nat.cast_add,Nat.cast_one]; rfl

theorem fits (s : x.l.size ≤ F.s.M) (v : (a.prod b).vol ≤ F.s.M)
    (g : x.l.All (Catalog.Tok.Fits F.s.M)) : (fork F x).Fits F.s.M :=
  ⟨s,by rwa [vol],fun _ => g _⟩

private theorem eq_tap {c d : Ctx F.C.tokens.Sym} (r : c.Reindex d)
    {p : F.toPalette.Table} (hp : Db.Invariant p) {A B : Type}
    (e : A ≃ B) (f : c.Ω → F.g.Rep → A) (g : d.Ω → F.g.Rep → B)
    (h : ∀ u j, e (f u j) = g (r.b u) j) (v a) :
    p.cost v (c.tap a f) = p.cost v (d.tap a g) := by
  refine (Block.Same.tap r _ _ _ ?_).cost hp
  intro u v; simp [funext_iff, ← h]

variable {p : F.toPalette.Table} (hp : Db.Invariant p)
include hp

theorem proj (v d) :
    p.cost v (x.proj 0 d) = p.cost v ((fork F x).input.proj 0 d) :=
  eq_tap F (unfoldView F x).symm hp b.codeIso.toEquiv
    (fun u j => (u j).2) (fun u j => (u j).2) (fun _ _ => rfl) v d

theorem rebate (B) : p.rebate B x = p.rebate B (fork F x).input := by
  simp [Db.rebate,proj F x hp]

theorem minusK :
    p.minusK x (k F x).batch =
      p.minusK (fork F x).input (.single F.C.tokens (fork F x).k) := by
  let r := ((x.prodView (k F x).batch).trans
    ((unfoldView F x).symm.prod (Bundle.turnView ..))).trans
    ((fork F x).input.prodView _).symm
  refine eq_tap F r hp (a.codeIso.prodCongr b.codeIso).toEquiv
    (fun u j => (show a.Sig × b.Sig from (u j).1) - (show a.Sig × b.Sig from ((u j).2,0)))
    (fun u j => (show (fork F x).K.shape.Sig × (fork F x).I.shape.Sig from (u j).1) -
      (show (fork F x).K.shape.Sig × (fork F x).I.shape.Sig from ((u j).2,0))) ?_ none 1
  intro u j
  change (a.codeIso.prodCongr b.codeIso) ((u j).1 - ((u j).2,0)) = _
  rw [map_sub,LinearEquiv.prodCongr_apply,LinearEquiv.prodCongr_apply,map_zero]
  rfl

theorem minusI :
    p.minusI (i F x).batch x =
      p.minusI (.single F.C.tokens (fork F x).i) (fork F x).input := by
  let r := (((i F x).batch.prodView x).trans
    (Ctx.Reindex.prod (Bundle.turnView ..) (unfoldView F x).symm)).trans
    (Bundle.prodView ..).symm
  exact eq_tap F r hp b.codeIso.toEquiv
    (fun u j => (show b.Sig from (u j).1) - (show b.Sig from (u j).2.2))
    (fun u j => (show (fork F x).I.shape.Sig from (u j).1) -
      (show (fork F x).I.shape.Sig from (u j).2.2)) (fun _ _ => map_sub b.codeIso _ _) none 1

omit hp

/-- The total of the rate keys `p.rkey` over the slot list of the bundle `y`. -/
def TotalRates (p : F.toPalette.Table) {a : Shape F.g} (y : Bundle F.C.tokens a) :=
  y.l.total p.rkey

/-- Cut estimates in original coordinates. -/
structure Cut (p : F.toPalette.Table) : Prop where
  proj : |p.proj x - TotalRates F p (i F x).batch| ≤ (F.s.M : ℝ)⁻¹
  rate : |TotalRates F p x - (TotalRates F p (k F x).batch + TotalRates F p (i F x).batch)| ≤
    (F.s.M : ℝ)⁻¹
  abs_ker : p.minusK x (k F x).batch ≤ TotalRates F p x + F.s.slack (a.prod b).vol
  abs_img : p.minusI (i F x).batch x ≤ TotalRates F p (i F x).batch + F.s.slack (a.prod b).vol

include hp in
theorem cut (h : Inv.Palette.Cut p (fork F x)) : Cut F x p := by
  constructor <;> simp only [TotalRates]; all_goals repeat rw [Coin.total]
  · rw [Db.proj,proj F x hp]; exact h.proj
  · rw [← total F x,← sub_sub]; exact h.rate
  · rw [minusK F x hp, ← vol F x, ← total F x]; exact h.abs_ker
  · rw [minusI F x hp, ← vol F x]; exact h.abs_img

end Pick
end OAI.NumberTheory.EllipticRank.Forge
