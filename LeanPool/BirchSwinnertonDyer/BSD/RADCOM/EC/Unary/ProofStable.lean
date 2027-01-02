/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover

/-! Stable evaluating sets. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Function

/-- Hypothesis class: for degree `d > 0`, evaluation at `d` distinct points with sum not equal to
`a` is bijective on sections. -/
public class UnaryStableInput : Prop where
  eval {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F} (h : L.HasDiv d a) (hd : 0 < d)
    {ι : Type} [Fintype ι] (hι : (Fintype.card ι : ℤ) = d)
    (x : ι → E.Point F) (hi : Injective x) (hx : ∑ i, x i ≠ a) :
    Bijective (fun s : L.sects => fun i : ι => s.val (R := .of F F) (x i).toProj)

lemma exists_reps {G ι : Type} [AddCommGroup G] [Infinite G]
    [Finite ι] (K : AddSubgroup G) [Finite K] :
    ∃ x : ι → G, Injective (fun i : ι × K => x i.1 + i.2.val) := by
  cases nonempty_fintype ι
  let e : (G ⧸ K) × K ≃ G := AddSubgroup.addGroupEquivQuotientProdAddSubgroup.symm
  have : Infinite (G ⧸ K) :=
    not_finite_iff_infinite.mp fun _ =>
        (not_finite_iff_infinite.mpr ‹Infinite G›) (Finite.of_equiv _ e)
  let f : ι ↪ (G ⧸ K) := ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding _)
  choose x hx using (fun i => QuotientAddGroup.mk'_surjective K (f i))
  have hm (a : K) : QuotientAddGroup.mk' K a.val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr a.property
  refine ⟨x, ?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change x i + a.val = x j + b.val at h
  have e := congrArg (QuotientAddGroup.mk' K) h
  rw [map_add,map_add,hx,hx,hm,hm] at e
  obtain rfl := f.injective (add_right_cancel e)
  exact Prod.ext rfl (Subtype.ext (add_left_cancel h))

end OAI.NumberTheory.BSD.RADCOM
