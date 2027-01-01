/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Play.Page
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lookup.Rep

/-! # Seats and raised permutations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab

variable {I U : NSA.Obj.{0}}

/-- The internal permutation of `U` obtained by transporting the permutation `p` of `I` along the
embedding `e`. -/
@[internal] def raise (e : Patch I U) (p : HPerm I) : HPerm U :=
  ★(Equiv.Perm.viaEmbedding p e)

theorem raise_hit (e : Patch I U) (p i) : raise e p (e i) = e (p i) := by
  standardize; exact Equiv.Perm.viaEmbedding_apply ..

theorem raise_miss {e : Patch I U} (p) {u} (k : ∀ i, u ≠ e i) :
    raise e p u = u := by
  standardize with k
  exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨i,h⟩; exact k i h.symm)

/-- The type `FieldPatch J I Bank` of seats, `J` embeddings of `I` into the bank. -/
abbrev Seats (I : NSA.Obj.{0}) := FieldPatch J I Bank
/-- The type `HFin J ×ᵢ I` of tags. -/
abbrev Tags (I : NSA.Obj.{0}) := HFin J ×ᵢ I
/-- The natural number `J * hcard I`. -/
abbrev spanN (I : NSA.Obj.{0}) := J * hcard I

/-- The conditions that `hcard I` is a modulus of `accuracy` and that each seat `e t` lies below
`spanN I`. -/
structure Seating (e : Seats I) : Prop where
  size : accuracy.Mod (hcard I)
  early (t) : hval (e t) < spanN I

theorem seat [fin : HFinite I] (small : accuracy.Mod (hcard I)) :
    ∃ e : Seats I, Seating e := by
  suffices ∃ e : Seats I, ∀ t, hval (e t) < spanN I by
    exact ⟨_,small,this.choose_spec⟩
  have k : spanN I ≤ N := by unfold spanN; xrtrop +cash
  standardize with k fin
  rename_i j
  let := Fintype.ofFinite I
  let e : Fin j × I ≃ Fin (j*Nat.card I) :=
    Fintype.equivFinOfCardEq (by simp [Nat.card_eq_fintype_card])
  exact ⟨e.toEmbedding.trans (Fin.castLEEmb k),fun t => (e t).isLt⟩

/-- The internal permutation of tags applying `p` to the `I` component. -/
@[internal] def reindex (p : HPerm I) : HPerm (Tags I) :=
  ★(Equiv.prodCongr (Equiv.refl _) p)
@[simp] theorem reindex_apply (p : HPerm I) (j i) :
    reindex p (ipair j i) = ipair j (p i) := by standardize; rfl

/-- The permutation of the bank obtained by raising the reindexed `p` along the seats `e`. -/
def bankSpin (e : Seats I) (p : HPerm I) : HPerm Bank := raise e (reindex p)

/-- The type `I ⟶ᵢ fixed ℤ` of integer vectors on `I`. -/
abbrev IV (I : NSA.Obj.{0}) := I ⟶ᵢ fixed ℤ

/-- Replicate coefficients, zero elsewhere. -/
@[internal] def stamp (e : Seats I) (v : IV I) : Weights :=
  ★(Function.extend e (fun t => v t.2) (fun _ => 0))

variable (e : Seats I)

@[simp] theorem stamp_hit (v t) : stamp e v (e t) = v (isnd t) := by
  standardize; exact e.injective.extend_apply ..

theorem stamp_miss (v b) (k : ∀ t, b ≠ e t) : stamp e v b = 0 := by
  standardize with k
  exact Function.extend_apply' _ _ _ (by rintro ⟨t,h⟩; exact k t h.symm)

theorem bank_cases (b) :
    (∃ j i, b = e (ipair j i)) ∨ ∀ t, b ≠ e t := by
  standardize; apply or_iff_not_imp_left.mpr; simp

theorem stamp_spin (p : HPerm I) (v w : IV I)
    (h : ∀ i, v (p i) = w i) (b) :
    stamp e v (bankSpin e p b) = stamp e w b := by
  unfold bankSpin
  rcases bank_cases e b with ⟨j,i,rfl⟩ | k
  · rw [raise_hit]; simp [h]
  · rw [raise_miss _ k,stamp_miss e _ _ k,stamp_miss e _ _ k]

variable {e}

theorem Seating.le (h : Seating e) : spanN I ≤ N := by
  unfold spanN; xtrop +cash only [h.size]

theorem Seating.span (h : Seating e) :
    (spanN I : ℝˢ) ≼ₐ[accuracy.v] J := by
  unfold spanN; xtrop +cash only [h.size]

theorem Seating.short (h : Seating e) (v b) (le : spanN I ≤ hval b) :
    stamp e v b = 0 :=
  stamp_miss e v b (by rintro t rfl; exact (h.early t).not_ge le)

end OAI.NumberTheory.RankCircuits.XTR.Player
