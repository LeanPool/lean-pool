/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Theater

/-! # Lifts between shards and their composition -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Shard

/-- Replication coordinates for an enlargement of shards. -/
structure Lift (r s : Shard) where
  /-- The shard of replication fibers of the enlargement. -/
  fiber : Shard
  /-- The equivalence identifying labels of `s` with pairs of a fiber label and a label of `r`. -/
  coord : s.label ≃ fiber.label × r.label

/-- The product of two shards, with label type the product of their label types. -/
abbrev prod (r s : Shard) : Shard where
  label := r.label × s.label

namespace Lift
variable {r s t : Shard}

/-- The label type of the fiber of the lift `u`. -/
abbrev I (u : Lift r s) := u.fiber.label

/-- The identity lift of a shard, with one-point fiber. -/
abbrev one (r : Shard) : Lift r r where
  fiber := {label := Unit}
  coord := (Equiv.uniqueProd _ Unit).symm

/-- The lift from `r` to `f.prod r` with fiber `f`. -/
abbrev repeatBy (r f : Shard) : Lift r (f.prod r) where
  fiber := f
  coord := .refl _

/-- The composite of two lifts, whose fiber is the product of the two fibers. -/
abbrev trans (u : Lift r s) (v : Lift s t) : Lift r t where
  fiber := v.fiber.prod u.fiber
  coord := v.coord.trans <|
    (.trans (.prodCongr (.refl _) u.coord) (Equiv.prodAssoc ..).symm)

/-- Equal up to reindexing fibers (same relabeling across the base). -/
def Same (u v : Lift r s) : Prop :=
  ∃ e : u.I ≃ v.I, ∀ a, v.coord a = (e (u.coord a).1,(u.coord a).2)

lemma common {J : Type} [Finite J] {s : J → Shard} (u : (j : J) → Lift r (s j)) :
    ∃ (t : Shard) (v : Lift r t), ∀ j, ∃ w, ((u j).trans w).Same v := by
  classical
  let := Fintype.ofFinite J
  let f : Shard := {label := (j : J) → (u j).I}
  refine ⟨_, repeatBy r f, fun j => ?_⟩
  let d : Shard := {label := (i : {i // i ≠ j}) → (u i.val).I}
  let e : f.label ≃ d.label × (u j).I := (Equiv.piSplitAt j _).trans (.prodComm ..)
  let w : Lift (s j) (f.prod r) :=
    { fiber := d
      coord := ((Equiv.prodCongr e (.refl _)).trans (.prodAssoc ..)).trans
        (.prodCongr (.refl _) (u j).coord.symm)}
  refine ⟨w,e.symm, fun a => ?_⟩
  have h : (u j).coord (w.coord a).2 = ((e a.1).2,a.2) :=
    (u j).coord.apply_symm_apply _
  change a = (e.symm ((e a.1).1,((u j).coord (w.coord a).2).1),((u j).coord (w.coord a).2).2)
  rw [h,Prod.eta,e.symm_apply_apply,Prod.eta]

end Lift

lemma common {J : Type} [Finite J] (s : J → Shard) : ∃ t, ∀ j, Nonempty (Lift (s j) t) := by
  let u (j : J) : Lift .one (s j) :=
    {fiber := s j, coord := (Equiv.prodUnique _ Unit).symm}
  obtain ⟨t,_,h⟩ := Lift.common u
  exact ⟨t, fun j => (h j).nonempty⟩

end Shard

open Gems
namespace Shard.Lift
variable {r s : Shard} {t : Stage} (u : Lift r s)

/-- The equivalence of row labels of `s` with pairs of a fiber index and a row label of `r`. -/
def rep (t : Stage) : t.RowLabel s ≃ u.I × t.RowLabel r :=
  (Equiv.prodCongr u.coord (.refl _)).trans (.prodAssoc ..)

/-- The additive equivalence between fiber-indexed families of labels of `a` and labels of the
adjusted shape over `s`. -/
abbrev glue (a : Shape (t.g r)) :
    (u.I → a.Label) ≃+ (t.adjust s a).Label where
  toFun p b := p (u.rep t b).1 (u.rep t b).2
  invFun z i b := z ((u.rep t).symm (i,b))
  left_inv p := by
    funext i b
    dsimp
    rw [(u.rep t).apply_symm_apply]
  right_inv z := by
    funext b
    simp
  map_add' _ _ := rfl

/-- The cardinality of the fiber of the lift, as a real number. -/
abbrev size : ℝ := Fintype.card u.I

lemma size_pos : 0 < u.size := Nat.cast_pos.mpr Fintype.card_pos

lemma E (t : Stage) : t.E s = u.size * t.E r := by
  rw [Stage.E,Stage.E,Nat.card_congr (u.rep t),Nat.card_prod,Nat.cast_mul,
    Nat.card_eq_fintype_card (α := u.I)]
  unfold size
  ring

lemma Z (t : Stage) : t.Z s = u.size * t.Z r := by
  rw [Stage.Z,Stage.Z,u.E,mul_assoc]

end Shard.Lift
end OAI.NumberTheory.EllipticRank.Gate
