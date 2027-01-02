/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.RadixSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Compact
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Radix.Pair

/-! # Consequences of `PairAPI` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

variable {I C α : Type} [Finite I]

variable [Bus α] [Finite (Pin α)]

section Color
variable [Bus C] [Finite (Pin C)]

open scoped Classical in
/-- A chosen permutation matching two colorings, supplied by `PairAPI`. -/
def matchColor : (I → C) → (I → C) → Equiv.Perm I := (PairAPI.pair I C).choose

open scoped Classical in
lemma matchColor_eq (a b : I → C)
    (h : ∀ z, pop (fun i => a i = z) = pop (fun i => b i = z)) (i : I) :
    b (matchColor a b i) = a i :=
  (PairAPI.pair I C).choose_spec.1 a b h i

open scoped Classical in
/-- Moves the entries of `x` forward along the matching of colorings `a` and `b`. -/
def scatterColor (a b : I → C) (x : I → α) : I → α :=
  fun i => x ((matchColor a b).symm i)

open scoped Classical in
/-- Pulls the entries of `x` back along the matching of colorings `a` and `b`. -/
def gatherColor (a b : I → C) (x : I → α) : I → α :=
  fun i => x (matchColor a b i)

open scoped Classical in
@[wire_rule] lemma scatterColor_gates :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      scatterColor p.1 p.2.1 p.2.2) (pairCost I C α) :=
  ((PairAPI.pair I C).choose_spec.2 α).2

open scoped Classical in
@[wire_rule] lemma gatherColor_gates :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      gatherColor p.1 p.2.1 p.2.2) (pairCost I C α) :=
  ((PairAPI.pair I C).choose_spec.2 α).1

end Color

open scoped Classical in
lemma matchColor_prop (a b : I → Prop) (h : pop a = pop b) (i : I) :
    b (matchColor a b i) ↔ a i := by
  apply Iff.of_eq
  apply matchColor_eq
  intro z
  by_cases hz : z
  · simpa [hz] using h
  · simp only [hz, eq_iff_iff, iff_false]
    let := Fintype.ofFinite I
    unfold pop at *
    simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]

open scoped Classical in
/-- The gate cost bound for compaction, in terms of the number of indices and the width of the
entries. -/
@[oom_hint] def compactCost (I α : Type) [Bus α] :=
  2 ^ shield 1000100 * (1 + Nat.card I) *
  (1 + width α + Nat.clog 2 (Nat.card I))

open scoped Classical in
/-- Send mask to a prefix. Order within mask or complement unspecified. -/
def compact (p : I → Prop) : I ≃ Fin (Nat.card I) :=
  (matchColor p (fun i => (Finite.equivFin I i).val < pop p)).trans (Finite.equivFin I)

open scoped Classical in
lemma compact_lt (p : I → Prop) (i : I) : (compact p i).val < pop p ↔ p i := by
  refine matchColor_prop p (fun j => (Finite.equivFin I j).val < pop p) ?_ i
  symm
  conv => rhs; rw [← pop_fin _ _ (pop_le p)]
  exact Nat.card_congr ((Finite.equivFin I).subtypeEquiv (fun _ => Iff.rfl))

open scoped Classical in
lemma compact_symm (p : I → Prop) (i : Fin (Nat.card I)) :
    p ((compact p).symm i) ↔ i.val < pop p := by
  rw [← compact_lt p, Equiv.apply_symm_apply]

open scoped Classical in
/-- Reorders `x` by the compaction permutation of the mask `p`. -/
def pack (p : I → Prop) (x : I → α) : Fin (Nat.card I) → α :=
  fun i => x ((compact p).symm i)

open scoped Classical in
/-- Undoes `pack`, restoring the original order. -/
def unpack (p : I → Prop) (x : Fin (Nat.card I) → α) : I → α :=
  fun i => x (compact p i)

open scoped Classical in
@[wire_rule] lemma pack_gates :
    Gates (fun p : (I → Prop) × (I → α) => pack p.1 p.2) (compactCost I α) := by
  let := Bus.finite α
  change Gates (fun p : (I → Prop) × (I → α) =>
    let n := pop p.1
    let y := scatterColor p.1 (fun i => (Finite.equivFin I i).val < n) p.2
    fun i => y ((Finite.equivFin I).symm i)) _
  wire
  oom [prop_size]

open scoped Classical in
@[wire_rule] lemma unpack_gates :
    Gates (fun p : (I → Prop) × (Fin (Nat.card I) → α) => unpack p.1 p.2)
      (compactCost I α) := by
  let := Bus.finite α
  change Gates (fun p : (I → Prop) × (Fin (Nat.card I) → α) =>
    let n := pop p.1
    gatherColor p.1 (fun i => (Finite.equivFin I i).val < n)
      (fun i => p.2 (Finite.equivFin I i))) _
  wire
  oom [prop_size]

end OAI.NumberTheory.HeckeWeil.Flats.Speed
