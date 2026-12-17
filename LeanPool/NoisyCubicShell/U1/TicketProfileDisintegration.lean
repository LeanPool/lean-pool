/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.HighLiftBasisChance
public import Mathlib.Data.List.OfFn

/-! # Ticket Profile Disintegration -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

variable {I T L F V : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  [DecidableEq L] [Field F] [AddCommGroup V] [Module F V]

omit [Fintype T] [DecidableEq T] in
/-- Number of assignments satisfying an event can be bounded by summing conditional
counts over a common, possibly nonuniform, revealed finite profile. -/
theorem card_le_profile_fraction (p : T → L) (A B : Finset T) (E : ℝ) (hE : 0 ≤ E)
    (hab : A.image p ⊆ B.image p)
    (hc :
      ∀ l ∈ A.image p,
        ((A.filter (fun x => p x = l)).card : ℝ) ≤
          E * ((B.filter (fun x => p x = l)).card : ℝ)) :
    (A.card : ℝ) ≤ E * (B.card : ℝ) :=
  by
  rw [card_eq_sum_card_image p A, card_eq_sum_card_image p B, Nat.cast_sum, Nat.cast_sum,
    mul_sum]
  refine (sum_le_sum hc).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hab fun _ _ _ => by positivity

/-- The exact high ticket choices at each position of a given low profile. -/
def profileTicketFiber (p : T → L) (l : L) : Finset T :=
  univ.filter (fun t => p t = l)

/-- A choice of one ticket at every position, with every low profile value already fixed. -/
abbrev ProfileWords (p : T → L) (l : I → L) :=
  ∀ i, ↥(profileTicketFiber p (l i))

/-- The exact profile word finset in the product of the original ticket spaces. -/
def wordsOfProfile (p : T → L) (l : I → L) : Finset (I → T) :=
  univ.filter (fun x => (fun i => p (x i)) = l)

/-- Independent coordinates of the revealed profile are uniform on their true fibers.
This equivalence is used for cardinality, without assuming equal-size profile fibers. -/
def profileWordEquiv (p : T → L) (l : I → L) : ↥(wordsOfProfile p l) ≃ ProfileWords p l
    where
  toFun x i := ⟨x.val i, mem_filter.mpr ⟨mem_univ _, congrFun (mem_filter.mp x.property).2 i⟩⟩
  invFun
    y :=
    ⟨fun i => (y i : T),
      mem_filter.mpr ⟨mem_univ _, funext fun i => (mem_filter.mp (y i).property).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Product of the scalar images of the actual conditional ticket fibers. -/
def profileHighScalars (p : T → L) (s : T → F) (l : I → L) (i : I) : Finset F := by
  classical exact (profileTicketFiber p (l i)).image s

/-- The true high scalar at each ticket position, equivalent to the ticket itself
once the low profile is revealed and the native high scalar is injective on each fiber. -/
def profileHighScalarEquiv (p : T → L) (s : T → F) (l : I → L)
    (hs : ∀ q : L, Set.InjOn s (↑(profileTicketFiber p q))) :
    ProfileWords p l ≃ LiftSpace (profileHighScalars p s l) := by
  classical
  apply
    Equiv.ofBijective
      (fun (x : ProfileWords p l) i => ⟨s (x i : T), mem_image_of_mem s (x i).property⟩)
  constructor
  · intro x y e
    funext i
    exact
      Subtype.ext
        (hs (l i) (x i).property (y i).property (congrArg Subtype.val (congrFun e i)))
  · intro y
    have h (i : I) : ∃ t ∈ profileTicketFiber p (l i), s t = (y i : F) :=
      mem_image.mp (y i).property
    choose x hx he using h
    exact ⟨fun i => ⟨x i, hx i⟩, funext fun i => Subtype.ext (he i)⟩

omit [DecidableEq T] in
/-- Profile-conditioned high lift guarantee in the original ticket space. The per-site
atom denominator is the true size of its conditional fiber. -/
theorem profileHighCount_le (p : T → L) (s : T → F) (v : I → V) (l : I → L) (h : V)
    (S : Finset (I → T)) (hS : ∀ x ∈ S, (fun i => p (x i)) = l ∧ (∑ i, s (x i) • v i) = h)
    (hs : ∀ q : L, Set.InjOn s (↑(profileTicketFiber p q)))
    (hInhabited : (wordsOfProfile p l).Nonempty) (b : Finset I)
    (hBasis : LinearIndependent F (fun i : ↥b => v i.val)) (P : ℝ) (hP : 0 ≤ P)
    (hAtom : ∀ i ∈ b, (1 : ℝ) / ((profileTicketFiber p (l i)).card : ℝ) ≤ P) :
    (S.card : ℝ) ≤ P ^ b.card * ((wordsOfProfile p l).card : ℝ) := by
  classical
  let A := profileHighScalars p s l
  let e := (profileWordEquiv p l).trans (profileHighScalarEquiv p s l hs)
  have hA (i : I) : (A i).Nonempty :=
    by
    obtain ⟨x, hx⟩ := hInhabited
    exact ⟨((e ⟨x, hx⟩ i) : F), (e ⟨x, hx⟩ i).property⟩
  let f : ↥S → ↥(liftSolutions A v h) := fun x =>
    ⟨e ⟨x.val, mem_filter.mpr ⟨mem_univ _, (hS x.val x.property).1⟩⟩,
      mem_filter.mpr ⟨mem_univ _, (hS x.val x.property).2⟩⟩
  have hf : Function.Injective f := by
    intro x y e'
    apply Subtype.ext
    exact
      congrArg (fun z : ↥(wordsOfProfile p l) => z.val)
        (e.injective (congrArg Subtype.val e'))
  have hct : S.card ≤ (liftSolutions A v h).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hct' : (S.card : ℝ) ≤ ((liftSolutions A v h).card : ℝ) := by exact_mod_cast hct
  have hcast : (Fintype.card (LiftSpace A) : ℝ) = ((wordsOfProfile p l).card : ℝ) := by
    exact_mod_cast
      (by simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm :
        Fintype.card (LiftSpace A) = (wordsOfProfile p l).card)
  have hC : ∀ i ∈ b, (1 : ℝ) / ((A i).card : ℝ) ≤ P :=
    by
    intro i hi
    dsimp [A, profileHighScalars]
    rw [card_image_of_injOn (hs (l i))]
    exact hAtom i hi
  have hp : 0 < (Fintype.card (LiftSpace A) : ℝ) :=
    by
    rw [hcast]
    exact_mod_cast card_pos.mpr hInhabited
  have hb := (div_le_iff₀ hp).mp (liftSolutions_fraction_le_basis A v h b hBasis hA P hP hC)
  rw [hcast] at hb
  exact hct'.trans hb

end
end U1.Chi
