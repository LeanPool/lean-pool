/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FlagAlphabet

/-! Lift a generating family through a cyclic kernel, with a bound
valid for every subgroup. We also obtain finite generation for the
subgroups of the original nilpotent model. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup

variable {W H : Type} [Group W] [Group H] {S T : Finset W} {i r n : ℕ} {x : W}

open Classical in
/-- The condition that every subgroup of `U` has a generating set of size at most `r`. -/
def RankLE (U : Subgroup W) (r : ℕ) :=
  ∀ V : Subgroup W, V ≤ U → ∃ X : Finset W, X.card ≤ r ∧ span X = V

open Classical in
theorem single_span (x : W) : span {x} = zpowers x := by rw [span, coe_singleton,
    zpowers_eq_closure]

open Classical in
theorem trivial_rank (U : Subgroup W) (h : ∀ x ∈ U, x = 1) : RankLE U 0 := by
  intro V hv
  refine ⟨∅, le_rfl,?_⟩
  rw [span, coe_empty, Subgroup.closure_empty]
  exact (bot_unique (fun x hx => mem_bot.mpr (h x (hv hx)))).symm

open Classical in
theorem select_lifts (f : W →* H) {V : Subgroup W} {Y : Finset H}
    (gen : span Y = V.map f) :
    ∃ X : Finset W, X.card ≤ Y.card ∧ span X ≤ V ∧ (span X).map f = V.map f := by
  have lift (y : ↥Y) : ∃ x ∈ V, f x = y.val :=
    gen.le (Subgroup.subset_closure y.property)
  choose x hx eq using lift
  let X := univ.image x
  have im : X.image f = Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      obtain ⟨t, _, rfl⟩ := mem_image.mp hu
      rw [eq]
      exact t.property
    intro hz
    exact mem_image.mpr ⟨_, mem_image_of_mem _ (mem_univ (⟨z, hz⟩ : ↥Y)), eq _⟩
  refine ⟨X, card_image_le.trans (by simp),?_,?_⟩
  · apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨t, _, rfl⟩ := mem_image.mp hz
    exact hx t
  rw [← span_image, im, gen]

open Classical in
theorem cyclic_lift (f : W →* H) [IsCyclic f.ker]
    {V : Subgroup W} {Y : Finset H} (gen : span Y = V.map f) :
    ∃ X : Finset W, X.card ≤ Y.card + 1 ∧ span X = V := by
  obtain ⟨X, card, le, eq⟩ := select_lifts f gen
  have c := Subgroup.isCyclic_of_le (inf_le_right : V ⊓ f.ker ≤ f.ker)
  obtain ⟨x, e⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp c
  refine ⟨X ∪ {x}, card_union_le _ _ |>.trans (by simpa using card),?_⟩
  rw [span, coe_union, Subgroup.closure_union, coe_singleton, ← zpowers_eq_closure, e]
  refine le_antisymm (sup_le le inf_le_left) ?_
  intro u hu
  obtain ⟨v, hv, ev⟩ := eq.ge (show f u ∈ V.map f from ⟨u, hu, rfl⟩)
  have b : v⁻¹ * u ∈ V ⊓ f.ker := ⟨V.mul_mem (V.inv_mem (le hv)) hu,
    by change f (v⁻¹ * u) = 1; rw [map_mul, map_inv, ev, inv_mul_cancel]⟩
  simpa using (span X ⊔ (V ⊓ f.ker)).mul_mem
    (show v ∈ span X ⊔ (V ⊓ f.ker) from (le_sup_left : span X ≤ span X ⊔ (V ⊓ f.ker)) hv)
    ((le_sup_right : V ⊓ f.ker ≤ span X ⊔ (V ⊓ f.ker)) b)

open Classical in
theorem RankLE.lift (f : W →* H) [IsCyclic f.ker] {U : Subgroup W}
    (h : RankLE (U.map f) r) : RankLE U (r + 1) := by
  intro V hv
  obtain ⟨Y, ny, eq⟩ := h (V.map f) (map_mono hv)
  obtain ⟨X, nx, g⟩ := cyclic_lift f eq
  exact ⟨X, nx.trans (Nat.succ_le_succ ny), g⟩

open Classical in
theorem Alphabet.rank (a : Alphabet S r) : RankLE (⊤ : Subgroup W) S.card := by
  have p (n : ℕ) (le : S.card ≤ n) : RankLE (⊤ : Subgroup W) n := by
    induction n generalizing W with
    | zero =>
      have : 0 < S.card := card_pos.mpr ⟨1, a.unit⟩
      omega
    | succ n ih =>
      by_cases trivial : ∀ z ∈ S, z = 1
      · intro V _
        exact ⟨∅, Nat.zero_le _, by
          rw [span, coe_empty, Subgroup.closure_empty]
          exact (bot_unique (fun x _ => mem_bot.mpr (a.all_one trivial x))).symm⟩
      push Not at trivial
      obtain ⟨x, hx, ne⟩ := trivial
      obtain ⟨t, ht, nt, c⟩ := a.central_letter a.stable hx ne
      let I := zpowers t
      let : I.Normal := central_normal (zpowers_le.mpr c)
      let f := QuotientGroup.mk' I
      have l := image_lt f a.unit ht nt ((QuotientGroup.eq_one_iff _).mpr (mem_zpowers _))
      let : IsCyclic f.ker := by rw [QuotientGroup.ker_mk']; exact isCyclic_zpowers _
      apply RankLE.lift f
      rw [map_top_of_surjective f (QuotientGroup.mk'_surjective I)]
      exact ih (a.quotient I) (by change (S.image f).card ≤ n; omega)
  exact p S.card le_rfl

end BGT.Layers
