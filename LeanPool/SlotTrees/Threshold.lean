/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import LeanPool.SlotTrees.Ranks
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Pow

/-!
# Threshold decoding for the exact-volume completion

At each threshold count the starts and ends of the auxiliary labels at
or above it.  They cancel, up to the number of unmatched starts.  The
argument uses occurrences, so it allows equal coordinates, arbitrary
reassignments, zero durations, and slack in matched rows.
-/

@[expose] public section

namespace SlotTree.ThreeLists
open Finset
noncomputable section

variable {k m t B r q d : ℕ} {P : ThreeLists k}

open scoped Classical in
private def desc (f : Fin m → ℕ) := Tuple.sort (fun i => OrderDual.toDual (f i))

open scoped Classical in
private theorem high_rank (f : Fin m → ℕ) (u : ℕ) (i : Fin m) :
    i.val < #{j | u ≤ f j} ↔ u ≤ f (desc f i) := by
  let e := desc f
  have hh : #{j | u ≤ f j} = #{j | u ≤ f (e j)} := by
    symm
    apply card_bij' (fun j _ => e j) (fun j _ => e.symm j)
    · exact fun j h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    · exact fun j h => mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp h).2⟩
    · exact fun _ _ => e.symm_apply_apply _
    · exact fun _ _ => e.apply_symm_apply _
  rw [hh]
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  intro b a hab hb
  exact le_trans hb (show f (e b) ≤ f (e a) from
    Tuple.monotone_sort (fun j => OrderDual.toDual (f j)) hab)

open scoped Classical in
/-- Skip the d largest requests and use the largest available ends. -/
theorem match_thresholds (x y : Fin m ↪ Fin k)
    (bounds : ∀ u, #{i | u ≤ P.start (x i) + P.duration (y i)} ≤
      #{i | u ≤ P.finish i} + d) : Nonempty (Matching P (m - d)) := by
  let R := fun i => P.start (x i) + P.duration (y i)
  have size := Fintype.card_le_of_injective x x.injective
  simp only [Fintype.card_fin] at size
  let a : Fin (m - d) ↪ Fin m :=
    ⟨fun i => ⟨i.val + d, by omega⟩,
      fun i j h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  let b : Fin (m - d) ↪ Fin k := Fin.castLEEmb (by omega)
  let p := a.trans (desc R).toEmbedding
  refine ⟨⟨p.trans x, p.trans y, b.trans (desc P.finish).toEmbedding, ?_⟩⟩
  intro i
  let u := R (p i)
  have hi : i.val + d < #{j | u ≤ R j} :=
    (high_rank R u (a i)).mpr le_rfl
  change u ≤ P.finish (desc P.finish (b i))
  apply (high_rank P.finish u _).mp
  change i.val < _
  have h : #{j | u ≤ R j} ≤ #{j | u ≤ P.finish j} + d := bounds u
  omega

variable {J : Type}

open scoped Classical in
/-- Every subset misses at most as many labels as the entire list. -/
private theorem counts {α : Type} [Fintype α] [DecidableEq α]
    {f : Fin r → α} (hf : Function.Injective f) (s : Finset α) :
    #{i | f i ∈ s} ≤ s.card ∧ s.card + r ≤ #{i | f i ∈ s} + Fintype.card α := by
  have aux (a : Finset α) : #{i | f i ∈ a} ≤ a.card :=
    card_le_card_of_injOn f (fun _ hi => (mem_filter.mp hi).2) hf.injOn
  refine ⟨aux s, ?_⟩
  have h := aux sᶜ
  simp only [mem_compl, card_compl] at h
  have e := card_filter_add_card_filter_not (s := univ) (fun i => f i ∈ s)
  rw [card_univ, Fintype.card_fin] at e
  have := card_le_univ s
  omega

open scoped Classical in
/-- Auxiliary starts and ends have identical coordinates. Auxiliary
durations are unconstrained apart from nonnegativity. -/
def extend (P : ThreeLists k) (t B : ℕ) (e : Fin m ≃ Fin k ⊕ J)
    (w v : J → ℕ) : ThreeLists m where
  start i := Sum.elim (fun a => t * P.start a) w (e i)
  duration i := Sum.elim (fun a => 4 * B + t * P.duration a) v (e i)
  finish i := Sum.elim (fun a => 4 * B + t * P.finish a) w (e i)

open scoped Classical in
theorem decode_thresholds (ht : 0 < t) (e : Fin m ≃ Fin k ⊕ J)
    (w v : J → ℕ) (hw : ∀ j, 2 * B ≤ w j ∧ w j < 5 * B)
    (he : ∀ i, t * P.finish i < B)
    (N : (extend P t B e w v).Matching r) :
    ∃ a, k ≤ a + 2 * (m - r) ∧ Nonempty (Matching P a) := by
  let : Fintype J := Fintype.ofInjective (fun j => e.symm (.inr j))
    (e.symm.injective.comp Sum.inr_injective)
  let X := fun i => e (N.x i)
  let Y := fun i => e (N.y i)
  let Z := fun i => e (N.z i)
  have ix : Function.Injective X := e.injective.comp N.x.injective
  have iy : Function.Injective Y := e.injective.comp N.y.injective
  have iz : Function.Injective Z := e.injective.comp N.z.injective
  have card : Fintype.card (Fin k ⊕ J) = m := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  let L := (univ : Finset (Fin k)).disjSum (∅ : Finset J)
  let A := univ.filter (fun i => Y i ∈ L)
  have loss : k + r ≤ A.card + m := by
    have hh := (counts iy L).2
    rw [card] at hh
    simpa only [A, L, card_disjSum, card_univ, Fintype.card_fin, card_empty, add_zero] using hh
  let a := fun i => (A.equivFin.symm i).val
  have ia : Function.Injective a := Subtype.val_injective.comp A.equivFin.symm.injective
  let D := fun z => Sum.elim (fun i => 4 * B + t * P.finish i) w z
  have fits (i : Fin r) :
      Sum.elim (fun b => t * P.start b) w (X i) +
        Sum.elim (fun b => 4 * B + t * P.duration b) v (Y i) ≤ D (Z i) := N.fits i
  have long (i : Fin A.card) : ∃ b c, X (a i) = .inl b ∧ Y (a i) = .inl c := by
    have hl := (mem_filter.mp (A.equivFin.symm i).property).2
    change Y (a i) ∈ L at hl
    have h := fits (a i)
    have bound : D (Z (a i)) < 5 * B := by
      cases Z (a i) with
      | inl j => simp only [D, Sum.elim_inl]; have := he j; omega
      | inr j => exact (hw j).2
    cases hy : Y (a i) with
    | inr j => simp [hy, L] at hl
    | inl c =>
      cases hx : X (a i) with
      | inl b => exact ⟨b, c, rfl, rfl⟩
      | inr j =>
        simp only [hy, hx, Sum.elim_inl, Sum.elim_inr] at h
        have := (hw j).1
        omega
  choose x y hxy using long
  let sx : Fin A.card ↪ Fin k :=
    ⟨x, fun i j h => ia (ix ((hxy i).1.trans (by rw [h, (hxy j).1])))⟩
  let ly : Fin A.card ↪ Fin k :=
    ⟨y, fun i j h => ia (iy ((hxy i).2.trans (by rw [h, (hxy j).2])))⟩
  refine ⟨A.card - (m - r), by omega, match_thresholds sx ly ?_⟩
  intro u
  let R := univ.filter (fun i => u ≤ P.start (sx i) + P.duration (ly i))
  let T := 4 * B + t * u
  let U := univ.filter (fun j => T ≤ w j)
  let K := (∅ : Finset (Fin k)).disjSum U
  let H := (univ.filter (fun j => u ≤ P.finish j)).disjSum U
  let I := univ.filter (fun i => X i ∈ K)
  have ik : U.card + r ≤ I.card + m := by
    have hh := (counts ix K).2
    rw [card] at hh
    simpa only [I, K, card_disjSum, card_empty, zero_add] using hh
  have high (i : Fin r) (h : T ≤ D (Z i)) : Z i ∈ H := by
    cases hz : Z i with
    | inl j =>
      simp only [hz, D, T, Sum.elim_inl] at h
      exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, Nat.le_of_mul_le_mul_left
        (Nat.le_of_add_le_add_left h) ht⟩)
    | inr j =>
      rw [hz] at h
      exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, h⟩)
  have dis : Disjoint (R.image a) I := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    have hh := (mem_filter.mp h).2
    simp [K, (hxy j).1] at hh
  have count : (R.image a ∪ I).card ≤ H.card := by
    apply card_le_card_of_injOn Z _ iz.injOn
    intro i hi
    apply high
    apply le_trans _ (fits i)
    rcases mem_union.mp hi with h|h
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      rw [(hxy j).1, (hxy j).2]
      simp only [Sum.elim_inl, T]
      have hmul := Nat.mul_le_mul_left t (show u ≤ P.start (x j) + P.duration (y j)
        from (mem_filter.mp hj).2)
      rw [Nat.mul_add] at hmul
      omega
    · have h' := (mem_filter.mp h).2
      cases hx : X i with
      | inl j => simp [K, hx] at h'
      | inr j =>
        rw [hx] at h'
        exact le_trans (mem_filter.mp (inr_mem_disjSum.mp h')).2 (Nat.le_add_right _ _)
  rw [card_union_of_disjoint dis, card_image_of_injective _ ia] at count
  unfold H at count
  rw [card_disjSum] at count
  change R.card ≤ _ + (m - r)
  omega

open scoped Classical in
theorem extend_deficit (ht : 0 < t) (e : Fin m ≃ Fin k ⊕ J)
    (w v : J → ℕ) (hw : ∀ j, 2 * B ≤ w j ∧ w j < 5 * B)
    (he : ∀ i, t * P.finish i < B) (h : P.deficit q) :
    (extend P t B e w v).deficit ((q + 1) / 2) := by
  intro r N
  have hr := Fintype.card_le_of_injective N.x N.x.injective
  simp only [Fintype.card_fin] at hr
  obtain ⟨a, ha, ⟨N'⟩⟩ := decode_thresholds ht e w v hw he N
  have := h a N'
  omega

end
end SlotTree.ThreeLists
