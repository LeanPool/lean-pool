/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Enlarge
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Positivity.Finset
public import LeanPool.EffectiveBGT.TotalGroup

/-! # Slices in the approximate-group development -/

@[expose] public noncomputable section

namespace BGT.LogRank
open Finset
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {A X W : Finset G}
  {c n k : ℕ}

open Classical in
omit [Group G] [DecidableEq G] in
theorem representatives {α : Type} (V : Finset G) (F : Finset α) (R : α → G → Prop)
    (h : ∀ x ∈ V, ∃ t ∈ F, R t x) :
    ∃ B ⊆ V, B.card ≤ F.card ∧ ∀ x ∈ V, ∃ y ∈ B, ∃ t ∈ F, R t x ∧ R t y := by
  let D := F.filter (fun t => ∃ x ∈ V, R t x)
  have ex (i : ↥D) := (mem_filter.mp i.property).2
  choose v hv ev using ex
  refine ⟨univ.image v, image_subset_iff.mpr (fun i _ => hv i), card_image_le.trans ?_,?_⟩
  · rw [card_univ, Fintype.card_coe]
    exact card_filter_le _ _
  intro x hx
  obtain ⟨t, ht, et⟩ := h x hx
  let i : ↥D := ⟨t, mem_filter.mpr ⟨ht, x, hx, et⟩⟩
  exact ⟨_, mem_image_of_mem v (mem_univ i), t, ht, et, ev i⟩

open Classical in
theorem right_powers (sym : ∀ x ∈ A, x⁻¹ ∈ A) (cov : A ^ 2 ⊆ X * A) (n : ℕ) :
    A ^ (n + 1) ⊆ A * (X ^ n)⁻¹ := by
  intro x hx
  obtain ⟨t, ht, y, hy, e⟩ := Finset.mem_mul.mp (powers_cover cov n (Balls.symmetric sym _ _ hx))
  exact Finset.mem_mul.mpr ⟨_, sym _ hy, t⁻¹, Finset.mem_inv.mpr ⟨_, ht, rfl⟩,
    by rw [← mul_inv_rev, e, inv_inv]⟩

open Classical in
theorem slice_power (one : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A)
    (cost : X.card ≤ k) (cov : A ^ 2 ⊆ X * A) {I : Subgroup G} (le : I ≤ U)
    (small : ∀ x ∈ I, x ∈ A ^ 4) :
    Region U I (slice (A ^ 4) U) (k ^ 7) := by
  let V := slice (A ^ 4) U
  have sub : ∀ x ∈ V, x ∈ U := fun _ h => (mem_filter.mp h).2
  have h : V ^ 2 ⊆ X ^ 7 * A := by
    have e : V ⊆ A ^ 4 := filter_subset _ _
    have a := pow_subset_pow_left (n := 2) e
    rw [← pow_mul] at a
    exact a.trans (powers_cover cov 7)
  obtain ⟨B, hB, sz, cover⟩ := representatives (V ^ 2) (X ^ 7) (fun t x => ∃ a ∈ A, t * a = x)
    (fun x hx => Finset.mem_mul.mp (h hx))
  refine ⟨mem_filter.mpr ⟨one_mem_pow one, U.one_mem⟩, slice_sym (Balls.symmetric sym _) _,
    fun x hx => mem_filter.mpr ⟨small x hx, le hx⟩, sub, B,
    sz.trans (card_pow_le.trans (Nat.pow_le_pow_left cost 7)),
    fun x hx => in_pow sub _ x (hB hx),?_⟩
  intro x hx
  obtain ⟨y, hy, t, _, ⟨a, ma, ea⟩, b, mb, eb⟩ := cover x hx
  have d : y⁻¹ * x ∈ A ^ 2 := by
    rw [← ea, ← eb, mul_inv_rev, mul_assoc, inv_mul_cancel_left, sq]
    exact mul_mem_mul (sym _ mb) ma
  exact Finset.mem_mul.mpr ⟨y, hy, _, mem_filter.mpr ⟨pad one d (by decide),
    U.mul_mem (U.inv_mem (in_pow sub _ _ (hB hy))) (in_pow sub _ _ hx)⟩, mul_inv_cancel_left _ _⟩

open Classical in
theorem slice_large (one : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A)
    (h : (A.image (QuotientGroup.mk (s := U))).card ≤ n) :
    A.card ≤ n * (slice (A ^ 4) U).card := by
  let q := QuotientGroup.mk (s := U)
  obtain ⟨B, hB, sz, cover⟩ := representatives A (A.image q) (fun t x => q x = t)
    (fun x hx => ⟨_, mem_image_of_mem q hx, rfl⟩)
  apply le_trans _ (Nat.mul_le_mul_right _ (sz.trans h))
  apply le_trans _ card_mul_le
  apply card_le_card
  intro x hx
  obtain ⟨y, hy, t, _, eq, e⟩ := cover x hx
  have d : y⁻¹ * x ∈ A ^ 2 := by rw [sq]; exact mul_mem_mul (sym _ (hB hy)) hx
  exact Finset.mem_mul.mpr ⟨y, hy, _, mem_filter.mpr ⟨pad one d (by decide),
    QuotientGroup.eq.mp (e.trans eq.symm)⟩, mul_inv_cancel_left _ _⟩

open Classical in
open Subgroup in
omit [DecidableEq G] in
theorem pull_series (I : Subgroup U) [I.Normal] [Group.IsNilpotent (U ⧸ I)]
    (cls : Group.nilpotencyClass (U ⧸ I) ≤ c) :
    ∃ Z : ℕ → Subgroup G, Series U Z c ∧ Z 0 = I.map U.subtype := by
  let f := QuotientGroup.mk' I
  let D := upperCentralSeries (U ⧸ I)
  let Z := fun i => ((D i).comap f).map U.subtype
  have sub (i : ℕ) : Z i ≤ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  refine ⟨Z, ⟨le_antisymm (sub c) ?_, sub,?_,?_,?_⟩,?_⟩
  · intro x hx
    refine ⟨⟨x, hx⟩, mem_comap.mpr ?_, rfl⟩
    rw [show D c = ⊤ from Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr cls]
    trivial
  · intro i j ij
    exact map_mono (comap_mono (upperCentralSeries_mono _ ij))
  · rintro i x _ hx ⟨y, hy, rfl⟩
    let a : U := ⟨x, hx⟩
    refine ⟨a⁻¹ * y * a, mem_comap.mpr ?_, rfl⟩
    rw [map_mul, map_mul, map_inv]
    simpa only [inv_inv] using (D i).normal_of_characteristic.conj_mem
      (f y) (mem_comap.mp hy) (f a)⁻¹
  · rintro i x _ hx ⟨y, hy, rfl⟩
    let a : U := ⟨x, hx⟩
    refine ⟨a * y * a⁻¹ * y⁻¹, mem_comap.mpr ?_, rfl⟩
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    have e := mem_upperCentralSeries_succ_iff.mp (mem_comap.mp hy) (f a)
    convert (D i).inv_mem e using 1
    group
  · change ((⊥ : Subgroup (U ⧸ I)).comap f).map U.subtype = _
    exact congrArg (Subgroup.map U.subtype) (QuotientGroup.ker_mk' I)



open Classical in
/-- The right coset slice through a, translated back into the subgroup. -/
def through (A : Finset G) (U : Subgroup G) (a : G) :=
  (slice (A ^ 2) U).filter (fun x => x * a ∈ A)

open Classical in
theorem through_diff {a x y : G} (sym : ∀ z ∈ A, z⁻¹ ∈ A)
    (hx : x ∈ through A U a) (hy : y ∈ through A U a) : x * y⁻¹ ∈ A ^ 2 := by
  have b := mul_mem_mul (mem_filter.mp hx).2 (sym _ (mem_filter.mp hy).2)
  simpa only [sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] using b

open Classical in
theorem projected_slice {Q : Type} [DecidableEq Q] (D : (Global.total G).QuotientData Q)
    (sym : ∀ x ∈ A, x⁻¹ ∈ A) (cost : X.card ≤ k) (cov : A ^ 2 ⊆ X * A)
    (inW : ∀ x ∈ slice (A ^ 2) U, x ∈ D.W)
    {a : G} (largest : ∀ b ∈ A, ((through A U b).image D.π).card ≤
      ((through A U a).image D.π).card)
    (z : G) (V : Finset G) (sub : ∀ x ∈ V, x ∈ D.W ∧ x ∈ U ∧ x * z⁻¹ ∈ A ^ 3) :
    (V.image D.π).card ≤ k ^ 2 * ((through A U a).image D.π).card := by
  let T := through A U a
  let R := fun t x => x * z⁻¹ * t⁻¹ ∈ A
  have reps : ∀ x ∈ V, ∃ t ∈ (X ^ 2)⁻¹, R t x := by
    intro x hx
    obtain ⟨a, ma, t, mt, e⟩ := Finset.mem_mul.mp (right_powers sym cov 2 (sub _ hx).2.2)
    exact ⟨_, mt, by unfold R; rw [← e, mul_inv_cancel_right]; exact ma⟩
  have b : ((X ^ 2)⁻¹).card ≤ k ^ 2 := by
    rw [card_inv]; exact card_pow_le.trans (Nat.pow_le_pow_left cost 2)
  let Z := (X ^ 2)⁻¹
  let chunk := fun t => V.filter (R t)
  have size (t : G) : ((chunk t).image D.π).card ≤ (T.image D.π).card := by
    by_cases ne : (chunk t).Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨y, hy⟩ := ne
    obtain ⟨my, u⟩ := mem_filter.mp hy
    let a' := y * z⁻¹ * t⁻¹
    apply le_trans _ (largest a' u)
    let L := through A U a'
    have lift (q : ↥((chunk t).image D.π)) : ∃ x ∈ L, x * y ∈ D.W ∧ D.π (x * y) = q.val := by
      obtain ⟨w, hw, e⟩ := mem_image.mp q.property
      obtain ⟨mw, v⟩ := mem_filter.mp hw
      have d : w * y⁻¹ ∈ A ^ 2 := by
        rw [sq]
        convert mul_mem_mul v (sym _ u) using 1
        group
      have i := U.mul_mem (sub _ mw).2.1 (U.inv_mem (sub _ my).2.1)
      have j : w * y⁻¹ * a' ∈ A := by
        unfold a'
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_right]
        exact v
      exact ⟨_, mem_filter.mpr ⟨mem_filter.mpr ⟨d, i⟩, j⟩,
        by rw [inv_mul_cancel_right]; exact (sub _ mw).1, by rw [inv_mul_cancel_right]; exact e⟩
    choose x mx mw eq using lift
    let f : ↥((chunk t).image D.π) → ↥(L.image D.π) :=
      fun q => ⟨_, mem_image_of_mem D.π (mx q)⟩
    have inj : Function.Injective f := by
      intro i j he
      have d : D.π (x i) = D.π (x j) := congrArg Subtype.val he
      apply Subtype.ext
      rw [← eq, ← eq]
      apply (D.fibers _ (mw i) _ (mw j)).mpr
      obtain ⟨w, hw, p⟩ := (D.fibers _ (inW _ (mem_filter.mp (mx i)).1)
        _ (inW _ (mem_filter.mp (mx j)).1)).mp d
      change x i * (x j)⁻¹ = w at p
      refine ⟨w, hw,?_⟩
      change x i * y * (x j * y)⁻¹ = w
      rw [← p]
      group
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  have inc : V.image D.π ⊆ Z.biUnion (fun t => (chunk t).image D.π) := by
    intro q hq
    obtain ⟨x, mx, rfl⟩ := mem_image.mp hq
    obtain ⟨t, mt, e⟩ := reps _ mx
    exact mem_biUnion.mpr ⟨t, mt, mem_image_of_mem _ (mem_filter.mpr ⟨mx, e⟩)⟩
  apply (card_le_card inc).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun t _ => size t)).trans
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ b

end BGT.LogRank
