/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Polynomial
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import LeanPool.EffectiveBGT.GrowthCover

/-! # Enlarge in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.LogRank
open Finset
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c i n b t k m d : ℕ} {W A X : Finset G}

open Classical in
/-- A symmetric finite region between subgroups used in the enlargement argument. -/
structure Region (U I : Subgroup G) (W : Finset G) (b : ℕ) : Prop where
  one : (1 : G) ∈ W
  sym : ∀ x ∈ W, x⁻¹ ∈ W
  incl : ∀ x ∈ I, x ∈ W
  sub : ∀ x ∈ W, x ∈ U
  cover : ∃ X : Finset G, X.card ≤ b ∧ (∀ x ∈ X, x ∈ U) ∧ W ^ 2 ⊆ X * W

open Classical in
theorem Region.good (H : Region U (Z 0) W b) (S : Series U Z c) (u : ℕ) :
    ∃ t, u ≤ t ∧ t ≤ upper u ∧ (W ^ (64 * t)).card ≤ ratio c b * (W ^ t).card := by
  obtain ⟨X, hx, sub, cov⟩ := H.cover
  exact S.good H.one H.incl cov sub hx u

open Classical in
/-- The elements of the finite set that lie in the specified subgroup. -/
def slice (W : Finset G) (U : Subgroup G) := W.filter (· ∈ U)

open Classical in
omit [DecidableEq G] in
theorem slice_sym (sym : ∀ x ∈ W, x⁻¹ ∈ W) (U : Subgroup G) :
    ∀ x ∈ slice W U, x⁻¹ ∈ slice W U := by
  intro x hx
  obtain ⟨h, m⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨sym x h, U.inv_mem m⟩

open Classical in
theorem cover_slice (one : (1 : G) ∈ W) (sym : ∀ x ∈ W, x⁻¹ ∈ W)
    (good : (W ^ (64 * t)).card ≤ b * (W ^ t).card) (I : Subgroup G) :
    ∃ F : Finset G, F.card ≤ b ∧ slice (W ^ (30 * t)) I ⊆ slice (W ^ (2 * t)) I * F := by
  let V := slice (W ^ (30 * t)) I
  have small : (V * W ^ t).card ≤ b * (W ^ t).card := by
    apply le_trans _ good
    apply card_le_card
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hx
    exact pad one (mul_pow (mem_filter.mp hy).1 hz) (by omega)
  obtain ⟨F, sub, sz, cov⟩ := ruzsa_covering_mul (A := V) (B := W ^ t) (K := b)
    ⟨_, one_mem_pow one⟩ (by exact_mod_cast small)
  refine ⟨F⁻¹, by rw [card_inv]; exact_mod_cast sz,?_⟩
  intro x hx
  obtain ⟨y, hy, z, hz, e⟩ := Finset.mem_mul.mp (cov (slice_sym (Balls.symmetric sym _) I x hx))
  have zi : z ∈ I := by
    have : z = y⁻¹ * x⁻¹ := by rw [← e, inv_mul_cancel_left]
    rw [this]
    exact I.mul_mem (I.inv_mem (mem_filter.mp (sub hy)).2) (I.inv_mem (mem_filter.mp hx).2)
  have len : z ∈ W ^ (2 * t) := by
    obtain ⟨a, ma, v, mv, rfl⟩ := Finset.mem_div.mp hz
    rw [div_eq_mul_inv, two_mul]
    exact mul_pow ma (Balls.symmetric sym _ _ mv)
  exact Finset.mem_mul.mpr ⟨z⁻¹, mem_filter.mpr ⟨Balls.symmetric sym _ _ len, I.inv_mem zi⟩,
    y⁻¹, Finset.mem_inv.mpr ⟨y, hy, rfl⟩, by rw [← mul_inv_rev, e, inv_inv]⟩

open Classical in
/-- Enlarge the region by adjoining the subgroup slice of an even power of the region. -/
def expand (W : Finset G) (I : Subgroup G) (t : ℕ) := W ∪ slice (W ^ (2 * t)) I

open Classical in
theorem expand_left (I : Subgroup G) (t : ℕ) : W ⊆ expand W I t := subset_union_left

open Classical in
theorem expand_bound (one : (1 : G) ∈ W) (ht : 1 ≤ t) (I : Subgroup G) :
    expand W I t ⊆ W ^ (2 * t) := by
  intro x hx
  rcases mem_union.mp hx with a|a
  · exact pad one (by simpa using a : x ∈ W ^ 1) (by omega)
  exact (mem_filter.mp a).1

open Classical in
theorem into_power (one : (1 : G) ∈ W) (hn : 1 ≤ n) : W ⊆ W ^ n := by
  simpa only [pow_one] using (pow_subset_pow_right one hn)

namespace Series
variable (S : Series U Z c) (H : Region U (Z 0) W b)
include S H

open Classical in
theorem reduce (n i t : ℕ) {y : G} (hy : y ∈ (expand W (Z i) t) ^ n) :
    ∃ z ∈ W ^ n, z⁻¹ * y ∈ Z i := by
  induction n generalizing y with
  | zero =>
    simp only [pow_zero, mem_one] at hy
    exact ⟨1, one_mem_pow H.one, by simp [hy]⟩
  | succ n ih =>
    rw [pow_succ] at hy ⊢
    obtain ⟨a, ha, v, hv, rfl⟩ := Finset.mem_mul.mp hy
    obtain ⟨z, mz, ez⟩ := ih ha
    rcases mem_union.mp hv with u|u
    · exact ⟨_, mul_mem_mul mz u, S.times ez (show v⁻¹ * v ∈ Z i by simp) (H.sub _ u)⟩
    exact ⟨_, mul_mem_mul mz H.one, S.times ez (show (1 : G)⁻¹ * v ∈ Z i by
      simpa using (mem_filter.mp u).2) U.one_mem⟩

open Classical in
theorem upgrade (i : ℕ) (ht : 1 ≤ t)
    (good : (W ^ (64 * t)).card ≤ ratio c b * (W ^ t).card) :
    Region U (Z 0) ((expand W (Z i) t) ^ 4) (b ^ 9 * ratio c b) := by
  let E := expand W (Z i) t
  have inc : W ⊆ E := expand_left _ _
  have one := inc H.one
  have sym : ∀ x ∈ E, x⁻¹ ∈ E := by
    intro x hx
    rcases mem_union.mp hx with a|a
    · exact inc (H.sym x a)
    exact mem_union_right _ (slice_sym (Balls.symmetric H.sym _) _ x a)
  have sub := fun x (hx : x ∈ E) => in_pow H.sub _ _ (expand_bound H.one ht _ hx)
  obtain ⟨X, cx, _, cov⟩ := H.cover
  obtain ⟨F, cf, cover⟩ := cover_slice H.one H.sym good (Z i)
  have growth : (E ^ 10).card ≤ b ^ 9 * ratio c b * (E ^ 2).card := by
    have bound : E ^ 10 ⊆ X ^ 9 * (E ^ 2) * F := by
      intro y hy
      obtain ⟨z, mz, ez⟩ := S.reduce H 10 i t hy
      have len := pow_subset_pow_left (n := 10) (expand_bound H.one ht (Z i)) hy
      rw [← pow_mul] at len
      have sm : z⁻¹ * y ∈ slice (W ^ (30 * t)) (Z i) := mem_filter.mpr
        ⟨pad H.one (mul_pow (Balls.symmetric H.sym _ _ mz) len) (by omega), ez⟩
      obtain ⟨a, ha, f, hf, ef⟩ := Finset.mem_mul.mp (cover sm)
      obtain ⟨x, hx, w, hw, e⟩ := Finset.mem_mul.mp (powers_cover cov 9 mz)
      rw [sq]
      exact Finset.mem_mul.mpr ⟨_, mul_mem_mul hx (mul_mem_mul (inc hw)
        (mem_union_right _ ha)), _, hf, by rw [← mul_assoc x, e, mul_assoc, ef,
            mul_inv_cancel_left]⟩
    apply (card_le_card bound).trans
    apply card_mul_le.trans
    rw [mul_right_comm (b ^ 9)]
    exact Nat.mul_le_mul (card_mul_le.trans (Nat.mul_le_mul_right _
      (card_pow_le.trans (Nat.pow_le_pow_left cx 9)))) cf
  obtain ⟨B, hB, cb, cc⟩ := Balls.centers (A := E ^ 2) (K := ↑(b ^ 9 * ratio c b))
    (one_mem_pow one) (Balls.symmetric sym _) (by rw [← pow_mul]; exact_mod_cast growth)
  rw [← pow_mul] at hB
  rw [← pow_mul, ← pow_mul] at cc
  rw [Nat.floor_natCast] at cb
  refine ⟨one_mem_pow one, Balls.symmetric sym _, fun _ h =>
    into_power one (by decide) (inc (H.incl _ h)), in_pow sub _, B, cb,
    fun _ h => in_pow sub _ _ (hB h),?_⟩
  rw [← pow_mul]
  exact cc

open Classical in
omit S H in
theorem enlarged_bound {j u : ℕ} (ht : 1 ≤ t) (hi : t ≤ u)
    (one : (1 : G) ∈ A) (hv : (1 : G) ∈ W) (sub : W ⊆ A ^ j) (I : Subgroup G) :
    (expand W I t) ^ 4 ⊆ A ^ (j * (8 * u)) := by
  have a := pow_subset_pow_left (n := 4) (expand_bound hv ht I)
  rw [← pow_mul] at a
  rw [pow_mul]
  exact a.trans ((pow_subset_pow_left sub).trans
    (pow_subset_pow_right (one_mem_pow one) (by omega)))

open Classical in
omit H in
theorem amplify (base : Region U (Z 0) A (k ^ 7)) (hd : d ≤ c) (m : ℕ) :
    ∃ W : Finset G, Region U (Z 0) W (covers c k d) ∧ A ⊆ W ∧ W ⊆ A ^ (cost c d m) ∧
      ∀ x ∈ A, ∀ y ∈ W ^ m, ∃ z ∈ W ^ d, z⁻¹ * (y⁻¹ * x * y) ∈ Z (c - d) := by
  induction d generalizing m with
  | zero =>
    refine ⟨A, base, Finset.Subset.refl _, by simp [cost],?_⟩
    intro x hx y hy
    have uy := in_pow base.sub _ _ hy
    refine ⟨1, one_mem_pow base.one,?_⟩
    rw [Nat.sub_zero, S.top]
    exact U.mul_mem (U.inv_mem U.one_mem) (U.mul_mem (U.mul_mem (U.inv_mem uy)
      (base.sub x hx)) uy)
  | succ d ih =>
    obtain ⟨V, R, inc, sub, h⟩ := ih (by omega) (4 * m)
    obtain ⟨t, lo, hi, good⟩ := R.good S (10 * m + c + 10)
    let i := c - (d + 1)
    have eq : c - d = i + 1 := by unfold i; omega
    let E := expand V (Z (i + 1)) t
    have ve : V ⊆ E := expand_left _ _
    have one : (1 : G) ∈ E := ve R.one
    have ew : E ⊆ E ^ 4 := into_power one (by decide)
    have ht : 1 ≤ t := (show 1 ≤ 10 * m + c + 10 by omega).trans lo
    rw [covers]
    refine ⟨E ^ 4, S.upgrade R _ ht good, inc.trans (ve.trans ew),?_,?_⟩
    · rw [cost]
      exact enlarged_bound ht hi base.one R.one sub _
    intro x hx y hy
    rw [← pow_mul] at hy
    obtain ⟨z, mz, ez⟩ := S.reduce R (4 * m) (i + 1) t hy
    obtain ⟨v, mv, ev⟩ := h x hx z mz
    rw [eq] at ev
    have zz := in_pow R.sub _ _ mz
    have zlen := mul_pow (mul_pow (Balls.symmetric R.sym _ _ mz)
      (show x ∈ V ^ 1 by simpa using inc hx)) mz
    have err : v⁻¹ * (z⁻¹ * x * z) ∈ slice (V ^ (2 * t)) (Z (i + 1)) := mem_filter.mpr
      ⟨pad R.one (mul_pow (Balls.symmetric R.sym _ _ mv) zlen) (by omega), ev⟩
    have short : z⁻¹ * x * z ∈ E ^ (d + 1) := by
      rw [pow_succ]
      exact Finset.mem_mul.mpr ⟨v, pow_subset_pow_left ve mv, _, mem_union_right _ err,
        mul_inv_cancel_left _ _⟩
    have uz := U.mul_mem (U.mul_mem (U.inv_mem zz) (base.sub _ hx)) zz
    refine ⟨_, pow_subset_pow_left ew short,?_⟩
    convert S.comm i (U.inv_mem uz) ((Z (i + 1)).inv_mem ez) using 1
    group

open Classical in
omit H in
theorem control (base : Region U (Z 0) A (k ^ 7)) (m : ℕ) :
    ∃ W : Finset G, Region U (Z 0) W (covers c k c) ∧ A ⊆ W ∧ W ⊆ A ^ (cost c c m) ∧
      ∀ x ∈ A, ∀ y ∈ W ^ m, y⁻¹ * x * y ∈ W ^ (c + 1) := by
  obtain ⟨V, R, inc, sub, h⟩ := S.amplify base (le_refl c) m
  refine ⟨V, R, inc, sub,?_⟩
  intro x hx y hy
  obtain ⟨z, mz, ez⟩ := h x hx y hy
  rw [Nat.sub_self] at ez
  rw [pow_succ]
  exact Finset.mem_mul.mpr ⟨_, mz, _, R.incl _ ez, mul_inv_cancel_left _ _⟩

end Series

open Classical in
theorem smooth_scale {h p L : ℕ} (one : (1 : G) ∈ W) (ht : (h + 1) * (L * p + 1) ≤ t)
    (good : (W ^ (64 * t)).card ≤ p * (W ^ t).card) :
    ∃ v, t ≤ v ∧ v ≤ 2 * t ∧ L * ((W ^ (2 * v + h)).card - (W ^ (2 * v)).card) ≤
      (W ^ (2 * v)).card := by
  by_contra! fail
  let V := fun j => (W ^ (2 * (t + h * j))).card
  have more (j : ℕ) (hj : j ≤ L * p + 1) : j * (W ^ t).card ≤ L * V j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have b : h * (j + 1) ≤ t := (Nat.mul_le_mul (Nat.le_succ h) hj).trans ht
      rw [Nat.mul_succ] at b
      have e := fail (t + h * j) (by omega) (by omega)
      have a : (W ^ t).card ≤ V j := card_le_card (pow_subset_pow_right one (by omega))
      have g : (W ^ (2 * (t + h * j) + h)).card ≤ V (j + 1) :=
        card_le_card (pow_subset_pow_right one (by rw [Nat.mul_succ]; omega))
      have diff : (W ^ t).card ≤ L * (V (j + 1) - V j) :=
        (a.trans e.le).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right g _))
      rw [Nat.mul_sub] at diff
      have increased : 2 * (t + h * j) ≤ 2 * (t + h * (j + 1)) := by
        rw [Nat.mul_succ]
        omega
      have v : L * V j ≤ L * V (j + 1) :=
        Nat.mul_le_mul_left _ (card_le_card (pow_subset_pow_right one increased))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add (ih (by omega)) diff).trans_eq (Nat.add_sub_of_le v)
  have last : V (L * p + 1) ≤ p * (W ^ t).card := by
    have b := (Nat.mul_le_mul_right (L * p + 1) (Nat.le_succ h)).trans ht
    exact (card_le_card (pow_subset_pow_right one (by omega))).trans good
  have bad := (more _ le_rfl).trans (Nat.mul_le_mul_left _ last)
  rw [← mul_assoc L p] at bad
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right bad (card_pos.mpr ⟨_, one_mem_pow one⟩))

end BGT.LogRank
