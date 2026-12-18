/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.CRT
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring joint moments from a full residue experiment

Every cylinder is tested by moving the starting point by a small
representative of an ideal residue vector. Affine offsets at the ideal
vertices depend on the starting point. This accounts for wraparound
already present in the original cube before it is translated.
-/

@[expose] public section
noncomputable section

/-! ## Boundary cost for a bounded translation

Each coordinate of a cube is uniform. Moving it forward by at most
D can cross either endpoint of the support or the cyclic wrap point
only within D residues of that point.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {N : ℕ} [NeZero N] {ι G : Type*} [AddCommGroup G] [Fintype G]

/-- Indicator of the last `D` positions before the endpoint `u`. -/
def crossing (u D z : ℕ) : ℝ := if z ∈ Ico (u - D) u then 1 else 0

lemma crossing_nonneg (u D z : ℕ) : 0 ≤ crossing u D z := by
  unfold crossing
  split <;> simp

lemma crossing_bound (u D : ℕ) :
    (𝔼 z : ZMod N, crossing u D z.val) ≤ (D : ℝ) / N := by
  let R := univ.filter fun z : ZMod N => z.val ∈ Ico (u - D) u
  have h : R.card ≤ D := by
    calc
      _ = (R.image ZMod.val).card := (card_image_of_injective _ (ZMod.val_injective N)).symm
      _ ≤ (Ico (u - D) u).card := by
        apply card_le_card
        intro z hz
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp ha).2
      _ ≤ D := by rw [Nat.card_Ico]; omega
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  unfold crossing
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- Combined boundary allowance at the cyclic cutoff and both interval endpoints. -/
def boundary (N A B D z : ℕ) : ℝ :=
  crossing N D z + crossing A D z + crossing B D z

lemma boundary_nonneg (A B D N z : ℕ) : 0 ≤ boundary N A B D z :=
  add_nonneg (add_nonneg (crossing_nonneg _ _ _) (crossing_nonneg _ _ _))
    (crossing_nonneg _ _ _)

lemma boundary_bound (A B D : ℕ) (L : G →+ ZMod N) (hs : Function.Surjective L) :
    (𝔼 x, boundary N A B D (L x).val) ≤ 3 * ((D : ℝ) / N) := by
  rw [expect_hom L hs (fun z => boundary N A B D z.val)]
  simp only [boundary, expect_add_distrib]
  linarith [crossing_bound (N := N) N D, crossing_bound (N := N) A D,
    crossing_bound (N := N) B D]

lemma safe_add {D A B a : ℕ} (z : ZMod N) (ha : a ≤ D)
    (hs : boundary N A B D z.val < 1) :
    (z + a).val = z.val + a ∧
      ((z + a).val ∈ Ico A B ↔ z.val ∈ Ico A B) := by
  have hs' : z.val ∉ Ico (N - D) N ∧ z.val ∉ Ico (A - D) A ∧ z.val ∉ Ico (B - D) B := by
    unfold boundary crossing at hs
    split_ifs at hs <;> first | linarith | tauto
  simp only [mem_Ico] at hs' ⊢
  have hN := z.val_lt
  have han : a < N := by omega
  have hl : z.val + (a : ZMod N).val < N := by rw [ZMod.val_natCast_of_lt han]; omega
  rw [ZMod.val_add_of_lt hl, ZMod.val_natCast_of_lt han]
  omega

/-- Indicator that all the chosen forms land in the required interval. -/
def window (U : Finset ι) (A B : ℕ) (L : ι → G →+ ZMod N) (x : G) : ℝ :=
  if ∀ i ∈ U, (L i x).val ∈ Ico A B then 1 else 0

omit [Fintype G] [NeZero N] in
lemma abs_window_le (U : Finset ι) (A B : ℕ) (L : ι → G →+ ZMod N) (x : G) :
    |window U A B L x| ≤ 1 := by
  unfold window
  split <;> simp

end Chowla.Sieve

end

open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {κ ι G H J : Type*} [DecidableEq ι] [AddCommGroup G] [AddCommGroup H]
variable {N Q : ℕ} [NeZero N] [NeZero Q]

/-- Every ideal shift lifts on the tested cylinder with small integer increments. -/
def SmallLifts (q : κ → ℕ) (U : Finset ι) (L : ι → G →+ ZMod N)
    (M : ι → H →+ ZMod Q) (d : ℕ) : Prop :=
  ∀ (T : Finset κ) (y : H), ∃ t : G, ∀ i ∈ U, ∃ a : ℕ, a ≤ d * ∏ p ∈ T, q p ∧
    L i t = a ∧ ∀ p ∈ T, (a : ZMod (q p)) = ((M i y).val : ZMod (q p))

variable {q : κ → ℕ} {U S : Finset ι} {L : ι → G →+ ZMod N} {M : ι → H →+ ZMod Q}

/- Discrepancy of the test at one sample, allowing for a possible boundary crossing. -/
omit [NeZero Q] [DecidableEq ι] in
lemma translation_error (A B D : ℕ) (hsub : S ⊆ U) (T : Finset κ)
    (f : (κ → Finset ι) → ℝ) (hf : Reads T f) (hf' : ∀ x, |f x| ≤ 1)
    (x t : G) (y : H) (ht : ∀ i ∈ U, ∃ a : ℕ, a ≤ D ∧ L i t = a ∧
      ∀ p ∈ T, (a : ZMod (q p)) = ((M i y).val : ZMod (q p))) :
    |window U A B L (x + t) * f (fun p => S.filter fun i => q p ∣ (L i (x + t)).val) -
      window U A B L x * f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)|
      ≤ 2 * ∑ i ∈ U, boundary N A B D (L i x).val := by
  by_cases h : ∀ i ∈ U, boundary N A B D (L i x).val < 1
  · have hw : window U A B L (x + t) = window U A B L x := by
      have hw' (i) (hi : i ∈ U) : (L i (x + t)).val ∈ Ico A B ↔ (L i x).val ∈ Ico A B := by
        obtain ⟨a, ha, he, _⟩ := ht i hi
        rw [map_add, he]
        exact (safe_add (L i x) ha (h i hi)).2
      unfold window
      simp only [show (∀ i ∈ U, (L i (x + t)).val ∈ Ico A B) ↔ ∀ i ∈ U, (L i x).val ∈ Ico A B
        from forall_congr' fun i => forall_congr' fun hi => hw' i hi]
    have he : f (fun p => S.filter fun i => q p ∣ (L i (x + t)).val) =
        f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val) := by
      apply hf
      intro p hp
      refine filter_congr fun i hi => ?_
      obtain ⟨a, ha, he, hres⟩ := ht i (hsub hi)
      rw [map_add, he, (safe_add (L i x) ha (h i (hsub hi))).1, add_comm (L i x).val,
        ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
        Nat.cast_add, hres p hp]
    rw [hw, he, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => boundary_nonneg _ _ _ _ _)
  · push Not at h
    obtain ⟨i, hi, h⟩ := h
    have hsum : 1 ≤ ∑ i ∈ U, boundary N A B D (L i x).val :=
      h.trans (single_le_sum (f := fun i => boundary N A B D (L i x).val)
        (fun _ _ => boundary_nonneg _ _ _ _ _) hi)
    have hterm (z : G) (u) : |window U A B L z * f u| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_window_le _ _ _ _ _)).trans (hf' _)
    refine (abs_sub _ _).trans ((add_le_add (hterm _ _) (hterm _ _)).trans ?_)
    linarith

variable [Fintype G] [Fintype H]

omit [NeZero Q] [DecidableEq ι] in
theorem SmallLifts.discrepancy {d : ℕ} (hl : SmallLifts q U L M d)
    (hs : ∀ i ∈ U, Function.Surjective (L i)) (hsub : S ⊆ U) (A B : ℕ) :
    Discrepancy q (fun x p => S.filter fun i => q p ∣ (L i x).val) (window U A B L)
      (fun x y p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)
      (6 * U.card * d / (N : ℝ)) := by
  intro T f hf hf'
  let g (x : G) := window U A B L x * f (fun p => S.filter fun i => q p ∣ (L i x).val)
  let k (x : G) (y : H) := window U A B L x *
    f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)
  let D := d * ∏ p ∈ T, q p
  have hy (y : H) : |(𝔼 x, g x) - (𝔼 x, k x y)| ≤
      6 * U.card * d / (N : ℝ) * ∏ p ∈ T, (q p : ℝ) := by
    obtain ⟨t, ht⟩ := hl T y
    rw [← expect_translate g t, ← expect_sub_distrib]
    refine (abs_expect_le _ _).trans ?_
    calc
      _ ≤ 𝔼 x, 2 * ∑ i ∈ U, boundary N A B D (L i x).val :=
        expect_le_expect fun x _ => translation_error A B D hsub T f hf hf' x t y ht
      _ = 2 * ∑ i ∈ U, 𝔼 x, boundary N A B D (L i x).val := by
        rw [← mul_expect, expect_sum_comm]
      _ ≤ 2 * ∑ _i ∈ U, 3 * ((D : ℝ) / N) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
          boundary_bound A B D (L i) (hs i hi)) (by norm_num)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        simp only [D, Nat.cast_mul, Nat.cast_prod]
        ring
  have hc := (abs_expect_le univ (fun y => (𝔼 x, g x) - (𝔼 x, k x y))).trans
    (expect_le univ_nonempty (fun y _ => hy y))
  rw [expect_sub_distrib, Fintype.expect_const, expect_comm] at hc
  simp only [k, ← mul_expect] at hc
  exact hc

variable [Fintype J]

omit [DecidableEq ι] [Fintype H] in
theorem SmallLifts.mixed [Finite H] {d : ℕ} (hl : SmallLifts q U L M d)
    (hs : ∀ i ∈ U, Function.Surjective (L i))
    (hs' : ∀ i ∈ U, Function.Surjective (M i))
    (hp : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Function.Surjective ((M i).prod (M j)))
    (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hd : ∀ p, q p ∣ Q) (hsub : S ⊆ U) (A B : ℕ)
    (bands : J → Finset κ) (r : J → ℕ)
    (hdis : ∀ i j, i ≠ j → Disjoint (bands i) (bands j)) :
    |(𝔼 x, window U A B L x * ∏ i ∈ S, majorant q bands r (L i x).val) -
      (𝔼 x, window U A B L x)| ≤
      6 * U.card * d / (N : ℝ) * expansionCost q bands r S.card +
        modelError q bands r S.card := by
  classical
  let _ := Fintype.ofFinite H
  exact mixed_moment (fun x => residue_law hq hc hd S M (fun i => (L i x).val)
    (fun i hi => hs' i (hsub hi))
    (fun i hi j hj => hp i (hsub hi) j (hsub hj))) hq bands r hdis
    (fun x i => (L i x).val) _ (abs_window_le U A B L) (by positivity)
    (hl.discrepancy hs hsub A B)

end Chowla.Sieve
