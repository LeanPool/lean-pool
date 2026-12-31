/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Lemma
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Averaging a test function on a prefix and a suffix

The two coordinates live in fixed finite types. In the paper the suffix
function is zero on tuples meeting the prefix. The predicate H can express
both this support constraint and the zero coordinate sums.

Theorems 'row_bound' and 'test_bound' concern the one-step estimate
and its iteration in Sections 6 and 7 respectively.
-/

@[expose] public section

namespace BabaiDiameter

-- PrefixMixing.lean
section

open Finset

namespace PrefixMixing

variable {A B G C : Type*} [Fintype A] [Fintype B] [Fintype G] [Fintype C]

/-- The sum over `z` of `(f z) ^ 2`. -/
def sq (f : B → ℝ) : ℝ := ∑ z, (f z) ^ 2

/-- A row is a convex average of pairings with vectors u c. If those vectors
have small mean square, the row contracts. Use the output row as test vector. -/
theorem row_bound (w : C → ℝ) (u v : C → B → ℝ) (out : B → ℝ) (r R : ℝ)
    (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (hpair : sq out = ∑ c, w c * (∑ z, u c z * v c z))
    (hsmall : ∑ c, w c * sq (u c) ≤ r ^ 2 * sq out)
    (hv : ∀ c, sq (v c) ≤ R ^ 2) :
    sq out ≤ (r * R) ^ 2 := by
  let a (c : C) := ∑ z, u c z * v c z
  have hmean : ∑ c, w c * a c = sq out := hpair.symm
  have hvar : 0 ≤ ∑ c, (w c * (a c) ^ 2 - 2 * sq out * (w c * a c) + (sq out) ^ 2 * w c) := by
    apply sum_nonneg
    intro c _
    convert mul_nonneg (hw c) (sq_nonneg (a c - sq out)) using 1
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hmean, hw1] at hvar
  have hsecond : ∑ c, w c * (a c) ^ 2 ≤ r ^ 2 * sq out * R ^ 2 := by
    calc
      _ ≤ ∑ c, w c * sq (u c) * R ^ 2 := by
        apply sum_le_sum
        intro c _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hw c)
        exact (sum_mul_sq_le_sq_mul_sq univ (u c) (v c)).trans
          (mul_le_mul_of_nonneg_left (hv c) (sum_nonneg fun _ _ => sq_nonneg _))
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
  by_contra! h
  have hp : 0 < sq out := lt_of_le_of_lt (sq_nonneg _) h
  nlinarith only [hvar, hsecond, mul_pos (sub_pos.mpr h) hp]

/-- Prefix moves must be permutations. No invertibility assumption is needed
on the suffix moves in the iteration itself. -/
structure Walk (G A B : Type*) [Fintype G] where
  /-- The `w` component of `Walk`, of type `G → ℝ`. -/
  w : G → ℝ
  nonneg : ∀ g, 0 ≤ w g
  total : ∑ g, w g = 1
  /-- The `p` component of `Walk`, of type `G → Equiv.Perm A`. -/
  p : G → Equiv.Perm A
  /-- The `s` component of `Walk`, of type `G → B → B`. -/
  s : G → B → B

namespace Walk

variable (W : Walk G A B)

/-- The sum over `g` of `W.w g * f (W.p g x) (W.s g z)`. -/
def step (f : A → B → ℝ) (x : A) (z : B) : ℝ :=
  ∑ g, W.w g * f (W.p g x) (W.s g z)

/-- The sum over `g` of `W.w g * e (W.p g x)`. -/
def avg (e : A → ℝ) (x : A) : ℝ := ∑ g, W.w g * e (W.p g x)

omit [Fintype B] in
lemma sum_avg (e : A → ℝ) : ∑ x, W.avg e x = ∑ x, e x := by
  unfold avg
  rw [sum_comm]
  simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, W.total, one_mul]

omit [Fintype A] [Fintype B] in
lemma step_le {f : A → B → ℝ} (hf : ∀ x z, |f x z| ≤ 1) (x : A) (z : B) :
    |W.step f x z| ≤ 1 := by
  calc
    _ ≤ ∑ g, |W.w g * f (W.p g x) (W.s g z)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, W.w g := by
      apply sum_le_sum
      intro g _
      rw [abs_mul, abs_of_nonneg (W.nonneg g)]
      exact mul_le_of_le_one_right (W.nonneg g) (hf _ _)
    _ = 1 := W.total

omit [Fintype A] [Fintype B] in
lemma diff_le {f h : A → B → ℝ} {e : A → ℝ}
    (hd : ∀ x z, |f x z - h x z| ≤ e x) (x : A) (z : B) :
    |W.step f x z - W.step h x z| ≤ W.avg e x := by
  unfold step avg
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro g _
  rw [← mul_sub, abs_mul, abs_of_nonneg (W.nonneg g)]
  exact mul_le_mul_of_nonneg_left (hd _ _) (W.nonneg g)

variable (bad : A → Prop) [DecidablePred bad]

/-- The err data in the walk construction. -/
def err : ℕ → A → ℝ
  | 0 => fun _ => 0
  | q + 1 => fun x => (if bad x then 1 else 0) + W.avg (err q) x

omit [Fintype A] [Fintype B] in
lemma err_nonneg (q : ℕ) (x : A) : 0 ≤ W.err bad q x := by
  induction q generalizing x with
  | zero => exact le_rfl
  | succ q ih =>
    rw [err]
    exact add_nonneg (by split <;> simp)
      (sum_nonneg fun g _ => mul_nonneg (W.nonneg g) (ih _))

omit [Fintype B] in
/-- The sum of the exceptional errors is exact and independent of the test. -/
theorem sum_err (q : ℕ) :
    ∑ x, W.err bad q x = (q : ℝ) * ∑ x : A, (if bad x then (1 : ℝ) else 0) := by
  induction q with
  | zero => simp [err]
  | succ q ih =>
    simp only [err, sum_add_distrib, W.sum_avg, ih, Nat.cast_succ]
    ring

variable (H : A → (B → ℝ) → Prop)

/-- The uniform condition `∀ x, H x (f x)`. -/
def GoodTest (f : A → B → ℝ) : Prop := ∀ x, H x (f x)

/-- The cut given by `if bad x then 0 else W.step f x`. -/
def cut (f : A → B → ℝ) (x : A) : B → ℝ :=
  if bad x then 0 else W.step f x

omit [Fintype A] [Fintype B] in
/-- Iterate the original average and the one with the exceptional rows
set to zero. The same error function works for every bounded input. -/
theorem compare (q : ℕ) {f : A → B → ℝ} (hf : ∀ x z, |f x z| ≤ 1) :
    (∀ x z, |(W.step ^[q] f) x z| ≤ 1) ∧
    (∀ x z, |(W.step ^[q] f) x z - ((W.cut bad) ^[q] f) x z| ≤ W.err bad q x) := by
  induction q with
  | zero => exact ⟨hf, by simp [err]⟩
  | succ q ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨W.step_le ih.1, ?_⟩
    intro x z
    rw [err, cut]
    by_cases hx : bad x
    · simp only [hx, ↓reduceIte]
      simp only [Pi.zero_apply, sub_zero]
      exact (W.step_le ih.1 x z).trans (le_add_of_nonneg_right
        (sum_nonneg fun g _ => mul_nonneg (W.nonneg g) (W.err_nonneg bad q _)))
    · simp only [hx, ↓reduceIte, zero_add]
      exact W.diff_le ih.2 x z

omit [Fintype A] in
/-- The contraction is required only on the indicated test subspaces.
Both the prefix and the suffix types stay fixed throughout the induction. -/
theorem test_bound (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hz : ∀ x, H x 0)
    (hstep : ∀ f, GoodTest H f → GoodTest H (W.step f))
    (hcontract : ∀ (f : A → B → ℝ) (M : ℝ), GoodTest H f →
      (∀ y, sq (f y) ≤ M ^ 2) → ∀ x, ¬ bad x → sq (W.step f x) ≤ (r * M) ^ 2)
    (q : ℕ) {f : A → B → ℝ} (hf : GoodTest H f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, sq (f x) ≤ R ^ 2)
    (x : A) (z : B) :
    |(W.step ^[q] f) x z| ≤ W.err bad q x + r ^ q * R := by
  have aux (j : ℕ) : GoodTest H ((W.cut bad) ^[j] f) ∧
      ∀ y, sq (((W.cut bad) ^[j] f) y) ≤ (r ^ j * R) ^ 2 := by
    induction j with
    | zero => simpa using And.intro hf hf2
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · intro y
        rw [cut]
        split
        · exact hz _
        · exact hstep _ ih.1 _
      · intro y
        rw [cut]
        split
        · simp only [sq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, sum_const_zero]
          exact sq_nonneg _
        · next hy =>
          rw [pow_succ' r j, mul_assoc]
          exact hcontract _ _ ih.1 ih.2 _ hy
  have hsq : (((W.cut bad) ^[q] f) x z) ^ 2 ≤ (r ^ q * R) ^ 2 :=
    (single_le_sum (f := fun y => (((W.cut bad) ^[q] f) x y) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ z)).trans ((aux q).2 x)
  have hnorm : |((W.cut bad) ^[q] f) x z| ≤ r ^ q * R := by
    rw [← sq_abs] at hsq
    exact le_of_sq_le_sq hsq (by positivity)
  simpa only [sub_add_cancel] using
    (abs_add_le ((W.step ^[q] f) x z - ((W.cut bad) ^[q] f) x z)
      (((W.cut bad) ^[q] f) x z)).trans (add_le_add ((W.compare bad q hf1).2 x z) hnorm)

end Walk

/-- Apply a pointwise majorant which depends only on the prefix. The cost of
changing the prefix marginal is half the ℓ¹ distance, even if the suffix
depends arbitrarily on the prefix. No positivity of individual row masses
is needed. -/
theorem prefix_transfer (p : A → B → ℝ) (u bound : A → ℝ) (F : A → B → ℝ)
    (hp : ∀ x z, 0 ≤ p x z) (hu : ∀ x, 0 ≤ u x)
    (hmass : (∑ x, ∑ z, p x z) = ∑ x, u x)
    (hb : ∀ x, 0 ≤ bound x) (h1 : ∀ x z, F x z ≤ 1)
    (hmaj : ∀ x z, F x z ≤ bound x) :
    (∑ x, ∑ z, p x z * F x z) ≤ (∑ x, u x * bound x) +
      (∑ x, |(∑ z, p x z) - u x|) / 2 := by
  let m (x : A) := ∑ z, p x z
  have per (x : A) : (∑ z, p x z * F x z) ≤ u x * bound x +
      (|m x - u x| + (m x - u x)) / 2 := by
    let t := min 1 (bound x)
    have h0 : 0 ≤ t := le_min zero_le_one (hb x)
    have hle : t ≤ 1 := min_le_left _ _
    calc
      _ ≤ m x * t := by
        unfold m
        rw [sum_mul]
        exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (le_min (h1 x z) (hmaj x z)) (hp x z)
      _ = u x * t + (m x - u x) * t := by ring
      _ ≤ _ := by
        apply add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (hu x))
        rcases le_total 0 (m x - u x) with h | h
        · rw [abs_of_nonneg h]
          linarith only [mul_le_of_le_one_right h hle]
        · rw [abs_of_nonpos h]
          linarith only [mul_nonpos_of_nonpos_of_nonneg h h0]
  have h := sum_le_sum (s := univ) fun x _ => per x
  have hzero : (∑ x, (m x - u x)) = 0 := by
    rw [sum_sub_distrib, show (∑ x, m x) = ∑ x, u x from hmass, sub_self]
  have sumDiv (a : A → ℝ) : (∑ x, a x / 2) = (∑ x, a x) / 2 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib, sumDiv, sum_add_distrib, hzero, add_zero] at h
  exact h

/-- The combined estimate used to add a block of positions. Cell data consist of
weights w, output prefixes Y and the averaged action U on a row vector.
In the paper a cell is indexed by h, Q and the restriction class of a word.
One may pad each row's finite index set by zero-weight cells.

The initial distribution p can be arbitrary. The scalar c is the mass of
one prefix under the uniform distribution. The three terms on the right
are the prefix error, the cost of exceptional rows and the decaying term. -/
theorem Walk.mean_test_bound (W : Walk G A B) (bad : A → Prop) [DecidablePred bad]
    (H : A → (B → ℝ) → Prop) (hz : ∀ x, H x 0)
    (hstep : ∀ f, Walk.GoodTest H f → Walk.GoodTest H (W.step f))
    (w : A → C → ℝ) (Y : A → C → A) (U : A → (B → ℝ) → C → B → ℝ)
    (hw : ∀ x t, 0 ≤ w x t) (hw1 : ∀ x, ∑ t, w x t = 1)
    (hpair : ∀ x (f : A → B → ℝ) (v : B → ℝ),
      (∑ z, v z * W.step f x z) =
        ∑ t, w x t * (∑ z, U x v t z * f (Y x t) z))
    (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hsmall : ∀ x, ¬ bad x → ∀ v, H x v → ∑ t, w x t * sq (U x v t) ≤ r ^ 2 * sq v)
    (q : ℕ) {f : A → B → ℝ} (hf : Walk.GoodTest H f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, sq (f x) ≤ R ^ 2)
    (p : A → B → ℝ) (hp : ∀ x z, 0 ≤ p x z) (hprob : (∑ x, ∑ z, p x z) = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : A, c) = 1) :
    (∑ x, ∑ z, p x z * |(W.step ^[q] f) x z|) ≤
      (∑ x, |(∑ z, p x z) - c|) / 2 +
      (q : ℝ) * (c * ∑ x : A, if bad x then (1 : ℝ) else 0) + r ^ q * R := by
  have contraction : ∀ (F : A → B → ℝ) (M : ℝ), Walk.GoodTest H F →
      (∀ y, sq (F y) ≤ M ^ 2) → ∀ x, ¬ bad x → sq (W.step F x) ≤ (r * M) ^ 2 := by
    intro F M hF hFM x hx
    apply row_bound (w x) (U x (W.step F x)) (fun t => F (Y x t)) _ r M (hw x) (hw1 x)
    · simpa only [sq, pow_two] using hpair x F (W.step F x)
    · exact hsmall x hx _ (hstep F hF x)
    · exact fun _ => hFM _
  have ht := W.test_bound bad H r R hr hR hz hstep contraction q hf hf1 hf2
  have transfer := prefix_transfer p (fun _ => c) (fun x => W.err bad q x + r ^ q * R)
    (fun x z => |(W.step ^[q] f) x z|) hp (fun _ => hc) (hprob.trans hc1.symm)
    (fun x => add_nonneg (W.err_nonneg bad q x) (by positivity))
    (W.compare bad q hf1).1 ht
  have he : (∑ x, c * (W.err bad q x + r ^ q * R)) =
      (q : ℝ) * (c * ∑ x : A, if bad x then (1 : ℝ) else 0) + r ^ q * R := by
    simp only [mul_add, sum_add_distrib]
    rw [← mul_sum, W.sum_err, ← sum_mul, hc1]
    ring
  rw [he] at transfer
  exact transfer.trans_eq (by ring)

end PrefixMixing

end

-- DeletionStep.lean
section

/-!
# Comparing two deletions from a uniform set

The proof uses ordinary finite sums of real numbers.  A field with values in
a real coordinate space is handled by summing the scalar estimate over its
coordinates.  Throughout, the three consecutive set sizes are k, k+1 and k+2.
-/

namespace DeletionStep
open Finset

variable {α : Type*} [DecidableEq α]

/-- Sum over ordered pairs of distinct points. -/
def distinctSum (A : Finset α) (f : α → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A.erase x, f x * f y

theorem distinctSum_eq (A : Finset α) (f : α → ℝ) :
    distinctSum A f = (∑ x ∈ A, f x) ^ 2 - ∑ x ∈ A, f x ^ 2 := by
  unfold distinctSum
  rw [sq, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum, ← sum_erase_add _ f hx]
  ring

/-- Sampling without replacement compared with independent samples.
The denominators are cleared to include sets of size zero or one. -/
theorem distinctSum_le (A : Finset α) (f : α → ℝ) :
    (A.card : ℝ) * distinctSum A f ≤ ((A.card : ℝ) - 1) * (∑ x ∈ A, f x) ^ 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  rw [distinctSum_eq]
  linarith only [cs]

/-- Count incidences by deleting a distinguished point, or by adjoining it. -/
theorem incidence (U : Finset α) (k : ℕ) (f : Finset α → α → ℝ) :
    (∑ S ∈ U.powersetCard (k + 1), ∑ x ∈ S, f S x) =
      ∑ R ∈ U.powersetCard k, ∑ x ∈ U \ R, f (insert x R) x := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, x⟩ h
    rcases mem_sigma.mp h with ⟨hS, hx⟩
    rcases mem_powersetCard.mp hS with ⟨hs, hc⟩
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset x S).trans hs, ?_⟩,
      mem_sdiff.mpr ⟨hs hx, notMem_erase _ _⟩⟩
    change (S.erase x).card = k
    rw [card_erase_of_mem hx, hc, Nat.add_sub_cancel]
  · rintro ⟨R, x⟩ h
    rcases mem_sigma.mp h with ⟨hR, hx⟩
    rcases mem_powersetCard.mp hR with ⟨hs, hc⟩
    rcases mem_sdiff.mp hx with ⟨hu, hn⟩
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hu hs, ?_⟩, mem_insert_self _ _⟩
    change (insert x R).card = k + 1
    rw [card_insert_of_notMem hn, hc]
  · rintro ⟨S, x⟩ h
    have hx : x ∈ S := (mem_sigma.mp h).2
    simp only [insert_erase hx]
  · rintro ⟨R, x⟩ h
    have hx : x ∉ R := (mem_sdiff.mp (mem_sigma.mp h).2).2
    simp only [erase_insert hx]
  · rintro ⟨S, x⟩ h
    have hx : x ∈ S := (mem_sigma.mp h).2
    simp only [insert_erase hx]

/-- Unnormalized deletion and extension sums. -/
def del (f : Finset α → ℝ) (S : Finset α) := ∑ x ∈ S, f (S.erase x)
/-- The sum over `x ∈ U \ R` of `f (insert x R)`. -/
def extSum (U : Finset α) (f : Finset α → ℝ) (R : Finset α) :=
  ∑ x ∈ U \ R, f (insert x R)

private lemma del_insert (f : Finset α → ℝ) {B : Finset α} {x : α} (hx : x ∉ B) :
    del f (insert x B) = f B + ∑ y ∈ B, f (insert x (B.erase y)) := by
  unfold del
  rw [sum_insert hx, erase_insert hx]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [erase_insert_of_ne (show x ≠ y from fun h => hx (h.symm ▸ hy))]

/-- Equal deletions contribute a diagonal term. Two different deletions
have a common remainder of size k and two different extension points. -/
theorem deletion_identity (U : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard (k + 2), (del f S) ^ 2) =
      ((U.card - (k + 1) : ℕ) : ℝ) * (∑ B ∈ U.powersetCard (k + 1), f B ^ 2) +
        ∑ R ∈ U.powersetCard k, distinctSum (U \ R) (fun x => f (insert x R)) := by
  let g := fun (B : Finset α) (y : α) => ∑ x ∈ U \ B, f B * f (insert x (B.erase y))
  calc
    _ = ∑ S ∈ U.powersetCard (k + 2), ∑ x ∈ S, f (S.erase x) * del f S := by
      apply sum_congr rfl
      intro S _
      rw [← sum_mul, sq]
      rfl
    _ = ∑ B ∈ U.powersetCard (k + 1), ∑ x ∈ U \ B,
          f ((insert x B).erase x) * del f (insert x B) :=
        incidence U (k + 1) (fun S x => f (S.erase x) * del f S)
    _ = ∑ B ∈ U.powersetCard (k + 1),
          (((U.card - (k + 1) : ℕ) : ℝ) * (f B) ^ 2 + ∑ y ∈ B, g B y) := by
      apply sum_congr rfl
      intro B hB
      have hc : (U \ B).card = U.card - (k + 1) := by
        rw [card_sdiff_of_subset (mem_powersetCard.mp hB).1, (mem_powersetCard.mp hB).2]
      have hdiag : ((U.card - (k + 1) : ℕ) : ℝ) * (f B) ^ 2 =
          ∑ _x ∈ U \ B, f B ^ 2 := by rw [sum_const, hc, nsmul_eq_mul]
      unfold g
      rw [hdiag, sum_comm (s := B), ← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      have hn := (mem_sdiff.mp hx).2
      rw [erase_insert hn, del_insert f hn, mul_add, mul_sum, sq]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, incidence U k g]
      congr 1
      apply sum_congr rfl
      intro R _
      unfold distinctSum
      apply sum_congr rfl
      intro y hy
      unfold g
      rw [erase_insert (mem_sdiff.mp hy).2, sdiff_insert]

/-- The deletion estimate before dividing by the size of each layer. -/
theorem deletion_bound (U : Finset α) (k : ℕ) (hk : k + 2 ≤ U.card)
    (f : Finset α → ℝ) :
    ((U.card - k : ℕ) : ℝ) * (∑ S ∈ U.powersetCard (k + 2), (del f S) ^ 2) ≤
      ((U.card - k : ℕ) : ℝ) * (((U.card - (k + 1) : ℕ) : ℝ) *
        ∑ B ∈ U.powersetCard (k + 1), f B ^ 2) +
      ((U.card - (k + 1) : ℕ) : ℝ) * (∑ R ∈ U.powersetCard k, (extSum U f R) ^ 2) := by
  rw [deletion_identity, mul_add]
  apply add_le_add_right
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro R hR
  have hc : (U \ R).card = U.card - k := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hR).1, (mem_powersetCard.mp hR).2]
  have hq : ((U.card - k : ℕ) : ℝ) - 1 = ((U.card - (k + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ U.card), Nat.cast_sub (by omega : k + 1 ≤ U.card),
      Nat.cast_add, Nat.cast_one]
    ring
  have h := distinctSum_le (U \ R) (fun x => f (insert x R))
  rw [hc, hq] at h
  exact h

omit [DecidableEq α] in
/-- Number of incidences between adjacent layers, counted in two ways. -/
theorem count_edges (U : Finset α) (k : ℕ) :
    ((U.powersetCard (k + 1)).card : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((U.powersetCard k).card : ℝ) * ((U.card - k : ℕ) : ℝ) := by
  classical
  have h := incidence U k (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  calc
    _ = ∑ S ∈ U.powersetCard (k + 1), (S.card : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun S hS => congrArg Nat.cast (mem_powersetCard.mp hS).2.symm
    _ = ∑ R ∈ U.powersetCard k, ((U \ R).card : ℝ) := h
    _ = _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro R hR
      rw [card_sdiff_of_subset (mem_powersetCard.mp hR).1, (mem_powersetCard.mp hR).2]

-- a, b, c are the layer sizes. The incidences have counts a*j=b*q and b*r=c*m.
private lemma normalize {a b c j r q m x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hj : 0 < j) (hm : 0 < m)
    (hab : a * j = b * q) (hbc : b * r = c * m)
    (h : m * x ≤ m * (q * y) + q * z) :
    x / j ^ 2 / a ≤ 1 / j * (y / b) + r / j * (z / m ^ 2 / c) := by
  have hx : m * a * j ^ 2 * (x / j ^ 2 / a) = m * x := by
    calc
      _ = m * (x / j ^ 2 / a * a * j ^ 2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ (pow_ne_zero 2 hj.ne')]
  have hy : m * a * j ^ 2 * (1 / j * (y / b)) = m * (q * y) := by
    calc
      _ = m * (a * j) * (1 / j * j) * (y / b) := by ring
      _ = m * (b * q) * 1 * (y / b) := by rw [hab, div_mul_cancel₀ _ hj.ne']
      _ = m * (q * (y / b * b)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hb.ne']
  have hz : m * a * j ^ 2 * (r / j * (z / m ^ 2 / c)) = q * z := by
    calc
      _ = m * (a * j) * (r / j * j) * (z / m ^ 2 / c) := by ring
      _ = m * (b * q) * r * (z / m ^ 2 / c) := by rw [hab, div_mul_cancel₀ _ hj.ne']
      _ = q * (b * r) * m * (z / m ^ 2 / c) := by ring
      _ = q * (c * m) * m * (z / m ^ 2 / c) := by rw [hbc]
      _ = q * (z / m ^ 2 / c * c * m ^ 2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
  apply (mul_le_mul_iff_right₀ (show 0 < m * a * j ^ 2 by positivity)).mp
  rw [mul_add, hx, hy, hz]
  exact h

/-- Mean squared norm on the layer of t-subsets of U. -/
noncomputable def energy (U : Finset α) (t : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard t, f S ^ 2) / (U.powersetCard t).card

/-- On the t-layer, average over all deletions of one element. -/
noncomputable def up (t : ℕ) (f : Finset α → ℝ) (S : Finset α) : ℝ := del f S / t

/-- On the t-layer, average over all extensions by one element. -/
noncomputable def down (U : Finset α) (t : ℕ) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  extSum U f S / (U.card - t : ℕ)

private lemma div_sum_sq {β : Type*} (S : Finset β) (f : β → ℝ) (r : ℝ) :
    (∑ x ∈ S, (f x / r) ^ 2) = (∑ x ∈ S, f x ^ 2) / r ^ 2 := by
  simp only [div_pow]
  simp only [div_eq_mul_inv, sum_mul]

/-- Deletion recurrence, with j = k+2. All averages are uniform. -/
theorem deletion_recurrence (U : Finset α) (k : ℕ) (hk : k + 2 ≤ U.card)
    (f : Finset α → ℝ) :
    energy U (k + 2) (up (k + 2) f) ≤
      1 / ((k + 2 : ℕ) : ℝ) * energy U (k + 1) f +
      ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * energy U k (down U k f) := by
  have hp (t : ℕ) (ht : t ≤ U.card) : 0 < ((U.powersetCard t).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr ht))
  unfold energy up down
  rw [div_sum_sq, div_sum_sq]
  exact normalize (hp _ hk) (hp (k + 1) (by omega)) (hp k (by omega))
    (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    (count_edges U (k + 1)) (count_edges U k) (deletion_bound U k hk f)

end DeletionStep

end

-- HarmonicFill.lean
section

/-!
# The free coordinates of a harmonic function

The type ι indexes the free positions and α is the set of all labels. We fix the
other entries, so f is a real function of the free entries only. The convention
in the paper makes f zero on repetitions and on tuples meeting the fixed entries.
We first change the summation domain in each free position using harmonicity.
-/

open Finset

namespace HarmonicFill

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α]

/-- A harmonic row, extended by zero, sums to zero on every coordinate line. -/
def Harmonic (f : (ι → α) → ℝ) : Prop :=
  ∀ i z, ∑ a, f (Function.update z i a) = 0

private lemma total_zero (i : ι) (f : (ι → α) → ℝ)
    (h : ∀ z, ∑ a, f (Function.update z i a) = 0) :
    ∑ z, f z = 0 := by
  classical
  let e := Equiv.funSplitAt i α
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type_right]
  apply sum_eq_zero
  intro y _
  cases isEmpty_or_nonempty α with
  | inl hm => exact sum_of_isEmpty _
  | inr hn =>
    obtain ⟨b⟩ := hn
    have aux (a : α) : Function.update (e.symm (b, y)) i a = e.symm (a, y) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [e, Equiv.funSplitAt]
      · simp [e, Equiv.funSplitAt, hj]
    simpa only [aux] using h (e.symm (b, y))

variable [DecidableEq α]

/-- The available labels in position i are those not used in other positions. -/
def available (z : ι → α) (i : ι) : Finset α :=
  ((univ.erase i).image z)ᶜ

omit [DecidableEq α] in
/-- One unrestricted coordinate makes the whole rectangular sum vanish. -/
private lemma box_zero {f : (ι → α) → ℝ} (hf : Harmonic f)
    (S : ι → Finset α) (i : ι) :
    ∑ z ∈ Fintype.piFinset (Function.update S i univ), f z = 0 := by
  classical
  let U := Fintype.piFinset (Function.update S i univ)
  have hu : (univ : Finset (ι → α)).filter (· ∈ U) = U := by ext; simp
  change ∑ z ∈ U, f z = 0
  rw [← hu, sum_filter]
  apply total_zero i
  intro z
  have mem (a : α) : Function.update z i a ∈ U ↔ z ∈ U := by
    simp only [U, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j; simp
      · simpa only [Function.update_of_ne hj] using h j
    · intro h j
      by_cases hj : j = i
      · subst j; simp
      · simpa only [Function.update_of_ne hj] using h j
  by_cases hz : z ∈ U
  · simp only [mem, hz, ite_true, hf i z]
  · simp only [mem, hz, ite_false, sum_const_zero]

lemma flip_one {f : (ι → α) → ℝ} (hf : Harmonic f)
    (S : ι → Finset α) (i : ι) (B : Finset α) :
    (∑ z ∈ Fintype.piFinset (Function.update S i Bᶜ), f z) =
      -∑ z ∈ Fintype.piFinset (Function.update S i B), f z := by
  let R := Function.update S i (univ : Finset α)
  have aux (E : Finset α) :
      Fintype.piFinset (Function.update S i E) =
      (Fintype.piFinset R).filter (fun z => z i ∈ E) := by
    have h : E ⊆ R i := by simp [R]
    simpa only [R, Function.update_idem] using
      Fintype.piFinset_update_eq_filter_piFinset_mem R i h
  rw [aux Bᶜ, aux B, eq_neg_iff_add_eq_zero, add_comm]
  simp only [mem_compl, sum_filter_add_sum_filter_not]
  exact box_zero hf S i

/-- Replace the free labels outside B by labels in B, with one sign per position. -/
theorem sum_outside_eq {f : (ι → α) → ℝ} (hf : Harmonic f) (B : Finset α) :
    (∑ z ∈ Fintype.piFinset (fun _ : ι => Bᶜ), f z) =
    (-1 : ℝ) ^ Fintype.card ι * ∑ z ∈ Fintype.piFinset (fun _ : ι => B), f z := by
  let S (T : Finset ι) (j : ι) := if j ∈ T then Bᶜ else B
  have aux (T : Finset ι) :
      (∑ z ∈ Fintype.piFinset (S T), f z) =
      (-1 : ℝ) ^ T.card * ∑ z ∈ Fintype.piFinset (fun _ : ι => B), f z := by
    induction T using Finset.induction_on with
    | empty => simp [S]
    | @insert i T hi ih =>
      have h₁ : Function.update (S T) i Bᶜ = S (insert i T) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [S]
        · simp [S, hj]
      have h₂ : Function.update (S T) i B = S T := by
        funext j
        by_cases hj : j = i
        · subst j; simp [S, hi]
        · simp [hj]
      have step := flip_one hf (S T) i B
      rw [h₁, h₂, ih] at step
      rw [step, card_insert_of_notMem hi, pow_succ, mul_neg_one, neg_mul]
  simpa [S] using aux univ

/-- The fixed labels are Y. The other labels in the input are listed by x. -/
def labels (Y : Finset α) (x : ι → α) : Finset α := Y ∪ univ.image x

/-- The row vanishes on repeated entries and entries already fixed. -/
def Supported (Y : Finset α) (f : (ι → α) → ℝ) : Prop :=
  ∀ z, f z ≠ 0 → Function.Injective z ∧ ∀ i, z i ∉ Y

omit [Fintype α] in
/-- Every nonzero summand is a reordering of x. This also holds if x itself
has a repetition, in which case both sides are zero. -/
theorem sum_inside_eq {Y : Finset α} {f : (ι → α) → ℝ} (hs : Supported Y f)
    (x : ι → α) :
    (∑ z ∈ Fintype.piFinset (fun _ : ι => labels Y x), f z) =
      ∑ σ : Equiv.Perm ι, f (x ∘ σ) := by
  symm
  refine sum_bij_ne_zero (fun σ _ _ => x ∘ σ) ?_ ?_ ?_ ?_
  · intro σ _ _
    refine Fintype.mem_piFinset.mpr ?_
    intro i
    exact mem_union_right _ (mem_image_of_mem x (mem_univ (σ i)))
  · intro σ _ hσ τ _ _ heq
    have hinj := (hs (x ∘ σ) hσ).1
    have hx : Function.Injective x := by
      intro i j hij
      have h : σ.symm i = σ.symm j := hinj (by simpa using hij)
      exact σ.symm.injective h
    exact Equiv.ext (fun i => hx (congrFun heq i))
  · intro z hz hne
    obtain ⟨hinj, hout⟩ := hs z hne
    have ex (i : ι) : ∃ j, x j = z i := by
      have h : z i ∈ labels Y x := Fintype.mem_piFinset.mp hz i
      obtain ⟨j, _, hj⟩ := mem_image.mp ((mem_union.mp h).resolve_left (hout i))
      exact ⟨j, hj⟩
    choose r hr using ex
    have hrinj : Function.Injective r := by
      intro i j he
      exact hinj ((hr i).symm.trans ((congrArg x he).trans (hr j)))
    let σ := Equiv.ofBijective r hrinj.bijective_of_finite
    have heq : x ∘ σ = z := funext hr
    exact ⟨σ, mem_univ _, by rw [heq]; exact hne, heq⟩
  · intros; rfl

/-- The sum defining the outside in the harmonic fill calculation. -/
noncomputable def outside (Y : Finset α) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∑ z ∈ Fintype.piFinset (fun _ : ι => (labels Y x)ᶜ), f z

theorem outside_eq {Y : Finset α} {f : (ι → α) → ℝ}
    (hf : Harmonic f) (hs : Supported Y f) (x : ι → α) :
    outside Y f x = (-1 : ℝ) ^ Fintype.card ι * ∑ σ : Equiv.Perm ι, f (x ∘ σ) := by
  rw [outside, sum_outside_eq hf, sum_inside_eq hs]

omit [DecidableEq α] in
private lemma reorder_sq (σ : Equiv.Perm ι) (f : (ι → α) → ℝ) :
    ∑ x, f (x ∘ σ) ^ 2 = ∑ x, f x ^ 2 := by
  exact (σ.symm.arrowCongr (Equiv.refl α)).sum_comp (fun x => f x ^ 2)

/-- The unnormalized sum has Euclidean operator norm at most k! on harmonic rows. -/
theorem outside_sq_le {Y : Finset α} {f : (ι → α) → ℝ}
    (hf : Harmonic f) (hs : Supported Y f) :
    ∑ x, outside Y f x ^ 2 ≤
      ((Fintype.card ι).factorial : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  let d : ℝ := (Fintype.card ι).factorial
  have pointwise (x : ι → α) :
      outside Y f x ^ 2 ≤ d * ∑ σ : Equiv.Perm ι, f (x ∘ σ) ^ 2 := by
    rw [outside_eq hf hs x, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow,
      one_mul]
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Equiv.Perm ι => (1 : ℝ))
      (fun σ => f (x ∘ σ))
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ,
      Fintype.card_perm, d] using cs
  calc
    _ ≤ ∑ x, d * ∑ σ : Equiv.Perm ι, f (x ∘ σ) ^ 2 :=
      sum_le_sum fun x _ => pointwise x
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp only [reorder_sq, sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, d]
      rw [sq, mul_assoc]

theorem factorial_ratio_nat (k m : ℕ) (h : 3 * k ≤ m) :
    2 ^ k * k.factorial ≤ m.descFactorial k := by
  calc
    _ ≤ 2 ^ k * k ^ k := Nat.mul_le_mul_left _ k.factorial_le_pow
    _ = (2 * k) ^ k := (mul_pow _ _ _).symm
    _ ≤ (m + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_sub_le_descFactorial m k

/-- With at least 3k available outside labels the ratio is at most 2⁻ᵏ. -/
theorem factorial_ratio (k m : ℕ) (h : 3 * k ≤ m) :
    (k.factorial : ℝ) / (m.descFactorial k : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
  have hp : 0 < m.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast factorial_ratio_nat k m h

/-- The conditional averaging bound in squared Euclidean norm. Here m is the
number of labels outside the original tuple. The zero extension allows summing
over the full Cartesian product before dividing by the falling factorial. -/
theorem conditional_sq_le {Y : Finset α} {f : (ι → α) → ℝ}
    (hf : Harmonic f) (hs : Supported Y f) (m : ℕ) (hm : 3 * Fintype.card ι ≤ m) :
    ∑ x, (outside Y f x / (m.descFactorial (Fintype.card ι) : ℝ)) ^ 2 ≤
      ((1 / 2 : ℝ) ^ Fintype.card ι) ^ 2 * ∑ x, f x ^ 2 := by
  let k := Fintype.card ι
  let d : ℝ := m.descFactorial k
  calc
    _ = (∑ x, outside Y f x ^ 2) / d ^ 2 := by simp only [k, d, div_pow, sum_div]
    _ ≤ ((k.factorial : ℝ) ^ 2 * ∑ x, f x ^ 2) / d ^ 2 :=
        div_le_div_of_nonneg_right (outside_sq_le hf hs) (sq_nonneg _)
    _ = ((k.factorial : ℝ) / d) ^ 2 * ∑ x, f x ^ 2 := by rw [div_pow, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (factorial_ratio k m hm) 2)
      (sum_nonneg fun _ _ => sq_nonneg _)

/-! ### A prescribed pattern of fixed and free entries

The input and output orderings may differ. The first block, indexed by J,
is prescribed by the pattern. Only the second block, indexed by ι, is resampled.
-/

variable {κ J : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J]

/--
The split tuple given by `(e.symm.arrowCongr (Equiv.refl α)).trans
(Equiv.sumArrowEquivProdArrow J ι α)`.
-/
def splitTuple (e : J ⊕ ι ≃ κ) (α : Type*) :
    (κ → α) ≃ (J → α) × (ι → α) :=
  (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow J ι α)

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [Fintype α]
    [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J] in
private lemma fixed_entry (e : J ⊕ ι ≃ κ) (y : J → α) (z : ι → α) (j : J) :
    (splitTuple e α).symm (y, z) (e (.inl j)) = y j := by
  simp [splitTuple]

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [Fintype α]
    [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J] in
private lemma free_entry (e : J ⊕ ι ≃ κ) (y : J → α) (z : ι → α) (i : ι) :
    (splitTuple e α).symm (y, z) (e (.inr i)) = z i := by
  simp [splitTuple]

/-- The row given by `f ((splitTuple e α).symm (y, z))`. -/
def row (e : J ⊕ ι ≃ κ) (f : (κ → α) → ℝ) (y : J → α) (z : ι → α) : ℝ :=
  f ((splitTuple e α).symm (y, z))

omit [Fintype ι] [DecidableEq α] [Fintype κ] [DecidableEq J] [Fintype J] in
lemma row_harmonic {f : (κ → α) → ℝ} (hf : Harmonic f)
    (e : J ⊕ ι ≃ κ) (y : J → α) : Harmonic (row e f y) := by
  intro i z
  refine Eq.trans ?_ (hf (e (.inr i)) ((splitTuple e α).symm (y, z)))
  apply sum_congr rfl
  intro a _
  apply congrArg f
  funext j
  obtain ⟨q, rfl⟩ := e.surjective j
  cases q with
  | inl t =>
    rw [fixed_entry, Function.update_of_ne (by simp), fixed_entry]
  | inr t =>
    by_cases ht : t = i
    · subst t; rw [free_entry, Function.update_self, Function.update_self]
    · rw [free_entry, Function.update_of_ne ht, Function.update_of_ne (by simp [ht]), free_entry]

omit [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq κ] [DecidableEq J] [DecidableEq ι] in
lemma row_supported {f : (κ → α) → ℝ} (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (e : J ⊕ ι ≃ κ) (y : J → α) : Supported (univ.image y) (row e f y) := by
  intro z h
  have inj := hz ((splitTuple e α).symm (y, z)) h
  constructor
  · intro i j he
    have heq := inj ((free_entry e y z i).trans (he.trans (free_entry e y z j).symm))
    exact Sum.inr.inj (e.injective heq)
  · intro i hi
    obtain ⟨j, _, he⟩ := mem_image.mp hi
    have heq := inj ((fixed_entry e y z j).trans (he.trans (free_entry e y z i).symm))
    exact Sum.inl_ne_inr (e.injective heq)

/-- The conditional averaging operator of a fixed overlap pattern, using zero
extension. On an injective input the number of available labels is N − s. -/
noncomputable def pattern (inp out : J ⊕ ι ≃ κ) (f : (κ → α) → ℝ) (x : κ → α) : ℝ :=
  let y := (splitTuple inp α x).1
  let z := (splitTuple inp α x).2
  outside (univ.image y) (row out f y) z /
    ((Fintype.card α - Fintype.card κ).descFactorial (Fintype.card ι) : ℝ)

omit [DecidableEq J] in
/-- Sum the row estimates, allowing arbitrary input and output position orderings.
The squared operator norm is bounded by (2⁻ᵏ)². -/
theorem pattern_sq_le {f : (κ → α) → ℝ} (hf : Harmonic f)
    (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (inp out : J ⊕ ι ≃ κ)
    (hm : 3 * Fintype.card ι ≤ Fintype.card α - Fintype.card κ) :
    ∑ x, pattern inp out f x ^ 2 ≤
      ((1 / 2 : ℝ) ^ Fintype.card ι) ^ 2 * ∑ x, f x ^ 2 := by
  classical
  rw [← (splitTuple inp α).symm.sum_comp (fun x => pattern inp out f x ^ 2),
      ← (splitTuple out α).symm.sum_comp (fun x => f x ^ 2),
      Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro y _
  simpa only [pattern, Equiv.apply_symm_apply, row] using
    conditional_sq_le (row_harmonic hf out y) (row_supported hz out y) _ hm

omit [DecidableEq ι] [Fintype α] [DecidableEq κ] [DecidableEq J] in
lemma labels_eq_image (inp : J ⊕ ι ≃ κ) (x : κ → α) :
    labels (univ.image (splitTuple inp α x).1) (splitTuple inp α x).2 =
      univ.image x := by
  ext a
  simp only [labels, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
    · exact ⟨inp (.inl j), hj⟩
    · exact ⟨inp (.inr i), hi⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl⟩ := inp.surjective k
    cases j with
    | inl j => exact Or.inl ⟨j, hk⟩
    | inr i => exact Or.inr ⟨i, hk⟩

omit [DecidableEq κ] [DecidableEq J] in
/-- For an injective input, the pattern operator is exactly the uniform average
over ordered injective fillings outside the input labels. -/
theorem pattern_eq_average {f : (κ → α) → ℝ} (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (inp out : J ⊕ ι ≃ κ) (x : κ → α) (hx : Function.Injective x) :
    pattern inp out f x =
      (∑ z : ι ↪ ↥(univ.image x)ᶜ,
        row out f (splitTuple inp α x).1 (fun i => (z i).val)) /
      (Fintype.card (ι ↪ ↥(univ.image x)ᶜ) : ℝ) := by
  unfold pattern outside
  dsimp only
  rw [labels_eq_image, Fintype.card_embedding_eq, Fintype.card_coe, card_compl,
      card_image_of_injective _ hx, card_univ]
  congr 1
  symm
  refine sum_bij_ne_zero (fun z _ _ i => (z i).val) ?_ ?_ ?_ ?_
  · intro z _ _
    exact Fintype.mem_piFinset.mpr (fun i => (z i).property)
  · intro z _ _ w _ _ he
    exact Function.Embedding.ext fun i => Subtype.ext (congrFun he i)
  · intro z hmem hne
    have hi := (row_supported hz out (splitTuple inp α x).1 z hne).1
    let e : ι ↪ ↥(univ.image x)ᶜ :=
      ⟨fun i => ⟨z i, Fintype.mem_piFinset.mp hmem i⟩,
       fun _ _ h => hi (congrArg Subtype.val h)⟩
    exact ⟨e, mem_univ _, hne, rfl⟩
  · intros; rfl

section Mixture

variable {Ω β : Type*} [Fintype β]

/-- Combine a finite collection of conditional bounds. Taking c ω = 2⁻ᵏ
and R to be the squared norm of the input gives the precise dependence on
the sum of the boundary weights, before division by the number of patterns. -/
theorem mixture_sq_le (S : Finset Ω) (g : Ω → β → ℝ) (c : Ω → ℝ) (R : ℝ)
    (hc : ∀ ω ∈ S, 0 ≤ c ω) (hR : 0 ≤ R)
    (hb : ∀ ω ∈ S, ∑ x, (g ω x) ^ 2 ≤ (c ω) ^ 2 * R) :
    ∑ x, (∑ ω ∈ S, g ω x) ^ 2 ≤ (∑ ω ∈ S, c ω) ^ 2 * R := by
  have pair (u : Ω) (hu : u ∈ S) (v : Ω) (hv : v ∈ S) :
      (∑ x, g u x * g v x) ≤ c u * c v * R := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (hc _ hu) (hc _ hv)) hR)
    calc
      _ ≤ (∑ x, (g u x) ^ 2) * ∑ x, (g v x) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq univ (g u) (g v)
      _ ≤ (c u ^ 2 * R) * (c v ^ 2 * R) := mul_le_mul (hb u hu) (hb v hv)
        (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) hR)
      _ = _ := by ring
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro u hu
  rw [sum_comm]
  exact sum_le_sum (fun v hv => pair v hv u hu)

/-- A uniform average of overlap patterns with varying numbers of free entries.
The last hypothesis is a scalar bound on the sum of the boundary weights. -/
theorem averaged_patterns_sq_le {f : (κ → α) → ℝ} (hf : Harmonic f)
    (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (S : Finset Ω) (hne : S.Nonempty) (k : Ω → ℕ)
    (inp out : ∀ ω, Fin (Fintype.card κ - k ω) ⊕ Fin (k ω) ≃ κ)
    (hm : ∀ ω ∈ S, 3 * k ω ≤ Fintype.card α - Fintype.card κ)
    (C : ℝ) (hc : ∑ ω ∈ S, (1 / 2 : ℝ) ^ k ω ≤ (S.card : ℝ) * C) :
    ∑ x, ((∑ ω ∈ S, pattern (inp ω) (out ω) f x) / (S.card : ℝ)) ^ 2 ≤
      C ^ 2 * ∑ x, f x ^ 2 := by
  let g := fun ω => pattern (inp ω) (out ω) f
  let c := fun ω => (1 / 2 : ℝ) ^ k ω
  have hb (ω : Ω) (hω : ω ∈ S) :
      ∑ x, g ω x ^ 2 ≤ c ω ^ 2 * ∑ x, f x ^ 2 := by
    have h : 3 * Fintype.card (Fin (k ω)) ≤ Fintype.card α - Fintype.card κ := by
      simpa using hm ω hω
    simpa only [Fintype.card_fin] using pattern_sq_le hf hz (inp ω) (out ω) h
  have hc0 (ω : Ω) (_ : ω ∈ S) : 0 ≤ c ω := by unfold c; positivity
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hC : (∑ ω ∈ S, c ω) / (S.card : ℝ) ≤ C := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact hc
  have hR : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = (∑ x, (∑ ω ∈ S, g ω x) ^ 2) / (S.card : ℝ) ^ 2 := by
      simp only [g, div_pow]
      rw [← sum_div]
    _ ≤ ((∑ ω ∈ S, c ω) ^ 2 * ∑ x, f x ^ 2) / (S.card : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mixture_sq_le S g c _ hc0 hR hb) (sq_nonneg _)
    _ = ((∑ ω ∈ S, c ω) / (S.card : ℝ)) ^ 2 * ∑ x, f x ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (sum_nonneg hc0) hpos.le) hC 2) hR

end Mixture

omit [DecidableEq α] in
/-- Restrict a Cartesian-product norm estimate to ordered tuples of distinct
labels. Only the input f needs to be extended by zero. -/
theorem restrict_sq_le (f g : (κ → α) → ℝ) (R : ℝ)
    (hz : ∀ z, f z ≠ 0 → Function.Injective z)
    (hb : ∑ z, g z ^ 2 ≤ R * ∑ z, f z ^ 2) :
    (∑ z : κ ↪ α, g z ^ 2) ≤ R * ∑ z : κ ↪ α, f z ^ 2 := by
  classical
  let val := fun z : κ ↪ α => (z : κ → α)
  let U := (univ : Finset (κ ↪ α)).image val
  have eq (u : (κ → α) → ℝ) :
      (∑ z ∈ U, u z ^ 2) = ∑ z : κ ↪ α, u z ^ 2 := by
    unfold U
    rw [sum_image]
    intro a _ b _ h
    exact Function.Embedding.ext (fun i => congrFun h i)
  have sum_f : (∑ z ∈ U, f z ^ 2) = ∑ z, f z ^ 2 := by
    refine sum_subset (subset_univ _) ?_
    intro z _ h
    have he : f z = 0 := by
      by_contra he
      exact h (mem_image.mpr ⟨⟨z, hz z he⟩, mem_univ _, rfl⟩)
    rw [he, zero_pow (by decide : 2 ≠ 0)]
  rw [← eq, ← eq, sum_f]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun _ _ _ => sq_nonneg _)) hb

end HarmonicFill

end

-- ExtendTuples.lean
section

/-!
# Extending bijections of ordered tuples

We first extend a bijection between the two images of an index type.
For tuples in the complement of a prescribed set we extend there and
take the identity on the remaining points.
-/

namespace ExtendTuples

theorem extend {α ι : Type*} [Finite α] [Finite ι] (x y : ι ↪ α) :
    ∃ p : Equiv.Perm α, ∀ i, p (x i) = y i := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  exact Equiv.Perm.exists_extending_pair x y x.injective y.injective

theorem extend_away {α ι : Type*} [Fintype α] [Finite ι]
    (B : Finset α) [DecidableEq α] (x y : ι ↪ ↥(Bᶜ)) :
    ∃ p : Equiv.Perm α, (∀ a ∈ B, p a = a) ∧ ∀ i, p (x i).val = (y i).val := by
  let := Fintype.ofFinite ι
  classical
  obtain ⟨q, hq⟩ := extend x y
  let r := Equiv.refl {a : α // a ∉ Bᶜ}
  refine ⟨Equiv.Perm.subtypeCongr (p := fun a => a ∈ Bᶜ) q r, ?_, ?_⟩
  · intro a ha
    have hn : a ∉ Bᶜ := by simpa using ha
    exact Equiv.Perm.subtypeCongr.right_apply q r hn
  · intro i
    exact (Equiv.Perm.subtypeCongr.left_apply_subtype q r (x i)).trans
      (congrArg Subtype.val (hq i))

end ExtendTuples

end

-- RestrictionCells.lean
section

/-!
## From grouped permutations to the prefix estimate

A move may contribute to several cells, for instance one per choice of
a larger set. Its masses in those cells must sum to its original mass.
Cells of mass zero are allowed. The conditional average in a cell is
computed explicitly from the weights of the individual permutations.
-/

open Finset
namespace PrefixMixing

variable {A B C G : Type*} [Fintype G] [Fintype C]

/-- The cells data used by `PrefixMixing`, carrying `mass`, `nonneg`, `split_mass`, `Y`, `agree`. -/
structure Cells (W : Walk G A B) (C : Type*) [Fintype C] where
  /-- The mass component of `Cells`, of type `A → C → G → ℝ`. -/
  mass : A → C → G → ℝ
  nonneg : ∀ x t g, 0 ≤ mass x t g
  split_mass : ∀ x g, ∑ t, mass x t g = W.w g
  /-- The `Y` component of `Cells`, of type `A → C → A`. -/
  Y : A → C → A
  agree : ∀ x t g, mass x t g ≠ 0 → W.p g x = Y x t

namespace Cells

variable {W : Walk G A B} (D : Cells W C)

/-- The sum over `g` of `D.mass x t g`. -/
def wt (x : A) (t : C) := ∑ g, D.mass x t g

lemma wt_nonneg (x : A) (t : C) : 0 ≤ D.wt x t :=
  sum_nonneg fun _ _ => D.nonneg _ _ _

lemma wt_one (x : A) : ∑ t, D.wt x t = 1 := by
  unfold wt
  rw [sum_comm]
  simp only [D.split_mass]
  exact W.total

variable (s : G → Equiv.Perm B)
/-- The action given by `(∑ g, D.mass x t g * v ((s g).symm z)) / D.wt x t`. -/
noncomputable def action (x : A) (v : B → ℝ) (t : C) (z : B) : ℝ :=
  (∑ g, D.mass x t g * v ((s g).symm z)) / D.wt x t

lemma cancel_wt (x : A) (v : B → ℝ) (t : C) (z : B) :
    D.wt x t * D.action s x v t z = ∑ g, D.mass x t g * v ((s g).symm z) := by
  unfold action
  by_cases he : D.wt x t = 0
  · rw [he, zero_mul]
    symm
    apply sum_eq_zero
    intro g hg
    have hi : D.mass x t g ≤ D.wt x t :=
      single_le_sum (f := D.mass x t) (fun i _ => D.nonneg x t i) hg
    rw [le_antisymm (hi.trans he.le) (D.nonneg x t g), zero_mul]
  · exact mul_div_cancel₀ _ he

variable [Fintype B]

/-- The grouped pairing before (R), obtained by permuting summation indices. -/
theorem pairing (hs : ∀ g z, W.s g z = s g z) (x : A) (f : A → B → ℝ) (v : B → ℝ) :
    (∑ z, v z * W.step f x z) =
      ∑ t, D.wt x t * ∑ z, D.action s x v t z * f (D.Y x t) z := by
  have part (t : C) : D.wt x t * (∑ z, D.action s x v t z * f (D.Y x t) z) =
      ∑ g, D.mass x t g * (∑ z, v z * f (W.p g x) (W.s g z)) := by
    rw [mul_sum]
    simp only [← mul_assoc, D.cancel_wt, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    by_cases h : D.mass x t g = 0
    · simp [h]
    rw [D.agree x t g h, ← Equiv.sum_comp (s g)
      (fun z => D.mass x t g * v ((s g).symm z) * f (D.Y x t) z)]
    simp only [Equiv.symm_apply_apply, hs, mul_sum, mul_assoc]
  simp only [part]
  rw [sum_comm (s := (univ : Finset C))]
  simp only [← sum_mul, D.split_mass]
  unfold Walk.step
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset B))]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro z _
  ring

/-- The quadratic form of the concrete restriction classes. -/
noncomputable def energy (x : A) (v : B → ℝ) :=
  ∑ t, D.wt x t * sq (D.action s x v t)

/-- The class energy is a weighted sum of correlations of pairs in one cell.
Unlike the probability of a particular output prefix, the denominator is
just the mass of a single explicit cell. -/
theorem pairs_energy (x : A) (v : B → ℝ) :
    D.energy s x v = ∑ t, ∑ g, ∑ h, D.mass x t g * D.mass x t h / D.wt x t *
      (∑ z, v ((s g).symm z) * v ((s h).symm z)) := by
  unfold energy sq
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  calc
    _ = ∑ z, ∑ g, ∑ h, D.mass x t g * D.mass x t h / D.wt x t *
        (v ((s g).symm z) * v ((s h).symm z)) := by
      apply sum_congr rfl
      intro z _
      rw [pow_two, ← mul_assoc, D.cancel_wt]
      unfold action
      simp only [div_eq_mul_inv, sum_mul, mul_sum]
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro h _
      ring
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      rw [sum_comm]

end Cells
end PrefixMixing

end

-- LowDegree.lean
section

/-!
# Combining mixing on short tuples with contraction on a kernel

T, S and U are the relabelling averages minus uniform averaging on the
m-, i- and t-layers. D and L average over supersets of size m starting
at i- and t-sets. In the application t = min m (D₀ - 2s).
The auxiliary target for L can also consist of all lifts to D₀-tuples.

The estimate on L's kernel and the estimate on relabelled short tuples
enter only as separate hypotheses. Their maximum is sufficient.
-/
namespace LowDegree
open Module.End Finset
open scoped RealInnerProductSpace
noncomputable section

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Each summand may be zero. Grouping by eigenvalue avoids choosing a
basis inside any eigenspace. -/
theorem eigen_sum_sq {ι : Type*} [Fintype ι] {T : E →ₗ[ℝ] E}
    (hs : T.IsSymmetric) (r : ι → ℝ) (hr : Function.Injective r)
    (v : ι → E) (hv : ∀ i, T (v i) = r i • v i) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum, sum_eq_single i, ← real_inner_self_eq_norm_sq]
  · intro j _ hj
    have eq := hs (v i) (v j)
    rw [hv, hv, real_inner_smul_left, real_inner_smul_right] at eq
    exact (mul_eq_mul_right_iff.mp eq).resolve_left (fun e => hj (hr e.symm))
  · simp

/-- An intertwiner between symmetric operators respects all the orthogonal
eigenspace decompositions. A bound checked on each eigenspace suffices. -/
theorem bound_of_eigen [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {S : F →ₗ[ℝ] F}
    (ht : T.IsSymmetric) (hs : S.IsSymmetric)
    (A : E →ₗ[ℝ] F) (hA : ∀ x, S (A x) = A (T x))
    {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ (r : ℝ) (x : E), T x = r • x → ‖A x‖ ≤ b * ‖x‖)
    (x : E) : ‖A x‖ ≤ b * ‖x‖ := by
  classical
  let v : Eigenvalues T → E := fun i => (ht.diagonalization x i).val
  have hsum : x = ∑ i, v i := by
    exact (ht.diagonalization.symm_apply_apply x).symm.trans
      (ht.diagonalization_symm_apply (ht.diagonalization x))
  have hv (i : Eigenvalues T) : T (v i) = i.val • v i :=
    mem_eigenspace_iff.mp (ht.diagonalization x i).property
  have hw (i : Eigenvalues T) : S (A (v i)) = i.val • A (v i) := by
    rw [hA, hv, map_smul]
  have hinj : Function.Injective (fun i : Eigenvalues T => i.val) := Subtype.val_injective
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [hsum, map_sum, mul_pow, eigen_sum_sq ht _ hinj v hv,
    eigen_sum_sq hs _ hinj (fun i => A (v i)) hw, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mpr (he _ _ (hv i))

/-- On an eigenvector of T either its eigenvalue is already at most ξ
in absolute value, or its image under L is zero. -/
theorem kernel_of_large_eigen {T : E →ₗ[ℝ] E} {U : H →ₗ[ℝ] H}
    (L : E →ₗ[ℝ] H) (hL : ∀ x, U (L x) = L (T x))
    {ξ : ℝ} (hU : ∀ z, ‖U z‖ ≤ ξ * ‖z‖)
    {r : ℝ} {x : E} (he : T x = r • x) (hr : ξ < |r|) : L x = 0 := by
  by_contra hx
  have h := hU (L x)
  rw [hL, he, map_smul, norm_smul, Real.norm_eq_abs] at h
  exact (mul_lt_mul_of_pos_right hr (norm_pos_iff.mpr hx)).not_ge h

/-- The operator reduction for the low and high layers. -/
theorem layer_bound [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {S : F →ₗ[ℝ] F} {U : H →ₗ[ℝ] H}
    (ht : T.IsSymmetric) (hs : S.IsSymmetric)
    (D : E →ₗ[ℝ] F) (L : E →ₗ[ℝ] H)
    (hD : ∀ x, S (D x) = D (T x)) (hL : ∀ x, U (L x) = L (T x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hU : ∀ z, ‖U z‖ ≤ ξ * ‖z‖)
    (hS : ∀ y, ‖S y‖ ≤ ‖y‖)
    (havg : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖D x‖ ≤ β * ‖x‖)
    (x : E) : ‖S (D x)‖ ≤ max ξ β * ‖x‖ := by
  have heq (u : E) : S ((S.comp D) u) = (S.comp D) (T u) :=
    congrArg S (hD u)
  refine bound_of_eigen ht hs (S.comp D) heq (hξ.trans (le_max_left _ _)) ?_ x
  intro r u hu
  change ‖S (D u)‖ ≤ _
  rcases le_or_gt |r| ξ with hr | hr
  · rw [hD, hu, map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hr.trans (le_max_left _ _)) (havg u) (norm_nonneg _)
      (hξ.trans (le_max_left _ _))
  · have hz := kernel_of_large_eigen L hL hU hu hr
    exact (hS _).trans ((hhigh _ hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-! ## Lifting a contraction to relabelled fields -/

variable {G X Y : Type*}

/-- The rows given by `EuclideanSpace ℝ X`. -/
abbrev Rows (X : Type*) := EuclideanSpace ℝ X

/-- An arbitrary weighted sum of pullbacks. In particular, the weights
may be the difference between a symmetric law and the uniform law. -/
def walk [Fintype G] (w : G → ℝ) (a : G → Equiv.Perm X) :
    Rows X →ₗ[ℝ] Rows X where
  toFun f := WithLp.toLp 2 (fun x => ∑ g, w g * f (a g x))
  map_add' f h := by
    ext x
    change (∑ g, w g * (f (a g x) + h (a g x))) =
      (∑ g, w g * f (a g x)) + ∑ g, w g * h (a g x)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => mul_add _ _ _
  map_smul' r f := by
    ext x
    change (∑ g, w g * (r * f (a g x))) = r * ∑ g, w g * f (a g x)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem walk_apply [Fintype G] (w : G → ℝ) (a : G → Equiv.Perm X)
    (f : Rows X) (x : X) :
    walk w a f x = ∑ g, w g * f (a g x) := rfl

theorem walk_symmetric [Fintype G] [Fintype X]
    (w : G → ℝ) (a : G → Equiv.Perm X) (inv : Equiv.Perm G)
    (hw : ∀ g, w (inv g) = w g)
    (ha : ∀ g x, a (inv g) (a g x) = x) : (walk w a).IsSymmetric := by
  intro f h
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Real.inner_apply, walk_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset X))]
  apply Fintype.sum_equiv inv
  intro g
  apply Fintype.sum_equiv (a g)
  intro x
  rw [hw, ha]
  ring

/--
The pull given by `WithLp.toLp 2 (fun i => f (p i)) map_add' _ _ := rfl map_smul' _ _ :=
rfl`.
-/
def pull (p : X → Y) : Rows Y →ₗ[ℝ] Rows X where
  toFun f := WithLp.toLp 2 (fun i => f (p i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- It is enough that every entry lies in the image of some equivariant
map. No comparison between different orbit sizes is needed. -/
theorem lift_contraction [Fintype G] [Fintype X] [Fintype Y]
    (w : G → ℝ) (a : G → Equiv.Perm X) (b : G → Equiv.Perm Y)
    (hs : (walk w b).IsSymmetric)
    (hcover : ∀ y, ∃ p : X → Y, (∀ g x, p (a g x) = b g (p x)) ∧ ∃ z, p z = y)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : ∀ u, ‖walk w a u‖ ≤ ξ * ‖u‖)
    (f : Rows Y) : ‖walk w b f‖ ≤ ξ * ‖f‖ := by
  refine bound_of_eigen hs hs (walk w b) (fun _ => rfl) hξ ?_ f
  intro r v hv
  rcases le_or_gt |r| ξ with hr | hr
  · rw [hv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have hz : v = 0 := by
    ext y
    obtain ⟨p, hp, z, rfl⟩ := hcover y
    have heq (u : Rows Y) : walk w a (pull p u) = pull p (walk w b u) := by
      ext x
      change (∑ g, w g * u (p (a g x))) = ∑ g, w g * u (b g (p x))
      simp only [hp]
    have h := kernel_of_large_eigen (pull p) heq hsmall hv hr
    exact congrArg (fun u : Rows X => u z) h
  simp [hz]

variable {V : Type*} {t s D : ℕ}

/-- The tuple type represented by `Fin s ↪ V`. -/
abbrev Tuple (V : Type*) (s : ℕ) := Fin s ↪ V
/-- The layer given by `{P : Finset V // P.card = t}`. -/
abbrev Layer (V : Type*) (t : ℕ) := {P : Finset V // P.card = t}
/-- The entry given by `Layer V t × Tuple V s × Tuple V s`. -/
abbrev Entry (V : Type*) (t s : ℕ) := Layer V t × Tuple V s × Tuple V s

/-- The on tuple given by `(Equiv.refl (Fin s)).embeddingCongr g`. -/
def onTuple (s : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Tuple V s) :=
  (Equiv.refl (Fin s)).embeddingCongr g

/--
The on layer given by `g.finsetCongr.subtypeEquiv (by intro P; simp
[Equiv.finsetCongr_apply])`.
-/
def onLayer (t : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Layer V t) :=
  g.finsetCongr.subtypeEquiv (by intro P; simp [Equiv.finsetCongr_apply])

/-- The on entry given by `(onLayer t g).prodCongr ((onTuple s g).prodCongr (onTuple s g))`. -/
def onEntry (t s : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Entry V t s) :=
  (onLayer t g).prodCongr ((onTuple s g).prodCongr (onTuple s g))

theorem entry_cancel (g k : Equiv.Perm V) (h : ∀ x, k (g x) = x) (y : Entry V t s) :
    onEntry t s k (onEntry t s g y) = y := by
  obtain ⟨P, x, z⟩ := y
  have ht (v : Tuple V s) : onTuple s k (onTuple s g v) = v :=
    Function.Embedding.ext fun i => h (v i)
  have hp : onLayer t k (onLayer t g P) = P := by
    apply Subtype.ext
    change (P.val.map g.toEmbedding).map k.toEmbedding = P.val
    ext x
    simp only [mem_map]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, he⟩
      have hx : k (g a) = x := he
      rw [h] at hx
      exact hx ▸ ha
    · intro hx
      exact ⟨g x, ⟨x, hx, rfl⟩, h x⟩
  change (onLayer t k (onLayer t g P), onTuple s k (onTuple s g x),
    onTuple s k (onTuple s g z)) = _
  rw [hp, ht, ht]

/-- Specify each of the three objects by positions in one D-tuple. -/
def place (p : Entry (Fin D) t s) (z : Tuple V D) : Entry V t s :=
  (⟨p.1.val.map z, by rw [card_map, p.1.property]⟩, p.2.1.trans z, p.2.2.trans z)

theorem place_relabel (p : Entry (Fin D) t s) (g : Equiv.Perm V) (z : Tuple V D) :
    place p (onTuple D g z) = onEntry t s g (place p z) := by
  apply Prod.ext
  · apply Subtype.ext
    change p.1.val.map (onTuple D g z) = (p.1.val.map z).map g.toEmbedding
    rw [map_map]
    rfl
  · apply Prod.ext <;> exact Function.Embedding.ext fun _ => rfl

/-- Every triple (P,x,y) can be encoded by one D-tuple when t + 2s ≤ D.
Overlaps between the three objects are allowed. -/
theorem exists_place [Fintype V] (hd : t + 2 * s ≤ D) (hn : D ≤ Fintype.card V)
    (y : Entry V t s) :
    ∃ (p : Entry (Fin D) t s) (z : Tuple V D), place p z = y := by
  classical
  obtain ⟨P, x, y⟩ := y
  let A := P.val ∪ univ.map x ∪ univ.map y
  have ha : A.card ≤ D := by
    have hx : (univ.map x).card = s := by simp
    have hy : (univ.map y).card = s := by simp
    have h₁ := card_union_le P.val (univ.map x)
    have h₂ := card_union_le (P.val ∪ univ.map x) (univ.map y)
    have hp := P.property
    unfold A
    omega
  obtain ⟨B, hB, hcard⟩ := exists_superset_card_eq ha hn
  let e : ↥B ≃ Fin D := Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hcard)
  let z : Tuple V D := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hz (u : ↥B) : z (e u) = u.val := by
    change (e.symm (e u)).val = u.val
    rw [e.symm_apply_apply]
  let J := univ.filter (fun i => z i ∈ P.val)
  have hJ : J.map z = P.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hi).2
    · intro h
      have hu : a ∈ B := hB (mem_union_left _ (mem_union_left _ h))
      have he : z (e ⟨a, hu⟩) = a := hz _
      exact mem_map.mpr ⟨e ⟨a, hu⟩, mem_filter.mpr ⟨mem_univ _, he.symm ▸ h⟩, he⟩
  have lift (v : Tuple V s) (hv : ∀ i, v i ∈ B) :
      ∃ u : Tuple (Fin D) s, u.trans z = v := by
    let u : Tuple (Fin D) s :=
      ⟨fun i => e ⟨v i, hv i⟩, by
        intro i j hij
        exact v.injective (congrArg Subtype.val (e.injective hij))⟩
    exact ⟨u, Function.Embedding.ext fun i => hz ⟨v i, hv i⟩⟩
  obtain ⟨u, hu⟩ := lift x (fun i => hB <| mem_union_left _ <|
    mem_union_right _ <| mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  obtain ⟨v, hv⟩ := lift y (fun i => hB <| mem_union_right _ <|
    mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  have hj : J.card = t := by rw [← card_map z, hJ, P.property]
  refine ⟨(⟨J, hj⟩, u, v), z, ?_⟩
  exact Prod.ext (Subtype.ext hJ) (Prod.ext hu hv)

/-- The required low-layer estimate for matrix fields. Inputs are actual
ordered tuples and the field coordinates are indexed by triples (P,x,y).
Take t = min m (D - 2*s), with 2*s ≤ D. -/
theorem field_contraction [Fintype V] [Fintype G]
    (hd : t + 2 * s ≤ D) (hn : D ≤ Fintype.card V)
    (w : G → ℝ) (a : G → Equiv.Perm V) (inv : Equiv.Perm G)
    (hw : ∀ g, w (inv g) = w g)
    (ha : ∀ g x, a (inv g) (a g x) = x)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : ∀ u, ‖walk w (fun g => onTuple D (a g)) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V t s)) :
    ‖walk w (fun g => onEntry t s (a g)) f‖ ≤ ξ * ‖f‖ := by
  apply lift_contraction w (fun g => onTuple D (a g)) (fun g => onEntry t s (a g))
    (walk_symmetric _ _ inv hw (fun g y => entry_cancel _ _ (ha g) y)) _ hξ hsmall f
  intro y
  obtain ⟨p, z, h⟩ := exists_place hd hn y
  exact ⟨place p, fun g v => place_relabel p (a g) v, z, h⟩

/-- Relabelling commutes with averaging over supersets. The common
multiplier may include the change of normalization between layers. -/
theorem supersets_intertwine [Fintype V] [DecidableEq V] [Fintype G] {m i : ℕ}
    (w : G → ℝ) (a : G → Equiv.Perm V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s)) (r : ℝ)
    (hB : ∀ f e, B f e = r * ∑ P : Layer V m,
      if e.1.val ⊆ P.val then f (P, e.2) else 0)
    (x : Rows (Entry V m s)) :
    walk w (fun g => onEntry i s (a g)) (B x) =
      B (walk w (fun g => onEntry m s (a g)) x) := by
  ext e
  rw [walk_apply, hB]
  have hfix (g : G) :
      B x (onEntry i s (a g) e) = r * ∑ P : Layer V m,
        if e.1.val ⊆ P.val then x (onEntry m s (a g) (P, e.2)) else 0 := by
    rw [hB]
    apply congrArg (r * ·)
    symm
    apply Fintype.sum_equiv (onLayer m (a g))
    intro P
    have hcond : (onEntry i s (a g) e).1.val ⊆ (onLayer m (a g) P).val ↔
        e.1.val ⊆ P.val := map_subset_map (f := (a g).toEmbedding)
    by_cases hc : e.1.val ⊆ P.val
    · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
      rfl
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.mp hc)]
  calc
    _ = r * ∑ g, ∑ P : Layer V m, w g *
        (if e.1.val ⊆ P.val then x (onEntry m s (a g) (P, e.2)) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      rw [hfix, ← mul_sum, mul_left_comm]
    _ = _ := by
      rw [sum_comm]
      apply congrArg (r * ·)
      apply sum_congr rfl
      intro P _
      by_cases hc : e.1.val ⊆ P.val <;> simp [hc, walk_apply]

/-- The two steps together, specialized to the three layers of fields.
Use the counting norm on each layer. A sub/superset average from m to i
is multiplied by √(card(layer m) / card(layer i)) in this convention.
The scale on L does not affect its kernel or the intertwining relation. -/
theorem field_layer_bound [Fintype V] [Fintype G] {m i : ℕ}
    (hd : t + 2 * s ≤ D) (hn : D ≤ Fintype.card V)
    (w : G → ℝ) (a : G → Equiv.Perm V) (inv : Equiv.Perm G)
    (hw : ∀ g, w (inv g) = w g) (ha : ∀ g x, a (inv g) (a g x) = x)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hB : ∀ x, walk w (fun g => onEntry i s (a g)) (B x) =
      B (walk w (fun g => onEntry m s (a g)) x))
    (hL : ∀ x, walk w (fun g => onEntry t s (a g)) (L x) =
      L (walk w (fun g => onEntry m s (a g)) x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : ∀ u, ‖walk w (fun g => onTuple D (a g)) u‖ ≤ ξ * ‖u‖)
    (hS : ∀ y, ‖walk w (fun g => onEntry i s (a g)) y‖ ≤ ‖y‖)
    (havg : ∀ x, ‖B x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖B x‖ ≤ β * ‖x‖)
    (f : Rows (Entry V m s)) :
    ‖walk w (fun g => onEntry i s (a g)) (B f)‖ ≤ max ξ β * ‖f‖ := by
  have hsym (j : ℕ) : (walk w (fun g => onEntry j s (a g))).IsSymmetric :=
    walk_symmetric _ _ inv hw (fun g y => entry_cancel _ _ (ha g) y)
  exact layer_bound (hsym m) (hsym i) B L hB hL hξ
    (field_contraction hd hn w a inv hw ha hξ hsmall) hS havg hhigh f

end
end LowDegree

end

end BabaiDiameter

namespace BabaiDiameter

-- BoundaryDecay.lean
section

/-!
## A boundary estimate for a single permutation
For a set S of size s at most one hundredth of the ambient size,
average 2^(-|wS \ S|) over the s-subsets. The result is at most (4/5)^s
when at most half the labels are fixed. This is the counting step in Lemma 8.
-/

open Finset
namespace BoundaryDecay
variable {α : Type*} [DecidableEq α]
/-- The boundary given by `S.image w \ S`. -/
def boundary (w : Equiv.Perm α) (S : Finset α) : Finset α := S.image w \ S
/-- The weight given by `(1 / 2 : ℝ) ^ (boundary w S).card`. -/
noncomputable def weight (w : Equiv.Perm α) (S : Finset α) : ℝ :=
  (1 / 2 : ℝ) ^ (boundary w S).card
/-- The touch given by `S.image w ∪ S.image w.symm`. -/
def touch (w : Equiv.Perm α) (S : Finset α) : Finset α :=
  S.image w ∪ S.image w.symm

lemma weight_nonneg (w : Equiv.Perm α) (S : Finset α) : 0 ≤ weight w S := by
  unfold weight
  positivity

/-- Insertion can lose only the point which is inserted. -/
lemma loss (w : Equiv.Perm α) (S : Finset α) (z : α) :
    weight w (insert z S) ≤ 2 * weight w S := by
  have sub : boundary w S ⊆ insert z (boundary w (insert z S)) := by
    intro y hy
    obtain ⟨h, hs⟩ := mem_sdiff.mp hy
    by_cases he : y = z
    · exact mem_insert.mpr (.inl he)
    exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨image_mono w (subset_insert _ _) h,
      fun hh => (mem_insert.mp hh).elim he hs⟩))
  have hc := (card_le_card sub).trans (card_insert_le _ _)
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 ≤ 1) hc
  rw [pow_succ] at h
  unfold weight
  linarith only [h]

lemma untouched (w : Equiv.Perm α) (S : Finset α) (z : α) (hz : z ∉ touch w S) :
    boundary w (insert z S) = if w z = z then boundary w S else insert (w z) (boundary w S) := by
  have hx : z ∉ S.image w := fun h => hz (mem_union.mpr (.inl h))
  have hw : w z ∉ S := fun h => hz (mem_union.mpr (.inr
    (mem_image.mpr ⟨w z, h, w.symm_apply_apply z⟩)))
  unfold boundary
  rw [image_insert]
  ext y
  split
  · next h =>
    rw [h]
    simp only [mem_sdiff, mem_insert]
    by_cases h' : y = z
    · subst y; simp [hx]
    · simp [h']
  · next h =>
    simp only [mem_sdiff, mem_insert]
    by_cases h' : y = z
    · subst y; simp [hx, Ne.symm h]
    by_cases h'' : y = w z
    · subst y; simp [hw, h]
    simp [h', h'']

lemma per_point (w : Equiv.Perm α) (S : Finset α) (z : α) (hz : z ∉ S) :
    weight w (insert z S) ≤
      (1 / 2 + (if w z = z then 1 / 2 else 0) + (if z ∈ touch w S then 3 / 2 else 0)) *
      weight w S := by
  have hp := weight_nonneg w S
  by_cases hb : z ∈ touch w S
  · simp only [hb, ↓reduceIte]
    split <;> linarith only [hp, loss w S z]
  have hn : w z ∉ boundary w S := by
    intro h
    obtain ⟨x, hx, he⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact hz (w.injective he ▸ hx)
  unfold weight
  rw [untouched w S z hb]
  by_cases he : w z = z
  · simp only [hb, he, ↓reduceIte]
    exact le_of_eq (by ring)
  · simp only [hb, he, ↓reduceIte, card_insert_of_notMem hn, pow_succ]
    exact le_of_eq (by ring)

variable [Fintype α]
/-- The filtered set `univ.filter (fun z => w z = z)` used by `BoundaryDecay`. -/
def fixed (w : Equiv.Perm α) := univ.filter (fun z => w z = z)

lemma one_step (w : Equiv.Perm α) (S : Finset α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * S.card ≤ Fintype.card α) :
    (∑ z ∈ univ \ S, weight w (insert z S)) ≤
      ((univ \ S).card : ℝ) * ((4 / 5) * weight w S) := by
  let L := univ \ S
  have hf : (L.filter fun z => w z = z).card ≤ (fixed w).card :=
    card_le_card (filter_subset_filter _ (subset_univ L))
  have ht : (L.filter fun z => z ∈ touch w S).card ≤ S.card + S.card := by
    have hs : (L.filter fun z => z ∈ touch w S) ⊆ touch w S :=
      fun _ h => (mem_filter.mp h).2
    exact (card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hc : L.card = Fintype.card α - S.card := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have hnat : 5 * (L.filter fun z => w z = z).card +
      15 * (L.filter fun z => z ∈ touch w S).card ≤ 3 * L.card := by omega
  have hreal : 5 * ((L.filter fun z => w z = z).card : ℝ) +
      15 * ((L.filter fun z => z ∈ touch w S).card : ℝ) ≤ 3 * (L.card : ℝ) := by
    exact_mod_cast hnat
  have hh : (∑ z ∈ L, (1 / 2 + (if w z = z then 1 / 2 else 0) +
      (if z ∈ touch w S then 3 / 2 else 0) : ℝ)) ≤ L.card * (4 / 5 : ℝ) := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    linarith only [hreal]
  refine (sum_le_sum (s := L) fun z h => per_point w S z (mem_sdiff.mp h).2).trans ?_
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (weight_nonneg w S)

/-- Average over actual subsets, with no conditional distributions.
The right hand side has the layer size so no division is needed. -/
theorem boundary_decay (w : Equiv.Perm α) (s : ℕ)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * s ≤ Fintype.card α) :
    (∑ S ∈ (univ : Finset α).powersetCard s, weight w S) ≤
      (((univ : Finset α).powersetCard s).card : ℝ) * (4 / 5) ^ s := by
  let U : Finset α := univ
  induction s with
  | zero => simp [weight, boundary]
  | succ s ih =>
    specialize ih (by omega)
    have count := DeletionStep.count_edges U s
    have hpos : 0 < ((s + 1 : ℕ) : ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ = ∑ S ∈ U.powersetCard (s + 1), ∑ _z ∈ S, weight w S := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S hs
        rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hs).2]
      _ = ∑ R ∈ U.powersetCard s, ∑ z ∈ U \ R, weight w (insert z R) :=
        DeletionStep.incidence U s (fun S _ => weight w S)
      _ ≤ ∑ R ∈ U.powersetCard s, ((U.card - s : ℕ) : ℝ) * (4 / 5 * weight w R) := by
        apply sum_le_sum
        intro R hr
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hr
        have h := one_step w R hfix (by omega)
        change ((∑ z ∈ U \ R, weight w (insert z R)) ≤
          ((U \ R).card : ℝ) * ((4 / 5) * weight w R)) at h
        rw [card_sdiff_of_subset hsub, hcard] at h
        exact h
      _ ≤ ((U.card - s : ℕ) : ℝ) * (4 / 5 * (((U.powersetCard s).card : ℝ) * (4 / 5) ^ s)) := by
        rw [← mul_sum, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by norm_num)) (by positivity)
      _ = _ := by
        change _ = ((s + 1 : ℕ) : ℝ) * (((U.powersetCard (s + 1)).card : ℝ) * (4 / 5) ^ (s + 1))
        rw [pow_succ, ← mul_assoc ((s + 1 : ℕ) : ℝ), mul_comm ((s + 1 : ℕ) : ℝ), count]
        ring

end BoundaryDecay

end

-- HighDegree.lean
section

/-!
# High-degree contraction by averaging over supersets

For a scalar field on m-subsets, the high-degree condition is orthogonality
to each indicator of containing a set of size less than d. The final theorem
sums the estimate over arbitrary finite coordinate sets, giving the squared
Euclidean or Frobenius norm bound for vector or matrix fields.
-/

namespace HighDegree
open Finset DeletionStep

variable {α : Type*} [DecidableEq α]

/-- The pairing given by `(∑ S ∈ U.powersetCard m, f S * g S) / (U.powersetCard m).card`. -/
noncomputable def pairing (U : Finset α) (m : ℕ) (f g : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard m, f S * g S) / (U.powersetCard m).card

/-- The contains given by `if A ⊆ S then 1 else 0`. -/
def contains (A S : Finset α) : ℝ := if A ⊆ S then 1 else 0

/-- Orthogonality to the spanning indicators of degree less than d. -/
def High (U : Finset α) (m d : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ A ⊆ U, A.card < d → pairing U m f (contains A) = 0

omit [DecidableEq α] in
theorem energy_nonneg (U : Finset α) (m : ℕ) (f : Finset α → ℝ) :
    0 ≤ energy U m f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

omit [DecidableEq α] in
theorem pairing_self (U : Finset α) (m : ℕ) (f : Finset α → ℝ) :
    pairing U m f f = energy U m f := by simp only [pairing, energy, sq]

omit [DecidableEq α] in
theorem pairing_sq_le (U : Finset α) (m : ℕ) (f g : Finset α → ℝ) :
    (pairing U m f g) ^ 2 ≤ energy U m f * energy U m g := by
  unfold pairing energy
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

omit [DecidableEq α] in
private lemma layer_pos (U : Finset α) {m : ℕ} (hm : m ≤ U.card) :
    0 < ((U.powersetCard m).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr hm))

/-- Averaging over extensions is adjoint to averaging over deletions. -/
theorem adjoint (U : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    pairing U k (down U k f) g = pairing U (k + 1) f (up (k + 1) g) := by
  have h : (∑ R ∈ U.powersetCard k, extSum U f R * g R) =
      ∑ S ∈ U.powersetCard (k + 1), f S * del g S := by
    unfold extSum del
    simp only [sum_mul, mul_sum]
    rw [incidence U k (fun S x => f S * g (S.erase x))]
    apply sum_congr rfl
    intro R _
    apply sum_congr rfl
    intro x hx
    rw [erase_insert (mem_sdiff.mp hx).2]
  have hd : ((U.card - k : ℕ) : ℝ) * (U.powersetCard k).card =
      ((k + 1 : ℕ) : ℝ) * (U.powersetCard (k + 1)).card := by
    rw [mul_comm, ← count_edges, mul_comm]
  unfold pairing down up
  simp only [div_mul_eq_mul_div, ← mul_div_assoc]
  have sumDiv (S : Finset (Finset α)) (v : Finset α → ℝ) (r : ℝ) :
      (∑ x ∈ S, v x / r) = (∑ x ∈ S, v x) / r := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sumDiv, sumDiv, div_div, div_div, h, hd]

/-- Deleting one point preserves the indicator, up to the fraction
of deletion choices not hitting A. -/
theorem del_contains (A S : Finset α) :
    del (contains A) S = ((S.card - A.card : ℕ) : ℝ) * contains A S := by
  by_cases hs : A ⊆ S
  · have hf : S.filter (fun x => A ⊆ S.erase x) = S \ A := by
      ext x
      rw [mem_filter, mem_sdiff]
      constructor
      · exact fun h => ⟨h.1, fun hx => notMem_erase _ _ (h.2 hx)⟩
      · rintro ⟨hx, hn⟩
        exact ⟨hx, fun y hy => mem_erase.mpr ⟨fun e => hn (e ▸ hy), hs hy⟩⟩
    unfold del contains
    rw [ite_eq_left hs, mul_one, ← sum_filter, hf, sum_const, nsmul_eq_mul, mul_one,
      card_sdiff_of_subset hs]
  · have hn (x : α) : ¬ A ⊆ S.erase x := fun h => hs (h.trans (erase_subset _ _))
    simp [del, contains, hn, hs]

theorem pairing_down_contains (U : Finset α) (k : ℕ) (f : Finset α → ℝ) (A : Finset α) :
    pairing U k (down U k f) (contains A) =
      (((k + 1 - A.card : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      pairing U (k + 1) f (contains A) := by
  rw [adjoint]
  unfold pairing
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  unfold up
  rw [del_contains, (mem_powersetCard.mp hS).2]
  ring

theorem High.down_step {U : Finset α} {k d : ℕ} {f : Finset α → ℝ}
    (h : High U (k + 1) d f) : High U k d (down U k f) := by
  intro A ha hc
  rw [pairing_down_contains, h A ha hc, mul_zero]

/-- On its own layer the indicator of containing A is a point mass. -/
theorem pairing_point {U A : Finset α} {k : ℕ} (ha : A ∈ U.powersetCard k)
    (f : Finset α → ℝ) :
    pairing U k f (contains A) = f A / (U.powersetCard k).card := by
  unfold pairing
  rw [sum_eq_single_of_mem A ha]
  · simp [contains]
  · intro B hb hn
    have hn' : ¬ A ⊆ B := by
      intro h
      have hc : B.card ≤ A.card := by
        rw [(mem_powersetCard.mp hb).2, (mem_powersetCard.mp ha).2]
      exact hn (eq_of_subset_of_card_le h hc).symm
    simp [contains, hn']

theorem High.energy_zero {U : Finset α} {k d : ℕ} {f : Finset α → ℝ}
    (h : High U k d f) (hk : k < d) : energy U k f = 0 := by
  unfold energy
  have hv : ∀ A ∈ U.powersetCard k, f A ^ 2 = 0 := by
    intro A ha
    have hp := h A (mem_powersetCard.mp ha).1 (by rw [(mem_powersetCard.mp ha).2]; exact hk)
    have hn : 0 < ((U.powersetCard k).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨A, ha⟩)
    rw [pairing_point ha] at hp
    have hz := (div_eq_zero_iff.mp hp).resolve_right hn.ne'
    rw [hz, zero_pow (by decide : 2 ≠ 0)]
  rw [sum_eq_zero hv, zero_div]

/-- Positive part, allowing the induction to go below the degree cutoff. -/
noncomputable def factor (d j : ℕ) : ℝ := max (1 - (d : ℝ) / j) 0

theorem factor_nonneg (d j : ℕ) : 0 ≤ factor d j := le_max_right _ _

private lemma factor_eq {d j : ℕ} (hj : 0 < j) (hd : d ≤ j) :
    factor d j = 1 - (d : ℝ) / j :=
  max_eq_left (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hj)).mpr (Nat.cast_le.mpr hd)))

private lemma coeff {d k : ℕ} (hd : d ≤ k + 1) :
    1 / ((k + 2 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * factor d (k + 1)
      = factor d (k + 2) := by
  have h₁ : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [factor_eq (by omega) hd, factor_eq (by omega) (by omega), div_mul_eq_mul_div,
    ← add_div, mul_sub, mul_one, mul_div_cancel₀ _ h₁.ne']
  have he : 1 + (((k + 1 : ℕ) : ℝ) - d) = ((k + 2 : ℕ) : ℝ) - d := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [he, sub_div, div_self h₂.ne']

private lemma pullback {U : Finset α} {k : ℕ} {f : Finset α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : energy U (k + 1) (up (k + 1) (down U k f)) ≤ c * energy U k (down U k f)) :
    energy U k (down U k f) ≤ c * energy U (k + 1) f := by
  let g := down U k f
  have hs := pairing_sq_le U (k + 1) f (up (k + 1) g)
  rw [← adjoint] at hs
  change (pairing U k g g) ^ 2 ≤ _ at hs
  rw [pairing_self] at hs
  rcases (energy_nonneg U k g).eq_or_lt with hz | hp
  · change energy U k g ≤ _
    rw [← hz]
    exact mul_nonneg hc (energy_nonneg _ _ _)
  · apply (mul_le_mul_iff_left₀ hp).mp
    calc
      energy U k g * energy U k g = (energy U k g) ^ 2 := (sq _).symm
      _ ≤ energy U (k + 1) f * energy U (k + 1) (up (k + 1) g) := hs
      _ ≤ energy U (k + 1) f * (c * energy U k g) :=
        mul_le_mul_of_nonneg_left hu (energy_nonneg _ _ _)
      _ = _ := by ring

private lemma pairing_down_one (U : Finset α) {k : ℕ} (hk : k + 1 ≤ U.card)
    (g : Finset α → ℝ) :
    pairing U k (down U k (fun _ => 1)) g = pairing U k (fun _ => 1) g := by
  unfold pairing
  congr 1
  apply sum_congr rfl
  intro S hs
  have hm : 0 < ((U.card - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold down extSum
  rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset (mem_powersetCard.mp hs).1,
    (mem_powersetCard.mp hs).2, div_self hm.ne']

-- For d = 0 we do not assume any orthogonality. At the bottom step
-- each singleton has just one deletion, so the energy is unchanged.
private lemma energy_up_one (U : Finset α) (hu : 1 ≤ U.card) (g : Finset α → ℝ) :
    energy U 1 (up 1 g) = energy U 0 g := by
  let gs := fun S => g S ^ 2
  calc
    _ = pairing U 1 (fun _ => 1) (up 1 gs) := by
      unfold energy pairing
      congr 1
      apply sum_congr rfl
      intro S hs
      obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
      simp [up, del, gs]
    _ = pairing U 0 (down U 0 (fun _ => 1)) gs := (adjoint U 0 _ _).symm
    _ = pairing U 0 (fun _ => 1) gs := pairing_down_one U hu _
    _ = _ := by simp only [pairing, energy, gs, one_mul]

/-- One high-degree contraction step on the actual subset layers. -/
theorem High.step {U : Finset α} {d : ℕ} (k : ℕ)
    (hk : k + 1 ≤ U.card) {f : Finset α → ℝ} (h : High U (k + 1) d f) :
    energy U k (down U k f) ≤ factor d (k + 1) * energy U (k + 1) f := by
  induction k generalizing f with
  | zero =>
      by_cases hd : d = 0
      · subst d
        apply pullback (factor_nonneg _ _)
        rw [show factor 0 (0 + 1) = 1 by simp [factor], one_mul]
        exact (energy_up_one U hk _).le
      · rw [h.down_step.energy_zero (by omega)]
        exact mul_nonneg (factor_nonneg _ _) (energy_nonneg _ _ _)
  | succ k ih =>
      by_cases hs : k + 1 < d
      · rw [h.down_step.energy_zero hs]
        exact mul_nonneg (factor_nonneg _ _) (energy_nonneg _ _ _)
      have hlo : d ≤ k + 1 := by omega
      let g := down U (k + 1) f
      have hi := ih (by omega) h.down_step
      apply pullback (factor_nonneg _ _)
      calc
        energy U (k + 2) (up (k + 2) g)
          ≤ 1 / ((k + 2 : ℕ) : ℝ) * energy U (k + 1) g +
            ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * energy U k (down U k g) :=
          deletion_recurrence U k hk g
        _ ≤ 1 / ((k + 2 : ℕ) : ℝ) * energy U (k + 1) g +
            ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) *
              (factor d (k + 1) * energy U (k + 1) g) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hi (by positivity)) _
        _ = _ := by rw [← mul_assoc, ← add_mul, coeff hlo]

/-- Direct uniform average of f over m-sets in U which contain A.
This formula has no reference to an ordering of the added points. -/
noncomputable def average (U : Finset α) (m : ℕ) (f : Finset α → ℝ)
    (A : Finset α) : ℝ :=
  let T := (U.powersetCard m).filter (fun S => A ⊆ S)
  (∑ S ∈ T, f S) / T.card

private lemma average_ratio (U : Finset α) {m : ℕ} (hm : m ≤ U.card)
    (f : Finset α → ℝ) (A : Finset α) :
    average U m f A = pairing U m f (contains A) / pairing U m (fun _ => 1) (contains A) := by
  unfold pairing
  rw [div_div_div_cancel_right₀ (layer_pos U hm).ne']
  simp only [contains, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- The direct average agrees with averaging first over a single extra point. -/
theorem average_next (U : Finset α) {k : ℕ} (hk : k + 1 ≤ U.card)
    (f : Finset α → ℝ) {A : Finset α} (ha : A.card ≤ k) :
    average U (k + 1) f A = average U k (down U k f) A := by
  have hc : 0 < (((k + 1 - A.card : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [average_ratio U hk, average_ratio U (by omega : k ≤ U.card),
    ← pairing_down_one U hk (contains A), pairing_down_contains, pairing_down_contains,
    mul_div_mul_left _ _ hc.ne']

theorem average_point {U A : Finset α} {i : ℕ} (ha : A ∈ U.powersetCard i)
    (f : Finset α → ℝ) : average U i f A = f A := by
  have hi : i ≤ U.card := powersetCard_nonempty.mp ⟨A, ha⟩
  rw [average_ratio U hi, pairing_point ha, pairing_point ha,
    div_div_div_cancel_right₀ (layer_pos U hi).ne', div_one]

omit [DecidableEq α] in
private lemma energy_eq {U : Finset α} {i : ℕ} {f g : Finset α → ℝ}
    (h : ∀ S ∈ U.powersetCard i, f S = g S) : energy U i f = energy U i g := by
  unfold energy
  congr 1
  exact sum_congr rfl fun S hs => congrArg (fun x : ℝ => x ^ 2) (h S hs)

/-- The test in degree r suffices to test all degrees up to r. -/
private lemma high_iff_layer_aux (U : Finset α) (r k : ℕ) (hk : r + k ≤ U.card)
    (f : Finset α → ℝ) :
    High U (r + k) (r + 1) f ↔
      ∀ A ∈ U.powersetCard r, average U (r + k) f A = 0 := by
  constructor
  · intro h A ha
    rw [average_ratio U hk, h A (mem_powersetCard.mp ha).1 (by
      rw [(mem_powersetCard.mp ha).2]
      omega), zero_div]
  · intro hz
    induction k generalizing f with
    | zero =>
        intro B _ _
        unfold pairing
        have hv : ∀ A ∈ U.powersetCard r, f A * contains B A = 0 := by
          intro A ha
          have hA := hz A ha
          rw [Nat.add_zero, average_point ha] at hA
          rw [hA, zero_mul]
        rw [Nat.add_zero, sum_eq_zero hv, zero_div]
    | succ k ih =>
        have hr : High U (r + k) (r + 1) (down U (r + k) f) := by
          apply ih (by omega)
          intro A ha
          have ha' : A.card ≤ r + k := by rw [(mem_powersetCard.mp ha).2]; omega
          rw [← average_next U (by omega : r + k + 1 ≤ U.card) f ha']
          exact hz A ha
        intro B hb hB
        have hv := hr B hb hB
        rw [pairing_down_contains] at hv
        have hc : 0 < (((r + k + 1 - B.card : ℕ) : ℝ) / ((r + k + 1 : ℕ) : ℝ)) :=
          div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
        exact (mul_eq_zero.mp hv).resolve_left hc.ne'

/-- For d = r+1 ≤ m+1, high degree is equivalent to the vanishing
of all direct extension averages on the single layer of r-sets. -/
theorem high_iff_average_zero {U : Finset α} {r m : ℕ} (hr : r ≤ m) (hm : m ≤ U.card)
    (f : Finset α → ℝ) :
    High U m (r + 1) f ↔ ∀ A ∈ U.powersetCard r, average U m f A = 0 := by
  have h := high_iff_layer_aux U r (m-r) (by omega) f
  rw [Nat.add_sub_of_le hr] at h
  exact h

private lemma factor_mono (d : ℕ) {j m : ℕ} (hj : 0 < j) (hle : j ≤ m) :
    factor d j ≤ factor d m := by
  apply max_le_max _ le_rfl
  exact sub_le_sub_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (Nat.cast_pos.mpr hj)
      (Nat.cast_le.mpr hle)) 1

/-- Retaining the exact one-step factors yields the product estimate. -/
theorem High.product_aux {U : Finset α} {d : ℕ} (i k : ℕ)
    (hm : i + k ≤ U.card) {f : Finset α → ℝ} (h : High U (i + k) d f) :
    energy U i (average U (i + k) f) ≤
      (∏ r ∈ range k, factor d (i + r + 1)) * energy U (i + k) f := by
  induction k generalizing f with
  | zero =>
      simp only [range_zero, prod_empty, one_mul, Nat.add_zero]
      exact le_of_eq (energy_eq fun _ hS => average_point hS f)
  | succ k ih =>
      have hprev := ih (by omega) h.down_step
      have hstep := h.step (i + k) hm
      have hE : energy U i (average U (i + k + 1) f) =
          energy U i (average U (i + k) (down U (i + k) f)) := by
        apply energy_eq
        intro S hs
        exact average_next U hm f (by rw [(mem_powersetCard.mp hs).2]; exact Nat.le_add_right i k)
      rw [prod_range_succ, mul_assoc]
      apply le_trans (le_of_eq hE)
      apply le_trans hprev
      exact mul_le_mul_of_nonneg_left hstep (prod_nonneg fun _ _ => factor_nonneg _ _)

/-- Squared norm of the direct average over m-sets containing an i-set. -/
theorem High.product {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) {f : Finset α → ℝ} (h : High U m d f) :
    energy U i (average U m f) ≤
      (∏ r ∈ range (m-i), factor d (i + r + 1)) * energy U m f := by
  have he := Nat.add_sub_of_le hi
  have h' : High U (i + (m-i)) d f := by rw [he]; exact h
  have hv := h'.product_aux i (m-i) (by omega)
  rw [he] at hv
  exact hv

private lemma product_le_power (d i k m : ℕ) (hk : i + k ≤ m) :
    (∏ r ∈ range k, factor d (i + r + 1)) ≤ factor d m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [prod_range_succ, pow_succ]
      exact mul_le_mul (ih (by omega)) (factor_mono d (by omega) hk)
        (factor_nonneg _ _) (pow_nonneg (factor_nonneg _ _) _)

/-- The positive-part estimate in the paper. If m = i the factor is 1,
including when d exceeds m. -/
theorem High.contraction {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) {f : Finset α → ℝ} (h : High U m d f) :
    energy U i (average U m f) ≤
      max (1 - (d : ℝ) / m) 0 ^ (m-i) * energy U m f := by
  apply le_trans (h.product hi hm)
  exact mul_le_mul_of_nonneg_right (product_le_power d i (m-i) m (by omega))
    (energy_nonneg _ _ _)

/-- Taking d = 0 gives the usual contraction with no vanishing assumption. -/
theorem contraction {U : Finset α} {i m : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) (f : Finset α → ℝ) :
    energy U i (average U m f) ≤ energy U m f := by
  have h : High U m 0 f := fun _ _ hc => (Nat.not_lt_zero _ hc).elim
  simpa using h.contraction hi hm

/-- Sum the scalar estimate over the coordinates of a vector or matrix. -/
theorem vector_contraction {ι : Type*} (I : Finset ι) {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) (F : ι → Finset α → ℝ)
    (h : ∀ a ∈ I, High U m d (F a)) :
    (∑ a ∈ I, energy U i (average U m (F a))) ≤
      max (1 - (d : ℝ) / m) 0 ^ (m-i) * ∑ a ∈ I, energy U m (F a) := by
  rw [mul_sum]
  exact sum_le_sum fun a ha => (h a ha).contraction hi hm

end HighDegree

end

-- CellMatrix.lean
section

/-!
## The matrix of a finite family of restriction classes

Each matrix entry is a sum over weighted pairs from the same class.
A permutation matrix appears as an equality of two output labels.
-/

open Finset
namespace PrefixMixing
variable {B : Type*} [Fintype B]

/-- The sum over `i` of `∑ j, M i j * (v i * v j)`. -/
def form (M : B → B → ℝ) (v : B → ℝ) := ∑ i, ∑ j, M i j * (v i * v j)
/-- The sum over `i` of `∑ j, M i j ^ 2`. -/
def frobSq (M : B → B → ℝ) := ∑ i, ∑ j, M i j ^ 2

theorem form_sub (M N : B → B → ℝ) (v : B → ℝ) :
    form (M - N) v = form M v - form N v := by
  simp only [form, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem form_bound (M : B → B → ℝ) (v : B → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hM : frobSq M ≤ δ ^ 2) : form M v ≤ δ * sq v := by
  have hcs := sum_mul_sq_le_sq_mul_sq ((univ : Finset B) ×ˢ (univ : Finset B))
    (fun p => M p.1 p.2) (fun p => v p.1 * v p.2)
  simp only [sum_product, mul_pow] at hcs
  have prod : (∑ i, ∑ j, v i ^ 2 * v j ^ 2) = (sq v) ^ 2 := by
    rw [pow_two]
    simp only [sq, sum_mul_sum]
  rw [prod] at hcs
  apply le_of_sq_le_sq
  · rw [mul_pow]
    exact hcs.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
  · exact mul_nonneg hδ (sum_nonneg fun _ _ => sq_nonneg _)

theorem form_sum {ι : Type*} [Fintype ι] (K : ι → B → B → ℝ) (v : B → ℝ) :
    form (fun i j => ∑ t, K t i j) v = ∑ t, form (K t) v := by
  simp only [form, sum_mul]
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem form_pair [DecidableEq B] (s t : Equiv.Perm B) (a : ℝ) (v : B → ℝ) :
    form (fun i j => if s i = t j then a else 0) v =
      a * (∑ z, v (s.symm z) * v (t.symm z)) := by
  unfold form
  have he (i j : B) : s i = t j ↔ t.symm (s i) = j := (t.symm_apply_eq).symm
  simp only [he, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← Equiv.sum_comp s (fun z => v (s.symm z) * v (t.symm z))]
  simp only [Equiv.symm_apply_apply, mul_sum]

variable {A G C : Type*} [Fintype G] [Fintype C] {W : Walk G A B}

namespace Cells
variable [DecidableEq B] (D : Cells W C) (s : G → Equiv.Perm B)

/--
The sum over `t` of `∑ g, ∑ h, if s g i = s h j then D.mass x t g * D.mass x t h / D.wt x t
else 0`.
-/
noncomputable def matrix (x : A) (i j : B) : ℝ :=
  ∑ t, ∑ g, ∑ h, if s g i = s h j then
    D.mass x t g * D.mass x t h / D.wt x t else 0

theorem energy_eq_form (x : A) (v : B → ℝ) :
    D.energy s x v = form (D.matrix s x) v := by
  rw [D.pairs_energy]
  unfold matrix
  simp only [form_sum, form_pair]

end Cells
end PrefixMixing

end

-- HarmonicWalk.lean
section

/-!
## Harmonic rows with a fixed ambient suffix type

A prefix is represented by its coordinates. The rows live on all functions
from the suffix index type into the label type. A row is zero on repeats
and on suffixes meeting the prefix.
-/

open Finset
namespace PrefixMixing

variable {α I J A G : Type*}

/-- The postperm data in the prefix mixing construction. -/
def postperm (I : Type*) (w : Equiv.Perm α) : Equiv.Perm (I → α) where
  toFun z i := w (z i)
  invFun z i := w.symm (z i)
  left_inv z := funext fun i => w.symm_apply_apply (z i)
  right_inv z := funext fun i => w.apply_symm_apply (z i)

/-- The valid given by `Function.Injective z ∧ ∀ i j, z i ≠ x j`. -/
def valid (x : J → α) (z : I → α) : Prop :=
  Function.Injective z ∧ ∀ i j, z i ≠ x j

variable [DecidableEq I] [Fintype α]

/--
The harmonic functions of type `(∀ z, ¬ valid (X x) z → f z = 0) ∧ (∀ z i, ∑ y, f
(Function.update z i y) = 0)`.
-/
def harmonic (X : A → J → α) (x : A) (f : (I → α) → ℝ) : Prop :=
  (∀ z, ¬ valid (X x) z → f z = 0) ∧
  (∀ z i, ∑ y, f (Function.update z i y) = 0)

lemma harmonic_zero (X : A → J → α) (x : A) :
    harmonic (I := I) X x 0 := by simp [harmonic]

variable [Fintype G]

theorem harmonic_step (W : Walk G A (I → α)) (X : A → J → α) (w : G → Equiv.Perm α)
    (hp : ∀ g x j, X (W.p g x) j = w g (X x j))
    (hs : ∀ g z, W.s g z = postperm I (w g) z)
    (f : A → (I → α) → ℝ) (hf : Walk.GoodTest (harmonic X) f) :
    Walk.GoodTest (harmonic X) (W.step f) := by
  intro x
  constructor
  · intro z hv
    unfold Walk.step
    apply sum_eq_zero
    intro g _
    have hbad : ¬ valid (X (W.p g x)) (W.s g z) := by
      rw [hs]
      intro h
      apply hv
      constructor
      · intro i j hij
        exact h.1 (show w g (z i) = w g (z j) by rw [hij])
      · intro i j he
        apply h.2 i j
        rw [hp, ← he]
        rfl
    rw [(hf _).1 _ hbad, mul_zero]
  · intro z i
    unfold Walk.step
    rw [sum_comm]
    apply sum_eq_zero
    intro g _
    rw [← mul_sum]
    have hu (y : α) : W.s g (Function.update z i y) =
        Function.update (W.s g z) i (w g y) := by
      rw [hs, hs]
      funext j
      change w g ((Function.update z i y) j) =
        Function.update (fun k => w g (z k)) i (w g y) j
      by_cases h : j = i <;> simp [h]
    simp only [hu]
    rw [Equiv.sum_comp (w g) (fun a => f (W.p g x) (Function.update (W.s g z) i a)),
      (hf _).2, mul_zero]

end PrefixMixing

end

-- CenteredWalk.lean
section

/-!
# Subtracting the uniform relabelling average

For any finite group action, the uniform average is a projection. The
argument works even for fields with many orbits. The orthogonal
complement of the invariant vectors consists of mean-zero vectors, so
an estimate on all mean-zero vectors is sufficient on the tuple layer.
-/

namespace LowDegree
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {V X G : Type*}

/-- The uniform weight given by `(Fintype.card G : ℝ)⁻¹`. -/
def uniformWeight (G : Type*) [Fintype G] (_ : G) : ℝ := (Fintype.card G : ℝ)⁻¹

/-- The centered weight given by `w g - uniformWeight G g`. -/
def centeredWeight [Fintype G] (w : G → ℝ) (g : G) : ℝ :=
  w g - uniformWeight G g

theorem uniformWeight_sum [Fintype G] [Nonempty G] :
    (∑ g : G, uniformWeight G g) = 1 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [uniformWeight, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

variable [Fintype G] [Fintype X]

omit [Fintype X] in
theorem walk_sum (w : G → ℝ) (a : G → Equiv.Perm X) (f : Rows X) :
    walk w a f = ∑ g, w g • pull (a g) f := by
  ext x
  let ev : Rows X →ₗ[ℝ] ℝ :=
    { toFun := fun u => u x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change (∑ g, w g * f (a g x)) = ev (∑ g, w g • pull (a g) f)
  rw [map_sum]
  rfl

theorem pull_isometry (p : Equiv.Perm X) (f : Rows X) : ‖pull p f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp p (fun x => ‖f x‖ ^ 2)

theorem probability_contraction (w : G → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (f : Rows X) : ‖walk w a f‖ ≤ ‖f‖ := by
  rw [walk_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ g, w g * ‖f‖ := by
      apply sum_congr rfl
      intro g _
      rw [norm_smul, pull_isometry, Real.norm_of_nonneg (hw g)]
    _ ≤ ‖f‖ := by rw [← sum_mul, hone, one_mul]

theorem walk_preserves_sum (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (f : Rows X) :
    (∑ x, walk w a f x) = ∑ x, f x := by
  simp only [walk_apply]
  rw [sum_comm]
  simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, hone, one_mul]

variable [Group G]

omit [Fintype X] in
/-- Applying the uniform average and then relabelling fixes every value. -/
theorem uniform_invariant (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g * h) x = a g (a h x)) (f : Rows X) (k : G) (x : X) :
    walk (uniformWeight G) a f (a k x) = walk (uniformWeight G) a f x := by
  rw [walk_apply, walk_apply]
  apply Fintype.sum_equiv (Equiv.mulRight k)
  intro g
  change uniformWeight G g * f (a g (a k x)) = uniformWeight G (g * k) * f (a (g * k) x)
  rw [ha]
  rfl

omit [Fintype X] in
theorem uniform_absorb (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (ha : ∀ g h x, a (g * h) x = a g (a h x))
    (f : Rows X) : walk w a (walk (uniformWeight G) a f) = walk (uniformWeight G) a f := by
  ext x
  rw [walk_apply]
  simp only [uniform_invariant a ha, ← sum_mul, hone, one_mul]

theorem uniform_residual (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g * h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    (f : Rows X) : ‖f - walk (uniformWeight G) a f‖ ≤ ‖f‖ := by
  have hs : (walk (uniformWeight G) a).IsSymmetric := by
    apply walk_symmetric _ _ (Equiv.inv G) (fun _ => rfl)
    intro g x
    change a g⁻¹ (a g x) = x
    rw [← ha, inv_mul_cancel, ha1]
  have he := hs f (walk (uniformWeight G) a f)
  rw [uniform_absorb _ uniformWeight_sum a ha, real_inner_self_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, ← he]
  linarith only [sq_nonneg ‖walk (uniformWeight G) a f‖]

omit [Fintype X] in
theorem centered_eq (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (ha : ∀ g h x, a (g * h) x = a g (a h x))
    (f : Rows X) :
    walk (centeredWeight w) a f = walk w a (f - walk (uniformWeight G) a f) := by
  rw [map_sub, uniform_absorb _ hone a ha]
  ext x
  change (∑ g, (w g - uniformWeight G g) * f (a g x)) =
    (∑ g, w g * f (a g x)) - ∑ g, uniformWeight G g * f (a g x)
  simp only [sub_mul, sum_sub_distrib]

/-- Gives the unit bound for the target layer of the averaging lemma. -/
theorem centered_contraction (w : G → ℝ) (hw : ∀ g, 0 ≤ w g)
    (hone : ∑ g, w g = 1) (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g * h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    (f : Rows X) : ‖walk (centeredWeight w) a f‖ ≤ ‖f‖ := by
  rw [centered_eq _ hone a ha]
  exact (probability_contraction w hw hone a _).trans (uniform_residual a ha ha1 f)

/-- A bound on the original walk restricted to mean-zero vectors
controls the centered walk on the entire space. -/
theorem centered_of_mean_zero (w : G → ℝ)
    (hone : ∑ g, w g = 1) (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g * h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows X, (∑ x, u x) = 0 → ‖walk w a u‖ ≤ ξ * ‖u‖)
    (f : Rows X) : ‖walk (centeredWeight w) a f‖ ≤ ξ * ‖f‖ := by
  rw [centered_eq _ hone a ha]
  have h0 : (∑ x, (f - walk (uniformWeight G) a f) x) = 0 := by
    change (∑ x, (f x - walk (uniformWeight G) a f x)) = 0
    rw [sum_sub_distrib, walk_preserves_sum _ uniformWeight_sum, sub_self]
  exact (hmix _ h0).trans (mul_le_mul_of_nonneg_left (uniform_residual a ha ha1 f) hξ)

/-! ## The action of the full permutation group on tuples and fields -/

theorem onTuple_mul (D : ℕ) (g h : Equiv.Perm V) (z : Tuple V D) :
    onTuple D (g * h) z = onTuple D g (onTuple D h z) :=
  Function.Embedding.ext fun _ => rfl

theorem onTuple_one (D : ℕ) (z : Tuple V D) :
    onTuple D (1 : Equiv.Perm V) z = z :=
  Function.Embedding.ext fun _ => rfl

theorem onEntry_mul (i s : ℕ) (g h : Equiv.Perm V) (z : Entry V i s) :
    onEntry i s (g * h) z = onEntry i s g (onEntry i s h z) := by
  apply Prod.ext
  · apply Subtype.ext
    change z.1.val.map (g * h).toEmbedding =
      (z.1.val.map h.toEmbedding).map g.toEmbedding
    rw [map_map]
    rfl
  · exact Prod.ext (onTuple_mul s g h _) (onTuple_mul s g h _)

theorem onEntry_one (i s : ℕ) (z : Entry V i s) :
    onEntry i s (1 : Equiv.Perm V) z = z := by
  apply Prod.ext
  · apply Subtype.ext
    change z.1.val.map (1 : Equiv.Perm V).toEmbedding = z.1.val
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨y, hy, h⟩
      exact (show y = x from h) ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  · exact Prod.ext (onTuple_one s _) (onTuple_one s _)

variable [Fintype V] [DecidableEq V]

theorem centered_field_contraction (i s : ℕ)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (f : Rows (Entry V i s)) :
    ‖walk (centeredWeight w) (onEntry i s) f‖ ≤ ‖f‖ :=
  centered_contraction w hw hone _ (onEntry_mul i s) (onEntry_one i s) f

theorem centered_tuple_contraction (D : ℕ)
    (w : Equiv.Perm V → ℝ) (hone : ∑ g, w g = 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖) (f : Rows (Tuple V D)) :
    ‖walk (centeredWeight w) (onTuple D) f‖ ≤ ξ * ‖f‖ :=
  centered_of_mean_zero w hone _ (onTuple_mul D) (onTuple_one D) hξ hmix f

/-- LowDegree.field_layer_bound for a symmetric probability law.
This version uses the original mean-zero hypothesis on ordered tuples. -/
theorem probability_layer_bound {t s D i m : ℕ}
    (hd : t + 2 * s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hB : ∀ x, walk (centeredWeight w) (onEntry i s) (B x) =
      B (walk (centeredWeight w) (onEntry m s) x))
    (hL : ∀ x, walk (centeredWeight w) (onEntry t s) (L x) =
      L (walk (centeredWeight w) (onEntry m s) x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (havg : ∀ x, ‖B x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖B x‖ ≤ β * ‖x‖)
    (f : Rows (Entry V m s)) :
    ‖walk (centeredWeight w) (onEntry i s) (B f)‖ ≤ max ξ β * ‖f‖ := by
  have hw' (g : Equiv.Perm V) : centeredWeight w g⁻¹ = centeredWeight w g := by
    simp only [centeredWeight, uniformWeight, hinv]
  exact field_layer_bound hd hn (centeredWeight w) id (Equiv.inv _) hw'
    (fun g x => g.symm_apply_apply x) B L hB hL hξ
    (centered_tuple_contraction D w hone hξ hmix)
    (centered_field_contraction i s w hw hone) havg hhigh f

end
end LowDegree

end

-- LayerNorm.lean
section

/-!
# Counting and probability norms on layers of matrix fields

Rows uses counting measure on all triples (set, tuple, tuple).
DeletionStep.energy averages over the set coordinate. Their conversion
factor depends only on the number of sets in the layer.
-/
namespace LayerNorm
open LowDegree Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i m s t : ℕ}

/-- The size of the m-layer, as a real number. -/
def count (V : Type*) [Fintype V] (m : ℕ) : ℝ :=
  ((univ : Finset V).powersetCard m).card

/-- Convert a probability-normalized average to a map on counting spaces. -/
def scale (V : Type*) [Fintype V] (m i : ℕ) : ℝ :=
  Real.sqrt (count V m / count V i)

/-- The high-degree bound for the kernel of the average down to t-sets. -/
def beta (m i t : ℕ) : ℝ :=
  Real.sqrt (max (1 - ((t + 1 : ℕ) : ℝ) / m) 0 ^ (m-i))

/-- A single matrix coordinate, extended by zero off the m-layer. -/
def field (x : Rows (Entry V m s)) (p : Tuple V s × Tuple V s) (S : Finset V) : ℝ :=
  if h : S.card = m then x (⟨S, h⟩, p) else 0

omit [Fintype V] [DecidableEq V] in
@[simp] theorem field_apply (x : Rows (Entry V m s)) (p : Tuple V s × Tuple V s)
    (S : Layer V m) : field x p S.val = x (S, p) := by
  unfold field
  rw [dite_eq_left S.property]

omit [DecidableEq V] in
theorem count_nonneg (V : Type*) [Fintype V] (m : ℕ) : 0 ≤ count V m := Nat.cast_nonneg _

omit [DecidableEq V] in
theorem count_pos (hm : m ≤ Fintype.card V) : 0 < count V m := by
  unfold count
  apply Nat.cast_pos.mpr
  rw [card_pos, powersetCard_nonempty, card_univ]
  exact hm

omit [DecidableEq V] in
theorem scale_sq (V : Type*) [Fintype V] (m i : ℕ) :
    (scale V m i) ^ 2 = count V m / count V i :=
  Real.sq_sqrt (div_nonneg (count_nonneg _ _) (count_nonneg _ _))

theorem beta_sq (m i t : ℕ) :
    (beta m i t) ^ 2 = max (1 - ((t + 1 : ℕ) : ℝ) / m) 0 ^ (m-i) :=
  Real.sq_sqrt (pow_nonneg (le_max_right _ _) _)

theorem beta_nonneg (m i t : ℕ) : 0 ≤ beta m i t := Real.sqrt_nonneg _

/-- Truncating the layer used to detect low degree at m does not change
the norm bound. Both positive parts vanish when t ≥ m > 0. -/
theorem beta_min (m i t : ℕ) : beta m i (min m t) = beta m i t := by
  by_cases hm : m = 0
  · subst m
    simp [beta]
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz (r : ℕ) (hr : m ≤ r) : max (1 - ((r + 1 : ℕ) : ℝ) / m) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (Nat.cast_le.mpr (by omega))))
  rcases le_total t m with ht | ht
  · rw [min_eq_right ht]
  · unfold beta
    rw [min_eq_left ht, hz m le_rfl, hz t ht]

omit [DecidableEq V] in
private lemma layer_sum (j : ℕ) (g : Layer V j → ℝ) (f : Finset V → ℝ)
    (h : ∀ S, g S = f S.val) :
    (∑ S, g S) = ∑ S ∈ (univ : Finset V).powersetCard j, f S := by
  refine sum_bij' (fun S _ => S.val) (fun S hS => ⟨S, (mem_powersetCard.mp hS).2⟩)
    (fun S _ => mem_powersetCard.mpr ⟨subset_univ _, S.property⟩)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun S _ => h S)

omit [DecidableEq V] in
private lemma count_mul_energy (j : ℕ) (f : Finset V → ℝ) :
    count V j * DeletionStep.energy univ j f =
      ∑ S ∈ (univ : Finset V).powersetCard j, f S ^ 2 := by
  unfold count DeletionStep.energy
  by_cases hc : ((univ : Finset V).powersetCard j).card = 0
  · rw [card_eq_zero.mp hc]
    simp
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)

omit [DecidableEq V] in
/-- The norm calculation also allows a common scalar on the output. -/
theorem norm_formula (y : Rows (Entry V i s)) (a : ℝ)
    (F : Tuple V s × Tuple V s → Finset V → ℝ)
    (h : ∀ e : Entry V i s, y e = a * F e.2 e.1.val) :
    ‖y‖ ^ 2 = count V i * (a ^ 2 * ∑ p, DeletionStep.energy univ i (F p)) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type, sum_comm]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_assoc, mul_comm _ (a ^ 2), mul_assoc, count_mul_energy, mul_sum]
  apply layer_sum
  intro S
  rw [Real.inner_apply, h]
  ring

omit [DecidableEq V] in
/-- The exact conversion between the two norms, also on empty layers. -/
theorem norm_sq (x : Rows (Entry V m s)) :
    ‖x‖ ^ 2 = count V m * ∑ p, DeletionStep.energy univ m (field x p) := by
  have h := norm_formula x 1 (field x) (by
    rintro ⟨S, p⟩
    rw [one_mul]
    exact (field_apply x p S).symm)
  simpa only [one_pow, one_mul] using h

/-- Under this choice of scale both sides involve the size of the m-layer. -/
theorem average_norm_sq (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) :
    ‖B x‖ ^ 2 = count V m *
      ∑ p, DeletionStep.energy univ i (HighDegree.average univ m (field x p)) := by
  rw [norm_formula (B x) (scale V m i)
    (fun p => HighDegree.average univ m (field x p)) (hb x)]
  rw [scale_sq, ← mul_assoc, mul_div_cancel₀ _ (count_pos (hi.trans hm)).ne']

/-- This is the unrestricted averaging hypothesis of LowDegree.field_layer_bound. -/
theorem havg (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) : ‖B x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [average_norm_sq hi hm B hb x, norm_sq x]
  apply mul_le_mul_of_nonneg_left _ (count_nonneg _ _)
  exact sum_le_sum fun p _ => HighDegree.contraction hi (by rw [card_univ]; exact hm) (field x p)

/-- Vanishing of the unscaled t-layer output is precisely the high-degree
test needed for each matrix coordinate. -/
theorem high_of_kernel (hm : m ≤ Fintype.card V) (ht : t ≤ m)
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hl : ∀ x (e : Entry V t s),
      L x e = HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) (hz : L x = 0) (p : Tuple V s × Tuple V s) :
    HighDegree.High univ m (t + 1) (field x p) := by
  apply (HighDegree.high_iff_average_zero ht (by rw [card_univ]; exact hm) (field x p)).mpr
  intro S hS
  let e : Entry V t s := (⟨S, (mem_powersetCard.mp hS).2⟩, p)
  change HighDegree.average univ m (field x e.2) e.1.val = 0
  rw [← hl x e, hz]
  rfl

/-- The squared-norm estimate on the kernel implies the precise hypothesis
hhigh in LowDegree.field_layer_bound, with d = t+1. -/
theorem hhigh (hi : i ≤ m) (hm : m ≤ Fintype.card V) (ht : t ≤ m)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (hl : ∀ x (e : Entry V t s),
      L x e = HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) (hz : L x = 0) : ‖B x‖ ≤ beta m i t * ‖x‖ := by
  have hβ := beta_nonneg m i t
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ (norm_nonneg _))).mp
  rw [average_norm_sq hi hm B hb x, mul_pow, beta_sq, norm_sq x, mul_left_comm _ (count V m)]
  apply mul_le_mul_of_nonneg_left _ (count_nonneg _ _)
  exact HighDegree.vector_contraction univ hi (by rw [card_univ]; exact hm)
    (field x) (fun p _ => high_of_kernel hm ht L hl x hz p)

end
end LayerNorm

end

-- PatternDecay.lean
section

/-!
# Averaging the harmonic estimates over overlap patterns

For each ordered sample X let A be its underlying set. The free coordinates are
counted by |wA ∖ A|. The input and output position orderings can depend on the
entire sample. We first allow any fixed number of orderings of each set. A finite
bijection then gives the statement for uniformly sampled embeddings.
-/

open Finset BoundaryDecay HarmonicFill

namespace PatternDecay

/-- The layer given by `↥((univ : Finset α).powersetCard s)`. -/
abbrev Layer (α : Type*) [Fintype α] (s : ℕ) :=
  ↥((univ : Finset α).powersetCard s)

variable {α κ Ω O : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype Ω] [Fintype O]

omit [DecidableEq α] in
lemma layer_nonempty {s : ℕ} (h : s ≤ Fintype.card α) : Nonempty (Layer α s) := by
  obtain ⟨A, hA⟩ := powersetCard_nonempty.mpr (show s ≤ (univ : Finset α).card by simpa)
  exact ⟨⟨A, hA⟩⟩

omit [DecidableEq α] in
lemma layer_card {s : ℕ} (A : Layer α s) : A.val.card = s :=
  (mem_powersetCard.mp A.property).2

lemma boundary_le {s : ℕ} (w : Equiv.Perm α) (A : Layer α s) :
    (boundary w A.val).card ≤ s :=
  (card_le_card sdiff_subset).trans (card_image_le.trans (layer_card A).le)

/-- The number of orderings is constant, so the average of the scalar weights
is unchanged by attaching one of these orderings to every set. -/
theorem ordered_weight_le (w : Equiv.Perm α) (s : ℕ)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * s ≤ Fintype.card α) :
    (∑ p : Layer α s × O, weight w p.1.val) ≤
      (Fintype.card (Layer α s × O) : ℝ) * (4 / 5) ^ s := by
  have base : (∑ A : Layer α s, weight w A.val) ≤
      (Fintype.card (Layer α s) : ℝ) * (4 / 5) ^ s := by
    have h := boundary_decay w s hfix hsize
    rw [← sum_attach _ (weight w)] at h
    simpa only [Layer, Fintype.card_coe, univ_eq_attach] using h
  rw [Fintype.sum_prod_type_right]
  change (∑ _ : O, ∑ A : Layer α s, weight w A.val) ≤ _
  rw [sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card (Layer α s) : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left base (by positivity)

/-- The slots type represented by `Fin (Fintype.card κ - k) ⊕ Fin k`. -/
abbrev Slots (κ : Type*) [Fintype κ] (k : ℕ) :=
  Fin (Fintype.card κ - k) ⊕ Fin k

omit [Fintype O] in
/-- The estimate is invariant under a reindexing of the samples into a set
and an ordering. The final norm sums are over injective tuples. -/
theorem reindexed_decay [Finite O] [Nonempty O] (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    (e : Ω ≃ Layer α (Fintype.card κ) × O) (k : Ω → ℕ)
    (hk : ∀ a, k a = (boundary w (e a).1.val).card)
    (inp out : ∀ a, Slots κ (k a) ≃ κ)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ x, f x ≠ 0 → Function.Injective x) :
    (∑ x : κ ↪ α, ((∑ a, pattern (inp a) (out a) f x) / (Fintype.card Ω : ℝ)) ^ 2) ≤
      ((4 / 5 : ℝ) ^ Fintype.card κ) ^ 2 * ∑ x : κ ↪ α, f x ^ 2 := by
  let := Fintype.ofFinite O
  have hs : Nonempty (Layer α (Fintype.card κ)) := layer_nonempty (by omega)
  have hne : (univ : Finset Ω).Nonempty := by
    obtain ⟨A⟩ := hs
    exact ⟨e.symm (A, Classical.arbitrary O), mem_univ _⟩
  have hm (a : Ω) (_ : a ∈ (univ : Finset Ω)) : 3 * k a ≤ Fintype.card α - Fintype.card κ := by
    rw [hk]
    have h := boundary_le w (e a).1
    omega
  have hw : (∑ a, (1 / 2 : ℝ) ^ k a) ≤
      ((univ : Finset Ω).card : ℝ) * (4 / 5) ^ Fintype.card κ := by
    rw [card_univ, Fintype.card_congr e]
    refine le_trans ?_ (ordered_weight_le (O := O) w _ hfix hsize)
    rw [← e.sum_comp (fun p => weight w p.1.val)]
    exact le_of_eq (sum_congr rfl (fun a _ => by rw [hk]; rfl))
  have bound := averaged_patterns_sq_le hf hz univ hne k inp out hm _ hw
  rw [card_univ] at bound
  exact restrict_sq_le f (fun x => (∑ a, pattern (inp a) (out a) f x) /
    (Fintype.card Ω : ℝ)) _ hz bound

/-! ### Ordered tuples as an underlying set with an ordering -/

omit [DecidableEq α] [DecidableEq κ] in
/-- The enumerate given by `Fintype.equivOfCardEq (by rw [Fintype.card_coe, layer_card])`. -/
noncomputable def enumerate (A : Layer α (Fintype.card κ)) : κ ≃ ↥A.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, layer_card])

/-- The ordered tuple data in the pattern decay construction. -/
noncomputable def orderedTuple (p : Layer α (Fintype.card κ) × Equiv.Perm κ) :
    κ ↪ α where
  toFun i := (enumerate p.1 (p.2 i)).val
  inj' _ _ h := p.2.injective ((enumerate p.1).injective (Subtype.ext h))

/-- The entries given by `univ.image a`. -/
def entries (a : κ ↪ α) : Finset α := univ.image a

omit [DecidableEq κ] in
lemma entries_ordered (p : Layer α (Fintype.card κ) × Equiv.Perm κ) :
    entries (orderedTuple p) = p.1.val := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact (enumerate p.1 (p.2 i)).property
  · intro ha
    let b : ↥p.1.val := ⟨a, ha⟩
    refine mem_image.mpr ⟨p.2.symm ((enumerate p.1).symm b), mem_univ _, ?_⟩
    change (enumerate p.1 (p.2 (p.2.symm ((enumerate p.1).symm b)))).val = a
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [DecidableEq κ] [DecidableEq α] in
lemma ordered_bijective :
    Function.Bijective (orderedTuple (κ := κ) (α := α)) := by
  classical
  constructor
  · rintro ⟨A, σ⟩ ⟨B, τ⟩ he
    have he' := congrArg entries he
    rw [entries_ordered, entries_ordered] at he'
    have hAB : A = B := Subtype.ext he'
    subst B
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      apply (enumerate A).injective
      exact Subtype.ext (congrArg (fun a : κ ↪ α => a i) he)
    rw [hστ]
  · intro a
    let A : Layer α (Fintype.card κ) := ⟨entries a, mem_powersetCard.mpr
      ⟨subset_univ _, (card_image_of_injective _ a.injective).trans card_univ⟩⟩
    let r : κ → ↥A.val := fun i => ⟨a i, mem_image_of_mem a (mem_univ i)⟩
    let t := (enumerate A).symm ∘ r
    have ht : Function.Injective t := by
      intro i j he
      exact a.injective (congrArg Subtype.val ((enumerate A).symm.injective he))
    let σ : Equiv.Perm κ := Equiv.ofBijective t ht.bijective_of_finite
    refine ⟨(A, σ), ?_⟩
    apply Function.Embedding.ext
    intro i
    change (enumerate A ((enumerate A).symm (r i))).val = a i
    rw [Equiv.apply_symm_apply]

/-- The tuple equiv given by `(Equiv.ofBijective orderedTuple ordered_bijective).symm`. -/
noncomputable def tupleEquiv :
    (κ ↪ α) ≃ Layer α (Fintype.card κ) × Equiv.Perm κ :=
  (Equiv.ofBijective orderedTuple ordered_bijective).symm

omit [DecidableEq κ] in
lemma tupleEquiv_entries (a : κ ↪ α) :
    entries a = (tupleEquiv a).1.val := by
  have h : orderedTuple (tupleEquiv a) = a := tupleEquiv.symm_apply_apply a
  exact (congrArg entries h).symm.trans (entries_ordered _)

/-- The squared Euclidean norm of the uniform average over actual ordered
injective samples X is at most (4/5)^(2s) times the squared input norm.
For each X, the two position orderings may be chosen arbitrarily, as long as
the number of free entries is |wX ∖ X|. -/
theorem embedding_decay (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    (inp out : ∀ X : κ ↪ α, Slots κ (boundary w (entries X)).card ≃ κ)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ x, f x ≠ 0 → Function.Injective x) :
    (∑ x : κ ↪ α, ((∑ X, pattern (inp X) (out X) f x) /
      (Fintype.card (κ ↪ α) : ℝ)) ^ 2) ≤
      ((4 / 5 : ℝ) ^ Fintype.card κ) ^ 2 * ∑ x : κ ↪ α, f x ^ 2 := by
  refine reindexed_decay w hfix hsize tupleEquiv
    (fun X => (boundary w (entries X)).card) ?_ inp out hf hz
  intro X
  rw [tupleEquiv_entries]

/-! ### Choosing the two orderings from the overlap -/

omit [Fintype α] [DecidableEq κ] in
private theorem order_prefix (X : κ ↪ α) {k : ℕ} (hk : k ≤ Fintype.card κ)
    {D : Finset α} (hD : D ⊆ entries X)
    (e : Fin (Fintype.card κ - k) ≃ ↥D) :
    ∃ p : Slots κ k ≃ κ, ∀ j, X (p (.inl j)) = (e j).val := by
  classical
  have ex (j : Fin (Fintype.card κ - k)) : ∃ i, X i = (e j).val := by
    obtain ⟨i, _, he⟩ := mem_image.mp (hD (e j).property)
    exact ⟨i, he⟩
  choose a ha using ex
  have ia : Function.Injective a := by
    intro i j he
    exact e.injective (Subtype.ext ((ha i).symm.trans ((congrArg X he).trans (ha j))))
  let C := (univ.image a)ᶜ
  have hc : C.card = k := by
    unfold C
    rw [card_compl, card_image_of_injective _ ia, card_univ, Fintype.card_fin]
    omega
  let b : Fin k ≃ ↥C := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hc])
  let p : Slots κ k → κ := Sum.elim a (fun j => (b j).val)
  have hne (i : Fin (Fintype.card κ - k)) (j : Fin k) : a i ≠ (b j).val := by
    intro h
    exact mem_compl.mp (b j).property (mem_image.mpr ⟨i, mem_univ _, h⟩)
  have hp : Function.Bijective p := by
    apply (Fintype.bijective_iff_injective_and_card p).mpr
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (ia h)
      · exact False.elim (hne i j h)
      · exact False.elim (hne j i h.symm)
      · exact congrArg Sum.inr (b.injective (Subtype.ext h))
    · simp only [Slots, Fintype.card_sum, Fintype.card_fin]
      omega
  exact ⟨Equiv.ofBijective p hp, ha⟩

omit [Fintype α] [DecidableEq κ] in
/-- For X, order the shared labels first, in the same order in X and wX.
The remaining output labels all lie outside X. -/
theorem overlap_orderings (w : Equiv.Perm α) (X : κ ↪ α) :
    ∃ inp out : Slots κ (boundary w (entries X)).card ≃ κ,
      (∀ j, X (inp (.inl j)) = w (X (out (.inl j)))) ∧
      (∀ j, w (X (out (.inr j))) ∉ entries X) := by
  classical
  let Z : κ ↪ α := X.trans w.toEmbedding
  let D := entries Z ∩ entries X
  let k := (boundary w (entries X)).card
  have him : entries Z = (entries X).image w := by
    unfold entries
    rw [image_image]
    rfl
  have hc : k + D.card = Fintype.card κ := by
    unfold k boundary D
    rw [← him, card_sdiff_add_card_inter, entries, card_image_of_injective _ Z.injective, card_univ]
  have hk : k ≤ Fintype.card κ := by omega
  let e : Fin (Fintype.card κ - k) ≃ ↥D := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]; omega)
  obtain ⟨inp, hi⟩ := order_prefix X hk inter_subset_right e
  obtain ⟨out, ho⟩ := order_prefix Z hk inter_subset_left e
  refine ⟨inp, out, fun j => (hi j).trans (ho j).symm,?_⟩
  intro j hj
  have hm : Z (out (.inr j)) ∈ D :=
    mem_inter.mpr ⟨mem_image_of_mem Z (mem_univ _), hj⟩
  obtain ⟨i, he⟩ := e.surjective ⟨_, hm⟩
  have h : Z (out (.inl i)) = Z (out (.inr j)) := (ho i).trans (congrArg Subtype.val he)
  exact Sum.inl_ne_inr (out.injective (Z.injective h))

end PatternDecay

end

-- Conjugation.lean
section

/-!
# Averaging uniform conjugates on harmonic functions

After specifying the image of the input tuple, the still unknown output
positions are filled by a uniform ordered sample on the complement. We
prove both uniformity assertions by bijections of finite fibers.
-/

open Finset PatternDecay BoundaryDecay HarmonicFill

namespace Conjugation

/-- Any two fibers can be matched by a permutation of the sample space. -/
def Balanced {A B : Type*} (p : A → B) : Prop :=
  ∀ b c, ∃ e : Equiv.Perm A, ∀ a, p a = b ↔ p (e a) = c

theorem sum_balanced {A B : Type*} [Fintype A] [Fintype B] {p : A → B}
    (hp : Balanced p) (f : B → ℝ) :
    (∑ a, f (p a)) = (Fintype.card A : ℝ) * ((∑ b, f b) / (Fintype.card B : ℝ)) := by
  classical
  cases isEmpty_or_nonempty A with
  | inl h => simp
  | inr h =>
    let b₀ := p (Classical.arbitrary A)
    let c := Fintype.card {a // p a = b₀}
    have card (b : B) : Fintype.card {a // p a = b} = c := by
      obtain ⟨e, he⟩ := hp b b₀
      exact Fintype.card_congr (e.subtypeEquiv he)
    have eq (g : B → ℝ) : (∑ a, g (p a)) = (c : ℝ) * ∑ b, g b := by
      rw [← Fintype.sum_fiberwise' p g, mul_sum]
      apply sum_congr rfl
      intro b _
      rw [sum_const, card_univ, nsmul_eq_mul, card b]
    have count := eq (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at count
    have hb : 0 < (Fintype.card B : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty B from ⟨b₀⟩)
    rw [eq, count, mul_assoc, ← mul_div_assoc, mul_comm (Fintype.card B : ℝ),
        mul_div_cancel_right₀ _ hb.ne']

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The image tuple given by `x.trans h.toEmbedding`. -/
def imageTuple (x : κ ↪ α) (h : Equiv.Perm α) : κ ↪ α := x.trans h.toEmbedding

omit [DecidableEq α] [DecidableEq κ] [Fintype α] [Fintype κ] in
theorem image_balanced [Finite α] [Finite κ] (x : κ ↪ α) : Balanced (imageTuple x) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite κ
  intro X Y
  obtain ⟨p, hp⟩ := ExtendTuples.extend X Y
  let e : Equiv.Perm (Equiv.Perm α) :=
    { toFun := fun h => h.trans p
      invFun := fun h => h.trans p.symm
      left_inv := by intro h; ext; simp
      right_inv := by intro h; ext; simp }
  refine ⟨e, fun h => ?_⟩
  constructor
  · intro he
    apply Function.Embedding.ext
    intro i
    change p (imageTuple x h i) = Y i
    rw [he, hp]
  · intro he
    apply Function.Embedding.ext
    intro i
    apply p.injective
    rw [hp]
    exact congrArg (fun z : κ ↪ α => z i) he

/-- The fiber given by `{h : Equiv.Perm α // imageTuple x h = X}`. -/
abbrev Fiber (x X : κ ↪ α) := {h : Equiv.Perm α // imageTuple x h = X}

omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
lemma fiber_apply {x X : κ ↪ α} (h : Fiber x X) (i : κ) : h.val (x i) = X i :=
  congrArg (fun y : κ ↪ α => y i) h.property

/-- If p fixes the input tuple, h ↦ h ∘ p⁻¹ preserves the constraint hx = X. -/
def rightChange (x X : κ ↪ α) (p : Equiv.Perm α) (hp : ∀ i, p (x i) = x i) :
    Equiv.Perm (Fiber x X) where
  toFun h := ⟨p.symm.trans h.val, by
    apply Function.Embedding.ext
    intro i
    change h.val (p.symm (x i)) = X i
    rw [show p.symm (x i) = x i from p.symm_apply_eq.mpr (hp i).symm, fiber_apply]⟩
  invFun h := ⟨p.trans h.val, by
    apply Function.Embedding.ext
    intro i
    change h.val (p (x i)) = X i
    rw [hp, fiber_apply]⟩
  left_inv h := by apply Subtype.ext; ext; simp
  right_inv h := by apply Subtype.ext; ext; simp

section Free

variable {ι : Type*}

/-- Take inverse images of distinct labels outside X. Their inverse images
must lie outside the original tuple x. -/
def free (x X : κ ↪ α) (u : ι ↪ α) (hu : ∀ i, u i ∉ entries X) (h : Fiber x X) :
    ι ↪ ↥(entries x)ᶜ where
  toFun i := ⟨h.val.symm (u i), by
    apply mem_compl.mpr
    intro hm
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    apply hu i
    refine mem_image.mpr ⟨j, mem_univ _,?_⟩
    rw [← fiber_apply h j, hj, Equiv.apply_symm_apply]⟩
  inj' i j he := u.injective (h.val.symm.injective (congrArg Subtype.val he))

omit [DecidableEq κ] in
theorem free_balanced [Finite ι] (x X : κ ↪ α) (u : ι ↪ α)
    (hu : ∀ i, u i ∉ entries X) : Balanced (free x X u hu) := by
  let := Fintype.ofFinite ι
  intro y z
  obtain ⟨p, hfix, hp⟩ := ExtendTuples.extend_away (entries x) y z
  let e := rightChange x X p (fun i => hfix _ (mem_image_of_mem x (mem_univ i)))
  refine ⟨e, fun h => ?_⟩
  have he (i : ι) : (free x X u hu (e h) i).val = p (free x X u hu h i).val := rfl
  constructor
  · intro eq
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rw [he, eq, hp]
  · intro eq
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    apply p.injective
    rw [← he, eq, hp]

end Free

/-- The conjugate given by `fun i => h.symm (w (h (x i)))`. -/
def conjugate (w h : Equiv.Perm α) (x : κ ↪ α) : κ → α :=
  fun i => h.symm (w (h (x i)))

section Conditional
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

omit [DecidableEq κ] [DecidableEq J] in
/-- On the fiber hx = X the positions with images already in X are forced.
The other positions have the uniform distribution over injective fillings. -/
theorem fiber_sum (w : Equiv.Perm α) (x X : κ ↪ α) (inp out : J ⊕ ι ≃ κ)
    (hfixed : ∀ j, X (inp (.inl j)) = w (X (out (.inl j))))
    (hfree : ∀ i, w (X (out (.inr i))) ∉ entries X)
    {f : (κ → α) → ℝ} (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ h : Fiber x X, f (conjugate w h.val x)) =
      (Fintype.card (Fiber x X) : ℝ) * pattern inp out f x := by
  let u : ι ↪ α := ⟨fun i => w (X (out (.inr i))), fun _ _ h =>
    Sum.inr.inj (out.injective (X.injective (w.injective h)))⟩
  have hu : ∀ i, u i ∉ entries X := hfree
  let F (z : ι ↪ ↥(entries x)ᶜ) :=
    row out f (splitTuple inp α x).1 (fun i => (z i).val)
  rw [pattern_eq_average hz inp out x x.injective]
  refine Eq.trans ?_ (sum_balanced (free_balanced x X u hu) F)
  apply sum_congr rfl
  intro h _
  apply congrArg f
  apply (splitTuple out α).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    change h.val.symm (w (h.val (x (out (.inl j))))) = x (inp (.inl j))
    rw [fiber_apply, ← hfixed, ← fiber_apply h (inp (.inl j)), Equiv.symm_apply_apply]
  · funext i
    change h.val.symm (w (h.val (x (out (.inr i))))) =
      h.val.symm (w (X (out (.inr i))))
    rw [fiber_apply]

end Conditional

/--
The conjugate mean given by `(∑ h : Equiv.Perm α, f (conjugate w h x)) / (Fintype.card
(Equiv.Perm α) : ℝ)`.
-/
noncomputable def conjugateMean (w : Equiv.Perm α) (f : (κ → α) → ℝ) (x : κ ↪ α) : ℝ :=
  (∑ h : Equiv.Perm α, f (conjugate w h x)) / (Fintype.card (Equiv.Perm α) : ℝ)

omit [DecidableEq κ] in
/-- The average over conjugates agrees entry by entry with the average of
the conditional pattern operators over uniformly sampled ordered tuples. -/
theorem mean_eq (w : Equiv.Perm α) (x : κ ↪ α)
    (inp out : ∀ X : κ ↪ α, Slots κ (boundary w (entries X)).card ≃ κ)
    (hord : ∀ X, (∀ j, X (inp X (.inl j)) = w (X (out X (.inl j)))) ∧
      (∀ j, w (X (out X (.inr j))) ∉ entries X))
    {f : (κ → α) → ℝ} (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    conjugateMean w f x =
    (∑ X, pattern (inp X) (out X) f x) / (Fintype.card (κ ↪ α) : ℝ) := by
  let G (X : κ ↪ α) := pattern (inp X) (out X) f x
  have hs : (∑ h : Equiv.Perm α, f (conjugate w h x)) = ∑ h, G (imageTuple x h) := by
    rw [← Fintype.sum_fiberwise (imageTuple x) (fun h => f (conjugate w h x)),
        ← Fintype.sum_fiberwise' (imageTuple x) G]
    apply sum_congr rfl
    intro X _
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact fiber_sum w x X (inp X) (out X) (hord X).1 (hord X).2 hz
  have hpos : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by positivity
  rw [conjugateMean, hs, sum_balanced (image_balanced x) G, mul_comm, mul_div_cancel_right₀ _ hpos]

/-- The squared Euclidean norm of the averaged conjugation operator on
zero-extended harmonic tests is at most ((4/5)^s)^2 times the input norm squared. -/
theorem conjugation_sq_le (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ x : κ ↪ α, (conjugateMean w f x) ^ 2) ≤
      ((4 / 5 : ℝ) ^ Fintype.card κ) ^ 2 * ∑ x : κ ↪ α, f x ^ 2 := by
  choose inp out hord using (overlap_orderings (κ := κ) w)
  refine le_trans ?_ (embedding_decay w hfix hsize inp out hf hz)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [mean_eq w x inp out hord hz]

/-- Replace one entry by any label unused in all other positions. -/
def replaceEntry (x : κ ↪ α) (i : κ) (a : ↥(available x i)) : κ ↪ α where
  toFun := Function.update x i a.val
  inj' := by
    have hne (j : κ) (hji : j ≠ i) : x j ≠ a.val := fun h =>
      mem_compl.mp a.property (mem_image.mpr ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩, h⟩)
    intro j k h
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · exact hk.symm
      · simp [hk, (hne k hk).symm] at h
    · by_cases hk : k = i
      · subst k
        simp [hj, hne j hj] at h
      · apply x.injective
        simpa [hj, hk] using h

/-- Coordinate sums on the space of injective ordered tuples. -/
def TupleHarmonic (f : (κ ↪ α) → ℝ) : Prop :=
  ∀ (x : κ ↪ α) (i : κ), ∑ a : ↥(available x i), f (replaceEntry x i a) = 0

/-- The zero extend data in the conjugation construction. -/
noncomputable def zeroExtend (f : (κ ↪ α) → ℝ) (z : κ → α) : ℝ := by
  classical
  exact if h : Function.Injective z then f ⟨z, h⟩ else 0

omit [Fintype α] [DecidableEq κ] in
lemma extend_apply (f : (κ ↪ α) → ℝ) (x : κ ↪ α) : zeroExtend f x = f x := by
  simp [zeroExtend, x.injective]

/-- For the permutation matrix U of h⁻¹wh, (Uf)(x) is f evaluated at h⁻¹w⁻¹hx. -/
def conjugateInput (w h : Equiv.Perm α) (x : κ ↪ α) : κ ↪ α :=
  ((x.trans h.toEmbedding).trans w.symm.toEmbedding).trans h.symm.toEmbedding

/--
The average action given by `(∑ h : Equiv.Perm α, f (conjugateInput w h x)) / (Fintype.card
(Equiv.Perm α) : ℝ)`.
-/
noncomputable def avgAction (w : Equiv.Perm α) (f : (κ ↪ α) → ℝ) (x : κ ↪ α) : ℝ :=
  (∑ h : Equiv.Perm α, f (conjugateInput w h x)) / (Fintype.card (Equiv.Perm α) : ℝ)

end Conjugation

end

end BabaiDiameter

namespace BabaiDiameter

-- SupersetCount.lean
section

open Finset LowDegree
namespace SupersetMap

variable {V : Type*} [Fintype V] [DecidableEq V] {m i : ℕ}

/-- Removing the prescribed i-set identifies its m-set extensions with
the (m-i)-subsets of its complement. -/
theorem count_supersets (hi : i ≤ m) (A : Layer V i) :
    (((univ : Finset V).powersetCard m).filter (fun S => A.val ⊆ S)).card =
      (Fintype.card V - i).choose (m-i) := by
  have hc : ((univ : Finset V) \ A.val).card = Fintype.card V - i := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, A.property]
  rw [← hc, ← card_powersetCard]
  refine card_bij' (fun S _ => S \ A.val) (fun R _ => R ∪ A.val) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h, ha⟩ := mem_filter.mp hS
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    · rw [card_sdiff_of_subset ha, (mem_powersetCard.mp h).2, A.property]
  · intro R hR
    obtain ⟨hr, hcard⟩ := mem_powersetCard.mp hR
    have hd : Disjoint R A.val :=
      disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hr hx)).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hcard, A.property, Nat.sub_add_cancel hi]
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.mp hS).2
  · intro R hR
    have hr := (mem_powersetCard.mp hR).1
    ext x
    rw [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun hx => ⟨Or.inl hx, (mem_sdiff.mp (hr hx)).2⟩⟩

end SupersetMap

end

-- Contraction.lean
section

/-!
## From a mean square matrix estimate to the conditional mixing inequality

The prefix and suffix need not be independent. No hypothesis on the
probability of an individual prefix is needed.
-/

open Finset
namespace PrefixMixing
variable {A G C I J α : Type*} [Fintype A]

lemma exceptional {c p δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (E : A → ℝ)
    (h0 : ∀ x, 0 ≤ E x) (hE : c * ∑ x, E x ≤ p * δ ^ 2) :
    c * (∑ x, if δ ^ 2 < E x then (1 : ℝ) else 0) ≤ p := by
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  rw [mul_assoc, sum_mul]
  apply le_trans _ hE
  apply mul_le_mul_of_nonneg_left _ hc
  apply sum_le_sum
  intro x _
  split
  · rw [one_mul]; exact le_of_lt ‹_›
  · rw [zero_mul]; exact h0 x

variable [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] [Fintype G] [Fintype C]

theorem harmonic_mixing (W : Walk G A (I → α)) (D : Cells W C)
    (X : A → J → α) (w : G → Equiv.Perm α)
    (hprefix : ∀ g x j, X (W.p g x) j = w g (X x j))
    (hs : ∀ g z, W.s g z = postperm I (w g) z)
    (Z : A → (I → α) → (I → α) → ℝ)
    (c p δ lam r R : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : A, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrate : lam + δ ≤ r ^ 2)
    (hE : c * ∑ x, frobSq (D.matrix (fun g => postperm I (w g)) x - Z x) ≤ p * δ ^ 2)
    (hZ : ∀ x (v : (I → α) → ℝ), harmonic X x v → form (Z x) v ≤ lam * sq v)
    (q : ℕ) {f : A → (I → α) → ℝ} (hf : Walk.GoodTest (harmonic X) f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, sq (f x) ≤ R ^ 2)
    (μ : A → (I → α) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |(W.step ^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r ^ q * R := by
  let s := fun g => postperm I (w g)
  let E := fun x => frobSq (D.matrix s x - Z x)
  let bad := fun x => δ ^ 2 < E x
  let _ : DecidablePred bad := fun x => inferInstanceAs (Decidable (δ ^ 2 < E x))
  have h0 (x : A) : 0 ≤ E x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsmall (x : A) (hx : ¬ bad x) (v : (I → α) → ℝ) (hv : harmonic X x v) :
      ∑ t, D.wt x t * sq (D.action s x v t) ≤ r ^ 2 * sq v := by
    change D.energy s x v ≤ _
    rw [D.energy_eq_form]
    have hb := form_bound (D.matrix s x - Z x) v δ hδ.le (le_of_not_gt hx)
    rw [form_sub] at hb
    have h := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ sq v from sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hb, h, hZ x v hv]
  have hwalk := W.mean_test_bound bad (harmonic X) (harmonic_zero X)
    (harmonic_step W X w hprefix hs) D.wt D.Y (D.action s) D.wt_nonneg D.wt_one
    (D.pairing s hs) r R hr hR hsmall q hf hf1 hf2 μ hμ hprob c hc hc1
  apply hwalk.trans
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (exceptional hc hδ E h0 hE) (Nat.cast_nonneg q))) le_rfl

end PrefixMixing

end

-- Mixture.lean
section

open Finset Conjugation BoundaryDecay HarmonicFill

namespace Mixture

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]

/-- Cauchy--Schwarz turns the squared-norm estimate for each conjugacy
class into a correlation bound. Only the classes of positive mass matter. -/
theorem bound (w : Ω → Equiv.Perm α) (b : Ω → ℝ) (hb : ∀ j, 0 ≤ b j)
    (ht : ∑ j, b j ≤ 1)
    (hfix : ∀ j, b j ≠ 0 → 2 * (fixed (w j)).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ j, b j * (∑ z : κ ↪ α, f z * conjugateMean (w j) f z)) ≤
      (4 / 5 : ℝ) ^ Fintype.card κ * ∑ z : κ ↪ α, f z ^ 2 := by
  let E := ∑ z : κ ↪ α, f z ^ 2
  let a := (4 / 5 : ℝ) ^ Fintype.card κ
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have hright := mul_nonneg ha hE
  calc
    _ ≤ ∑ j, b j * (a * E) := by
      apply sum_le_sum
      intro j _
      by_cases hj : b j = 0
      · simp [hj]
      apply mul_le_mul_of_nonneg_left _ (hb j)
      have hs : (∑ z : κ ↪ α, f z * conjugateMean (w j) f z) ^ 2 ≤ (a * E) ^ 2 := by
        calc
          _ ≤ E * ∑ z : κ ↪ α, (conjugateMean (w j) f z) ^ 2 :=
            sum_mul_sq_le_sq_mul_sq univ (fun z : κ ↪ α => f z) (conjugateMean (w j) f)
          _ ≤ E * (a ^ 2 * E) :=
            mul_le_mul_of_nonneg_left (conjugation_sq_le (w j) (hfix j hj) hsize hf hz) hE
          _ = _ := by ring
      exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg hright))
    _ = (∑ j, b j) * (a * E) := (sum_mul _ _ _).symm
    _ ≤ 1 * (a * E) := mul_le_mul_of_nonneg_right ht hright
    _ = _ := one_mul _

end Mixture

end

-- Complement.lean
section

/-!
# Restricting an ambient row to the complement of its prefix

The ambient row is zero on repeated suffixes and whenever the suffix
meets the prefix. Restriction therefore preserves its coordinate sums
and the squared counting norm.
-/
namespace Complement
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}

/-- The outside given by `(univ.image x)ᶜ`. -/
def outside (x : Fin i ↪ V) : Finset V := (univ.image x)ᶜ

/-- The restrict given by `f (fun a => (z a).val)`. -/
def restrict (x : Fin i ↪ V) (f : (Fin s → V) → ℝ)
    (z : Fin s → ↥(outside x)) : ℝ := f (fun a => (z a).val)

theorem card (x : Fin i ↪ V) : Fintype.card ↥(outside x) = Fintype.card V - i := by
  rw [Fintype.card_coe, outside, card_compl, card_image_of_injective _ x.injective,
    card_univ, Fintype.card_fin]

theorem mem_outside {x : Fin i ↪ V} {a : V} :
    a ∈ outside x ↔ ∀ j, a ≠ x j := by
  simp [outside, eq_comm]

variable {x : Fin i ↪ V} {f : (Fin s → V) → ℝ}

omit [DecidableEq V] in
private theorem valid_of_ne
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f)
    {z : Fin s → V} (hz : f z ≠ 0) : PrefixMixing.valid x z := by
  by_contra h
  exact hz (hf.1 _ h)

/-- A nonzero restricted row still has distinct entries. -/
theorem support
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    ∀ z, restrict x f z ≠ 0 → Function.Injective z := by
  intro z hz a b hab
  have h := valid_of_ne hf (z := fun t => (z t).val) hz
  exact h.1 (congrArg Subtype.val hab)

/-- A coordinate sum loses only zero terms on restriction. -/
theorem harmonic
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    HarmonicFill.Harmonic (restrict x f) := by
  intro j z
  let u : Fin s → V := fun t => (z t).val
  calc
    _ = ∑ a ∈ outside x, f (Function.update u j a) := by
      refine sum_bij' (fun a _ => a.val) (fun a ha => ⟨a, ha⟩)
        (fun a _ => a.property) (fun _ _ => mem_univ _) (fun _ _ => rfl)
        (fun _ _ => rfl) ?_
      intro a _
      unfold restrict
      apply congrArg f
      funext t
      by_cases h : t = j <;> simp [h, u]
    _ = ∑ a, f (Function.update u j a) := by
      apply sum_subset (subset_univ _)
      intro a _ ha
      by_contra hne
      apply ha
      apply mem_outside.mpr
      intro k
      simpa only [Function.update_self] using (valid_of_ne hf hne).2 j k
    _ = 0 := hf.2 u j

/-- The squared norm on injections into the complement equals the
ambient squared norm, including when there are no such injections. -/
theorem sq_eq
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    (∑ z : Fin s ↪ ↥(outside x), restrict x f z ^ 2) = PrefixMixing.sq f := by
  classical
  let lift (z : Fin s ↪ ↥(outside x)) : Fin s → V := fun k => (z k).val
  let S := univ.image lift
  have hS : (∑ z ∈ S, f z ^ 2) = ∑ z : Fin s ↪ ↥(outside x), restrict x f z ^ 2 := by
    unfold S
    rw [sum_image]
    · rfl
    · intro a _ b _ h
      exact Function.Embedding.ext fun k => Subtype.ext (congrFun h k)
  rw [← hS, PrefixMixing.sq]
  apply sum_subset (subset_univ _)
  intro z _ hz
  have h0 : f z = 0 := by
    by_contra hne
    have hv := valid_of_ne hf hne
    let v : Fin s ↪ ↥(outside x) :=
      ⟨fun k => ⟨z k, mem_outside.mpr (hv.2 k)⟩,
        fun _ _ h => hv.1 (congrArg Subtype.val h)⟩
    exact hz (mem_image.mpr ⟨v, mem_univ _, rfl⟩)
  rw [h0, zero_pow (by decide : 2 ≠ 0)]

end
end Complement

end

-- SupersetMap.lean
section

/-! ## Normalized averages between layers as linear maps -/
open Finset LowDegree LayerNorm
namespace SupersetMap
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {m i s : ℕ}

/-- The numerical average used in the superset map estimate. -/
def avg (V : Type*) [Fintype V] [DecidableEq V] (m i s : ℕ) (b : ℝ) :
    Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s) where
  toFun f := WithLp.toLp 2 (fun e =>
    (b / (Fintype.card V - i).choose (m-i)) *
      ∑ P : Layer V m, if e.1.val ⊆ P.val then f (P, e.2) else 0)
  map_add' x y := by
    ext e
    simp only [PiLp.add_apply, ← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro P _
    split <;> simp
  map_smul' r x := by
    ext e
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_left_comm r]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro P _
    split <;> simp

theorem commutes {G : Type*} [Fintype G] (w : G → ℝ) (a : G → Equiv.Perm V)
    (b : ℝ) (x : Rows (Entry V m s)) :
    walk w (fun g => onEntry i s (a g)) (avg V m i s b x) =
      avg V m i s b (walk w (fun g => onEntry m s (a g)) x) :=
  supersets_intertwine w a _ (b / (Fintype.card V - i).choose (m-i)) (fun _ _ => rfl) x

theorem avg_apply (hi : i ≤ m) (b : ℝ) (x : Rows (Entry V m s)) (e : Entry V i s) :
    avg V m i s b x e = b * HighDegree.average univ m (field x e.2) e.1.val := by
  change (b / (Fintype.card V - i).choose (m-i)) *
    (∑ P : Layer V m, if e.1.val ⊆ P.val then x (P, e.2) else 0) = _
  unfold HighDegree.average
  dsimp only
  rw [count_supersets hi e.1, sum_filter, div_mul_eq_mul_div, ← mul_div_assoc]
  congr 2
  symm
  apply sum_bij (fun S hS => (⟨S, (mem_powersetCard.mp hS).2⟩ : Layer V m))
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => congrArg Subtype.val h
  · exact fun P _ => ⟨P.val, mem_powersetCard.mpr ⟨subset_univ _, P.property⟩, rfl⟩
  · intro S hS
    rw [field, dite_eq_left (mem_powersetCard.mp hS).2]

theorem unscaled (hi : i ≤ m) (x : Rows (Entry V m s)) (e : Entry V i s) :
    avg V m i s 1 x e = HighDegree.average univ m (field x e.2) e.1.val := by
  rw [avg_apply hi, one_mul]

theorem avg_smul (hi : i ≤ m) (b : ℝ) (f : Rows (Entry V m s)) :
    avg V m i s b f = b • avg V m i s 1 f := by
  ext e
  rw [avg_apply hi, PiLp.smul_apply, unscaled hi]
  rfl

/-- Equation (8) in counting norms, with the scale conversion inside the average. -/
theorem scaled_bound {D : ℕ} (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : 2 * s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V m s)) :
    ‖walk (centeredWeight w) (onEntry i s) (avg V m i s (scale V m i) f)‖ ≤
        max ξ (beta m i (D-2 * s)) * ‖f‖ := by
  let t := min m (D-2 * s)
  have ht : t ≤ m := min_le_left _ _
  have hd : t + 2 * s ≤ D := by unfold t; omega
  let B := avg V m i s (scale V m i)
  let L := avg V m t s 1
  have h1 := havg hi hm B (avg_apply hi _)
  have h2 := hhigh hi hm ht B L (avg_apply hi _) (unscaled ht)
  rw [← beta_min m i (D-2 * s)]
  exact probability_layer_bound hd hn w hw hone hinv B L
    (commutes (centeredWeight w) id _) (commutes (centeredWeight w) id _)
    hξ hmix h1 h2 f

/-- Average over sets, sum over the two matrix indices. -/
def meanSq {j : ℕ} (f : Rows (Entry V j s)) : ℝ := ‖f‖^2 / count V j

/-- Lemma 6. We use the squared Frobenius norm averaged over the sets.
Here avg ... 1 is the ordinary uniform average over actual m-set extensions,
and centeredWeight is the law of the given permutation minus the uniform law. -/
theorem lemma_six {D : ℕ} (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : 2 * s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V m s)) :
    meanSq (walk (centeredWeight w) (onEntry i s) (avg V m i s 1 f)) ≤
        (max ξ (beta m i (D-2 * s))) ^ 2 * meanSq f := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (scaled_bound hi hm hs hn w hw hone hinv hξ hmix f) 2
  rw [avg_smul hi, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    scale_sq, mul_pow, div_mul_eq_mul_div, mul_div_assoc] at h
  unfold meanSq
  rw [← mul_div_assoc, le_div_iff₀ (count_pos hm), mul_comm _ (count V m)]
  exact h

end
end SupersetMap

end

-- MatrixTransfer.lean
section

/-!
# From the set norm in Lemma 6 to the prefix norm in (M)

Order each prefix set in all possible ways. Extend a discrepancy matrix by
zero on non-injective suffixes. Both operations preserve its mean square.
-/
open Finset LowDegree LayerNorm SupersetMap PrefixMixing

namespace MatrixTransfer
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}

/-- Identify the patterned layer by its cardinality with the corresponding layer of sets. -/
def layerEquiv (V : Type*) [Fintype V] (i : ℕ) :
    PatternDecay.Layer V (Fintype.card (Fin i)) ≃ Layer V i where
  toFun S := ⟨S.val, (PatternDecay.layer_card S).trans (Fintype.card_fin i)⟩
  invFun S := ⟨S.val, mem_powersetCard.mpr ⟨subset_univ _,
    S.property.trans (Fintype.card_fin i).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decompose an injective tuple into its underlying set and the order of its entries. -/
def ord (V : Type*) [Fintype V] (i : ℕ) :
    Tuple V i ≃ Layer V i × Equiv.Perm (Fin i) :=
  PatternDecay.tupleEquiv.trans ((layerEquiv V i).prodCongr (Equiv.refl _))

/-- The layer element determined by the range of an injective tuple. -/
def index (x : Tuple V i) : Layer V i := (ord V i x).1

theorem index_val (x : Tuple V i) : (index x).val = univ.image x :=
  (PatternDecay.tupleEquiv_entries x).symm

omit [DecidableEq V] in
lemma card_layer : (Fintype.card (Layer V i) : ℝ) = count V i := by
  rw [← Fintype.card_congr (layerEquiv V i)]
  simp [PatternDecay.Layer, count]

omit [DecidableEq V] in
lemma mean_index (c : ℝ) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (f : Layer V i → ℝ) :
    c * ∑ x : Tuple V i, f (index x) = (∑ S, f S) / count V i := by
  have hc : (Fintype.card (Equiv.Perm (Fin i)) : ℝ) * c * count V i = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_congr (ord V i),
      Fintype.card_prod, Nat.cast_mul, card_layer] at hc1
    exact Eq.trans (by ring) hc1
  have hn : count V i ≠ 0 := by intro he; rw [he, mul_zero] at hc; exact zero_ne_one hc
  unfold index
  rw [Equiv.sum_comp (ord V i) (fun p => f p.1), Fintype.sum_prod_type_right]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  apply (eq_div_iff hn).mpr
  calc
    _ = ((Fintype.card (Equiv.Perm (Fin i)) : ℝ) * c * count V i) * ∑ S, f S := by ring
    _ = _ := by rw [hc, one_mul]

/-- Extend a matrix entry indexed by injective suffixes by zero on repeated entries. -/
def block (E : Rows (Entry V i s)) (S : Layer V i) (z t : Fin s → V) : ℝ :=
  if hz : Function.Injective z then
    if ht : Function.Injective t then E (S, ⟨z, hz⟩, ⟨t, ht⟩) else 0
  else 0

omit [DecidableEq V] in
lemma inj_sum (f : (Fin s → V) → ℝ) (g : Tuple V s → ℝ)
    (hi : ∀ z : Tuple V s, f z = g z)
    (hz : ∀ z, ¬ Function.Injective z → f z = 0) :
    (∑ z, f z) = ∑ z, g z := by
  classical
  let u := fun z : Tuple V s => (z : Fin s → V)
  have he : (∑ z ∈ univ.image u, f z) = ∑ z, g z := by
    rw [sum_image]
    · exact sum_congr rfl fun z _ => hi z
    · exact fun _ _ _ _ h => Function.Embedding.ext (congrFun h)
  rw [← he]
  symm
  apply sum_subset (subset_univ _)
  intro z _ hn
  exact hz z (fun h => hn (mem_image.mpr ⟨⟨z, h⟩, mem_univ _, rfl⟩))

lemma block_norm (E : Rows (Entry V i s)) :
    (∑ S, frobSq (block E S)) = ‖E‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro S _
  rw [Fintype.sum_prod_type]
  unfold frobSq
  apply inj_sum
  · intro z
    apply inj_sum
    · intro t
      simp [block, z.injective, t.injective, pow_two]
    · intro t ht
      simp [block, ht]
  · intro z hz
    simp [block, hz]

theorem mean_block (E : Rows (Entry V i s)) (c : ℝ)
    (hc1 : (∑ _x : Tuple V i, c) = 1) :
    c * ∑ x : Tuple V i, frobSq (block E (index x)) = meanSq E := by
  rw [mean_index c hc1 (fun S => frobSq (block E S)), block_norm]
  rfl

/-- The relabel given by `walk σ (onEntry i s) (avg V m i s 1 M)`. -/
def relabel (i : ℕ) (σ : Equiv.Perm V → ℝ) (M : Rows (Entry V m s)) :=
  walk σ (onEntry i s) (avg V m i s 1 M)

theorem centered_entry (σ : Equiv.Perm V → ℝ) (M : Rows (Entry V m s)) (e : Entry V i s) :
    relabel i (centeredWeight σ) M e =
      relabel i σ M e - relabel i (uniformWeight _) M e := by
  simp only [relabel, walk_apply, centeredWeight, sub_mul, sum_sub_distrib]

/-- The prefix row given by `x`. -/
def prefixRow (x : Tuple V i) : Fin i → V := x

omit [DecidableEq V] in
/-- Only the block on injective suffixes enters the harmonic quadratic form. -/
theorem form_congr (x : Tuple V i) (v : (Fin s → V) → ℝ) (hv : harmonic prefixRow x v)
    (M N : (Fin s → V) → (Fin s → V) → ℝ)
    (h : ∀ z t : Tuple V s, M z t = N z t) : form M v = form N v := by
  classical
  unfold form
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro t _
  by_cases hz : Function.Injective z
  · by_cases ht : Function.Injective t
    · rw [show M z t = N z t from h ⟨z, hz⟩ ⟨t, ht⟩]
    · simp [hv.1 t (fun h => ht h.1)]
  · simp [hv.1 z (fun h => hz h.1)]

variable {G C : Type*} [Fintype G] [Fintype C]

/-- Apply Lemma 6 directly to the discrepancy in the conditional mixing bound. -/
theorem field_mixing (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2 * s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m s))
    (W : Walk G (Tuple V i) (Fin s → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin s) (w g) z)
    (hmat : ∀ x (z t : Tuple V s), J.matrix (fun g => postperm (Fin s) (w g)) x z t =
        relabel i σ M (index x, z, t))
    (c p δ lam r R : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrate : lam + δ ≤ r ^ 2)
    (hnum : (max ξ (beta m i (D-2 * s))) ^ 2 * meanSq M ≤ p * δ ^ 2)
    (hZ : ∀ x : Tuple V i, ∀ v : (Fin s → V) → ℝ, harmonic prefixRow x v →
      form (block (relabel i (uniformWeight _) M) (index x)) v ≤ lam * PrefixMixing.sq v)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, PrefixMixing.sq (f x) ≤ R ^ 2)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |(W.step ^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r ^ q * R := by
  let R₁ := J.matrix (fun g => postperm (Fin s) (w g))
  let E := relabel i (centeredWeight σ) M
  let Z := fun x : Tuple V i => R₁ x - block E (index x)
  refine harmonic_mixing W J prefixRow w hpref hsuf Z c p δ lam r R hc hc1 hδ hr hR hrate
    ?_ ?_ q hf hf1 hf2 μ hμ hprob
  · change c * ∑ x, frobSq (R₁ x - (R₁ x - block E (index x))) ≤ _
    simp only [sub_sub_cancel]
    rw [mean_block E c hc1]
    exact (lemma_six hi hm hs hn σ hσ hone hinv hξ hmix M).trans hnum
  · intro x v hv
    apply le_trans _ (hZ x v hv)
    apply le_of_eq
    apply form_congr x v hv
    intro z t
    simp only [Z, R₁, Pi.sub_apply, hmat, block, z.injective, t.injective,↓reduceDIte,
      E, centered_entry]
    exact sub_sub_cancel (relabel i σ M (index x, z, t)) (relabel i (uniformWeight _) M (index x,
      z, t))

end
end MatrixTransfer

end

-- ConditionalMixing.lean
section

/-!
# Conditional contraction from the two finite counting identities

The data left to the application are the law on the original D positions,
the cell matrix identity, the quotient expansion of the invariant part,
and scalar bounds. No contraction or exceptional-family estimate is assumed.
-/

open Finset LowDegree LayerNorm SupersetMap PrefixMixing MatrixTransfer
open BoundaryDecay Conjugation

namespace ConditionalMixing
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}
variable {G C Ω : Type*} [Fintype G] [Fintype C] [Fintype Ω]

/-- A mixture on the complement of each prefix. The identity term is kept
separate. The remaining elements need the fixed point bound only when
their mass is nonzero. -/
structure Quotients (Ω : Type*) [Fintype Ω] (Z : Rows (Entry V i s)) (a : ℝ) where
  /-- The diagonal component of `Quotients`, of type `Tuple V i → ℝ`. -/
  diag : Tuple V i → ℝ
  diagonal : ∀ x, diag x ≤ a
  /--
  The permutation component of `Quotients`, of type `∀ x : Tuple V i, Ω → Equiv.Perm
  ↥(Complement.outside x)`.
  -/
  perm : ∀ x : Tuple V i, Ω → Equiv.Perm ↥(Complement.outside x)
  /-- The mass component of `Quotients`, of type `Tuple V i → Ω → ℝ`. -/
  mass : Tuple V i → Ω → ℝ
  nonneg : ∀ x j, 0 ≤ mass x j
  total : ∀ x, ∑ j, mass x j ≤ 1
  few : ∀ x j, mass x j ≠ 0 → 2 * (fixed (perm x j)).card ≤ Fintype.card V - i
  expansion : ∀ x : Tuple V i, ∀ v : (Fin s → V) → ℝ, harmonic prefixRow x v →
    form (block Z (index x)) v = diag x * PrefixMixing.sq v +
      ∑ j, mass x j * ∑ z : Fin s ↪ ↥(Complement.outside x),
        Complement.restrict x v z * conjugateMean (perm x j) (Complement.restrict x v) z

theorem invariant_bound {a : ℝ} {Z : Rows (Entry V i s)}
    (Q : Quotients Ω Z a) (hsize : 100 * s ≤ Fintype.card V - i)
    (x : Tuple V i) (v : (Fin s → V) → ℝ) (hv : harmonic prefixRow x v) :
    form (block Z (index x)) v ≤ (a + (4 / 5 : ℝ) ^ s) * PrefixMixing.sq v := by
  have hb := Mixture.bound (Q.perm x) (Q.mass x) (Q.nonneg x) (Q.total x)
    (fun j hj => by rw [Complement.card]; exact Q.few x j hj)
    (by rw [Fintype.card_fin, Complement.card]; exact hsize)
    (Complement.harmonic hv) (Complement.support hv)
  rw [Fintype.card_fin, Complement.sq_eq hv] at hb
  rw [Q.expansion x v hv, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Q.diagonal x)
    (sum_nonneg fun _ _ => sq_nonneg _)) hb

omit [DecidableEq V] in
theorem bounded_sq {f : (Fin s → V) → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    PrefixMixing.sq f ≤ (Fintype.card V : ℝ) ^ s := by
  calc
    _ ≤ ∑ _z : Fin s → V, (1 : ℝ) := by
      apply sum_le_sum
      intro z _
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
    _ = _ := by simp

omit [DecidableEq V] in
/-- A stochastic matrix field has mean squared Frobenius norm at most n^s. -/
theorem stochastic_sq (M : Rows (Entry V m s))
    (hm : m ≤ Fintype.card V)
    (hpos : ∀ S z t, 0 ≤ M (S, z, t)) (hrow : ∀ S z, ∑ t, M (S, z, t) = 1) :
    meanSq M ≤ (Fintype.card V : ℝ) ^ s := by
  have hb (S : Layer V m) (z : Tuple V s) : ∑ t, (M (S, z, t)) ^ 2 ≤ 1 := by
    rw [← hrow S z]
    apply sum_le_sum
    intro t ht
    rw [pow_two]
    apply mul_le_of_le_one_right (hpos S z t)
    exact (single_le_sum (f := fun a => M (S, z, a)) (fun a _ => hpos S z a) ht).trans_eq
      (hrow S z)
  have hcount : (Fintype.card (Tuple V s) : ℝ) ≤ (Fintype.card V : ℝ) ^ s := by
    have le := Fintype.card_le_of_injective (fun z : Tuple V s => (z : Fin s → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rw [Fintype.card_fun, Fintype.card_fin] at le
    exact_mod_cast le
  unfold meanSq
  rw [div_le_iff₀ (count_pos hm), ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _S : Layer V m, ∑ _z : Tuple V s, (1 : ℝ) := by
      apply sum_le_sum
      intro S _
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro z _
      simpa only [Real.inner_apply, pow_two] using hb S z
    _ = (Fintype.card (Tuple V s) : ℝ) * count V m := by
      rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, card_layer, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (count_nonneg _ _)

/-- The mean test estimate (M) with the error from Lemma 6 and the rate from Lemma 8. -/
theorem mean_test (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2 * s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m s))
    (W : Walk G (Tuple V i) (Fin s → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin s) (w g) z)
    (hmat : ∀ x (z t : Tuple V s), J.matrix (fun g => postperm (Fin s) (w g)) x z t =
        relabel i σ M (index x, z, t))
    (c p δ a r : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hrate : a + (4 / 5 : ℝ) ^ s + δ ≤ r ^ 2)
    (hnum : (max ξ (beta m i (D-2 * s))) ^ 2 * (Fintype.card V : ℝ) ^ s ≤ p * δ ^ 2)
    (hpos : ∀ S z t, 0 ≤ M (S, z, t)) (hrow : ∀ S z, ∑ t, M (S, z, t) = 1)
    (Q : Quotients Ω (relabel i (uniformWeight _) M) a)
    (hsize : 100 * s ≤ Fintype.card V - i)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |(W.step ^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r ^ q * Real.sqrt ((Fintype.card V : ℝ) ^ s)
        := by
  apply field_mixing hi hm hs hn σ hσ hone hinv hξ hmix M W J w hpref hsuf hmat
    c p δ (a + (4 / 5 : ℝ) ^ s) r _ hc hc1 hδ hr (Real.sqrt_nonneg _) hrate
    _ (invariant_bound Q hsize) q hf hf1 _ μ hμ hprob
  · exact (mul_le_mul_of_nonneg_left (stochastic_sq M hm hpos hrow) (sq_nonneg _)).trans hnum
  · intro x
    rw [Real.sq_sqrt (by positivity)]
    exact bounded_sq (hf1 x)

end
end ConditionalMixing

end

-- CentralizerGraph.lean
section

/-!
# The graph argument in Lemma 14

A loopless directed graph with at most b edges entering or leaving any
vertex and more than 4 m b edges has a set of m vertices with at least m
and at most m b out-neighbours outside the set. We do not need regularity.
-/

namespace CentralizerGraph
open Finset

variable {V : Type*} [DecidableEq V] {b m : ℕ}

/-- The filtered set `E.filter fun e => e.1 = v` used by `CentralizerGraph`. -/
def leaving (E : Finset (V × V)) (v : V) := E.filter fun e => e.1 = v
/-- The filtered set `E.filter fun e => e.2 = v` used by `CentralizerGraph`. -/
def entering (E : Finset (V × V)) (v : V) := E.filter fun e => e.2 = v

/-- All external out-neighbours, including the chosen heads. -/
def outside (E : Finset (V × V)) (A : Finset V) :=
  ((A.biUnion (leaving E)).image Prod.snd) \ A

end CentralizerGraph

end

-- RotationBound.lean
section

/-!
# A dimension bound from almost commutation

The input is a family of real square matrices, given by their entries, orthonormal
for the Frobenius inner product. The cross term in the squared commutators is
a scalar product of a four-index array with a rearrangement of itself.
All norms below are expanded as finite sums of squares.
-/

open Finset
namespace RotationBound

variable {d k : ℕ}
/-- The family type represented by `Fin k → Fin d → Fin d → ℝ`. -/
abbrev Family (k d : ℕ) := Fin k → Fin d → Fin d → ℝ

/-- The uniform condition `∀ i j, (∑ a, ∑ b, A i a b * A j a b) = if i = j then 1 else 0`. -/
def Orthonormal (A : Family k d) : Prop :=
  ∀ i j, (∑ a, ∑ b, A i a b * A j a b) = if i = j then 1 else 0

/-- The (a,c) entry of Aᵢ Aⱼᵀ. -/
def rows (A : Family k d) (i j : Fin k) (a c : Fin d) :=
  ∑ b, A i a b * A j c b

/-- The (a,c) entry of Aⱼᵀ Aᵢ. -/
def cols (A : Family k d) (i j : Fin k) (a c : Fin d) :=
  ∑ e, A j e a * A i e c

/-- The sum over `i` of `∑ j, ∑ a, ∑ c, (rows A i j a c - cols A i j a c) ^ 2`. -/
def energy (A : Family k d) :=
  ∑ i, ∑ j, ∑ a, ∑ c, (rows A i j a c - cols A i j a c) ^ 2

private def P (A : Family k d) (a c b e : Fin d) :=
  ∑ i, A i a b * A i e c

private def gram (A : Family k d) (b e : Fin d) :=
  ∑ i, ∑ a, A i a b * A i a e

end RotationBound

end

-- HarmonicSwap.lean
section

/-!
# Two cancellations for functions on tuples

The mixed difference on the positions in a finite set is a signed sum over all subsets.
The first identity reconstructs a value by summing the differences. The second
cancels the difference when a chosen entry is exchanged with its auxiliary entry.
-/

open Finset
namespace HarmonicSwap

variable {ι α : Type*} [DecidableEq ι]

/-- The sum over `R ∈ T.powerset` of `(-1 : ℝ) ^ (T.card - R.card) * F R`. -/
noncomputable def diff (T : Finset ι) (F : Finset ι → ℝ) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * F R

lemma diff_insert {i : ι} {T : Finset ι} (hi : i ∉ T) (F : Finset ι → ℝ) :
    diff (insert i T) F = diff T (fun R => F (insert i R)) - diff T F := by
  unfold diff
  rw [sum_powerset_insert hi, card_insert_of_notMem hi, sub_eq_add_neg, add_comm,
      ← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro R hR
    have hiR : i ∉ R := notMem_mono (mem_powerset.mp hR) hi
    rw [card_insert_of_notMem hiR, Nat.add_sub_add_right]
  · apply sum_congr rfl
    intro R hR
    have hRT := card_le_card (mem_powerset.mp hR)
    rw [show T.card + 1 - R.card = T.card - R.card + 1 by omega, pow_succ,
        mul_neg_one, neg_mul]

omit [DecidableEq ι] in
/-- Summing the mixed differences on the subsets of A reconstructs F A. -/
theorem sum_diff (A : Finset ι) (F : Finset ι → ℝ) :
    ∑ T ∈ A.powerset, diff T F = F A := by
  classical
  induction A using Finset.induction_on generalizing F with
  | empty => simp [diff]
  | @insert i A hi ih =>
    rw [sum_powerset_insert hi]
    have h : (∑ T ∈ A.powerset, diff (insert i T) F) =
        ∑ T ∈ A.powerset, (diff T (fun R => F (insert i R)) - diff T F) := by
      apply sum_congr rfl
      intro T hT
      exact diff_insert (notMem_mono (mem_powerset.mp hT) hi) F
    rw [h, sum_sub_distrib, ih, ih, add_sub_cancel]

/-- The mixing given by `fun i => if i ∈ R then x i else y i`. -/
def mix (x y : ι → α) (R : Finset ι) : ι → α :=
  fun i => if i ∈ R then x i else y i

/-- The tuple version of the reconstruction identity. -/
theorem sum_mixed (A : Finset ι) (f : (ι → α) → ℝ) (x y : ι → α) :
    ∑ T ∈ A.powerset, diff T (fun R => f (mix x y R)) = f (mix x y A) :=
  sum_diff A _

/-- The masked identity for any allowed set A. In the application A consists of
the positions whose entries do not occur in the auxiliary tuple. -/
theorem sum_masked [Fintype ι] (A : Finset ι) (f : (ι → α) → ℝ) (x y : ι → α) :
    (∑ T ∈ (univ : Finset ι).powerset,
      if T ⊆ A then diff T (fun R => f (mix x y R)) else 0) =
    f (mix x y A) := by
  have eq : (univ : Finset ι).powerset.filter (fun T => T ⊆ A) = A.powerset := by
    ext T
    simp
  rw [← sum_filter, eq, sum_mixed]

omit [DecidableEq ι] in
private lemma diff_congr {T : Finset ι} {F G : Finset ι → ℝ}
    (h : ∀ R ⊆ T, F R = G R) : diff T F = diff T G := by
  apply sum_congr rfl
  intro R hR
  rw [h R (mem_powerset.mp hR)]

/-- Exchanging the two entries at one active coordinate reverses the sign. -/
theorem diff_swap {T : Finset ι} {i : ι} (hi : i ∈ T)
    (f : (ι → α) → ℝ) (x y : ι → α) :
    diff T (fun R => f (mix (Function.update x i (y i)) (Function.update y i (x i)) R)) =
      -diff T (fun R => f (mix x y R)) := by
  let F := fun R => f (mix x y R)
  let G := fun R => f (mix (Function.update x i (y i)) (Function.update y i (x i)) R)
  have left : diff (T.erase i) (fun R => G (insert i R)) = diff (T.erase i) F := by
    apply diff_congr
    intro R hR
    have h : i ∉ R := notMem_mono hR (notMem_erase i T)
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp [mix, h]
    · simp [mix, hj]
  have right : diff (T.erase i) G = diff (T.erase i) (fun R => F (insert i R)) := by
    apply diff_congr
    intro R hR
    have h : i ∉ R := notMem_mono hR (notMem_erase i T)
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp [mix, h]
    · simp [mix, hj]
  change diff T G = -diff T F
  rw [← insert_erase hi, diff_insert (notMem_erase i T), diff_insert (notMem_erase i T),
    left, right, neg_sub]

/-- The swap entry given by `(p.2 i, Function.update p.2 i p.1)`. -/
def swapEntry (i : ι) (p : α × (ι → α)) : α × (ι → α) :=
  (p.2 i, Function.update p.2 i p.1)

lemma swapEntry_twice (i : ι) (p : α × (ι → α)) : swapEntry i (swapEntry i p) = p := by
  simp [swapEntry, Function.update_idem]

/-- Fix x off i. A pair consists of a possible new value at i and an auxiliary
tuple y. It is allowed if the new value avoids the fixed entries, y has distinct
entries, and the two lists on T and on all positions respectively are disjoint. -/
def Allowed (T : Finset ι) (i : ι) (x : ι → α) (p : α × (ι → α)) : Prop :=
  Function.Injective p.2 ∧
  (∀ j ∈ T, j ≠ i → p.1 ≠ x j) ∧
  (∀ j ∈ T, ∀ k, Function.update x i p.1 j ≠ p.2 k)

lemma swapEntry_allowed {T : Finset ι} {i : ι} (hi : i ∈ T)
    {x : ι → α} {p : α × (ι → α)} (hp : Allowed T i x p) :
    Allowed T i x (swapEntry i p) := by
  obtain ⟨hY, hx, hd⟩ := hp
  have ha (k : ι) : p.1 ≠ p.2 k := by simpa using hd i hi k
  have hb (j : ι) (hj : j ∈ T) (hji : j ≠ i) (k : ι) : x j ≠ p.2 k := by
    simpa [hji] using hd j hj k
  unfold Allowed swapEntry
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j k he
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · exact hki.symm
      · exact False.elim (ha k (by simpa [hki] using he))
    · by_cases hki : k = i
      · subst k
        exact False.elim (ha j (by simpa [hji] using he.symm))
      · exact hY (by simpa [hji, hki] using he)
  · intro j hj hji
    exact (hb j hj hji i).symm
  · intro j hj k
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · subst k; simpa using (ha i).symm
      · simpa [hki] using (show p.2 i ≠ p.2 k from fun he => hki (hY he.symm))
    · by_cases hki : k = i
      · subst k; simpa [hji] using (hx j hj hji).symm
      · simpa [hji, hki] using hb j hj hji k

variable [Fintype ι] [Fintype α]

/-- The filtered set `by classical exact univ.filter (Allowed T i x)` used by `HarmonicSwap`. -/
noncomputable def pairs (T : Finset ι) (i : ι) (x : ι → α) :
    Finset (α × (ι → α)) := by
  classical
  exact univ.filter (Allowed T i x)

/-- The numerator of the harmonicity assertion for the masked mixed difference.
The sum runs jointly over the free coordinate and all allowed auxiliary tuples. -/
theorem sum_swap_zero {T : Finset ι} {i : ι} (hi : i ∈ T)
    (f : (ι → α) → ℝ) (x : ι → α) :
    ∑ p ∈ pairs T i x, diff T (fun R => f (mix (Function.update x i p.1) p.2 R)) = 0 := by
  classical
  have mem (p : α × (ι → α)) : p ∈ pairs T i x ↔ Allowed T i x p := by
    simp [pairs]
  refine sum_involution (fun p _ => swapEntry i p) ?_ ?_ ?_ ?_
  · intro p _
    have h := diff_swap hi f (Function.update x i p.1) p.2
    simp only [Function.update_self, Function.update_idem] at h
    simp only [swapEntry, h, add_neg_cancel]
  · intro p hp _ he
    have h := (mem p |>.mp hp).2.2 i hi i
    rw [Function.update_self] at h
    exact h (congrArg Prod.fst he).symm
  · intro p hp
    exact (mem _).mpr (swapEntry_allowed hi ((mem _).mp hp))
  · intro p _
    exact swapEntry_twice i p

end HarmonicSwap

end

-- ClassField.lean
section

/-!
# Matrix fields from restriction classes

The class weights are joint masses of a class label and a permutation
index. Empty classes contribute zero. For a nonempty class we sum over
two samples from its conditional law, weighted by the mass of the class.
-/

namespace ClassField
open LowDegree Finset
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {m s : ℕ}

/-- The numerical field used in the class field estimate. -/
noncomputable def field (s : ℕ) (a : A → Equiv.Perm V)
    (u : Layer V m → L → A → ℝ) : Rows (Entry V m s) :=
  WithLp.toLp 2 (fun e => ∑ l, ∑ b, ∑ c,
    if onTuple s (a b) e.2.1 = onTuple s (a c) e.2.2 then
      u e.1 l b * u e.1 l c / (∑ k, u e.1 l k) else 0)

omit [Fintype V] in
theorem field_apply (s : ℕ) (a : A → Equiv.Perm V)
    (u : Layer V m → L → A → ℝ) (Q : Layer V m) (z t : Tuple V s) :
    field s a u (Q, z, t) = ∑ l, ∑ b, ∑ c,
      if onTuple s (a b) z = onTuple s (a c) t then
        u Q l b * u Q l c / (∑ k, u Q l k) else 0 := rfl

omit [Fintype V] in
theorem nonneg (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (Q : Layer V m) (z t : Tuple V s) :
    0 ≤ field s a u (Q, z, t) := by
  rw [field_apply]
  refine sum_nonneg fun l _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_
  split
  · exact div_nonneg (mul_nonneg (hu _ _ _) (hu _ _ _))
      (sum_nonneg fun _ _ => hu _ _ _)
  · exact le_rfl

/-- The probability weight of a class is recovered even when it is zero. -/
theorem class_mass (v : A → ℝ) :
    (∑ b, ∑ c, v b * v c / (∑ k, v k)) = ∑ k, v k := by
  simp only [← sum_div, ← mul_sum, ← sum_mul]
  by_cases h : (∑ k, v k) = 0
  · simp [h]
  · exact mul_div_cancel_right₀ _ h

theorem row (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (h1 : ∀ Q, ∑ l, ∑ b, u Q l b = 1)
    (Q : Layer V m) (z : Tuple V s) :
    ∑ t, field s a u (Q, z, t) = 1 := by
  have _ := hu
  simp only [field_apply]
  rw [sum_comm, ← h1 Q]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  refine Eq.trans ?_ (class_mass (u Q l))
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [Equiv.sum_comp (onTuple s (a c))
    (fun y => if onTuple s (a b) z = y then
      u Q l b * u Q l c / (∑ k, u Q l k) else 0)]
  simp

/-- Total mass of the terms b = c in the pair expansion, for uniform
weights split by a deterministic class label. This need not bound a
diagonal *matrix entry*, since unequal permutations can agree on z. -/
theorem diagonal_mass (v : L → A → ℝ)
    (hv : ∀ l b, v l b = 0 ∨ v l b = 1 / (Fintype.card A : ℝ)) :
    (∑ l, ∑ b, v l b * v l b / (∑ k, v l k)) =
      ((univ.filter (fun l => (∑ k, v l k) ≠ 0)).card : ℝ) / Fintype.card A := by
  classical
  let c := (1 : ℝ) / (Fintype.card A : ℝ)
  let M (l : L) := ∑ k, v l k
  have hmul (l : L) (b : A) : v l b * v l b = c * v l b := by
    rcases hv l b with h | h
    · simp only [h, mul_zero]
    · rw [h]
  have hdiag (l : L) :
      (∑ b, v l b * v l b / (∑ k, v l k)) = if M l ≠ 0 then c else 0 := by
    simp only [hmul, ← sum_div, ← mul_sum]
    change c * M l / M l = _
    by_cases h : M l = 0
    · simp [h]
    · rw [ite_eq_left h, mul_div_cancel_right₀ _ h]
  simp only [hdiag, ← sum_filter, sum_const, nsmul_eq_mul, c, M, ← mul_div_assoc, mul_one]

theorem diagonal_mass_le (v : L → A → ℝ)
    (hv : ∀ l b, v l b = 0 ∨ v l b = 1 / (Fintype.card A : ℝ)) :
    (∑ l, ∑ b, v l b * v l b / (∑ k, v l k)) ≤
      (Fintype.card L : ℝ) / Fintype.card A := by
  rw [diagonal_mass v hv]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

end ClassField

end

-- ClassWalk.lean
section

/-!
# The walk and its restriction classes

Draw h and b independently. For a prefix x, split the mass of (h,b)
uniformly over the m-sets containing the entries of hx, and then according
to the prescribed masses of the restriction classes on that set.
-/

namespace ClassWalk
open LowDegree Finset PrefixMixing

variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L]
  {i m s : ℕ}

/-- The move given by `g.1.trans (a g.2)`. -/
def move (a : A → Equiv.Perm V) (g : Equiv.Perm V × A) : Equiv.Perm V :=
  g.1.trans (a g.2)

/-- The numerical coeff used in the class walk estimate. -/
noncomputable def coeff (i m : ℕ) (σ : Equiv.Perm V → ℝ) (x : Tuple V i)
    (h : Equiv.Perm V) (Q : Layer V m) :=
  if (onLayer i h (MatrixTransfer.index x)).val ⊆ Q.val then
    σ h / (Fintype.card V - i).choose (m-i)
  else 0

/-- The mass given by `if t.1 = g.1 then coeff i m σ x t.1 t.2.1 * u t.2.1 t.2.2 g.2 else 0`. -/
noncomputable def mass (i : ℕ) (σ : Equiv.Perm V → ℝ) (u : Layer V m → L → A → ℝ)
    (x : Tuple V i) (t : Equiv.Perm V × Layer V m × L) (g : Equiv.Perm V × A) : ℝ :=
  if t.1 = g.1 then coeff i m σ x t.1 t.2.1 * u t.2.1 t.2.2 g.2 else 0

/-- The numerical walk used in the class walk estimate. -/
noncomputable def walk (i s : ℕ) (a : A → Equiv.Perm V)
    (σ : Equiv.Perm V → ℝ) (μ : A → ℝ)
    (hσ : ∀ h, 0 ≤ σ h) (hσ1 : ∑ h, σ h = 1)
    (hμ : ∀ b, 0 ≤ μ b) (hμ1 : ∑ b, μ b = 1) :
    Walk (Equiv.Perm V × A) (Tuple V i) (Fin s → V) where
  w g := σ g.1 * μ g.2
  nonneg g := mul_nonneg (hσ _) (hμ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hμ1, mul_one, hσ1]
  p g := onTuple i (move a g)
  s g := postperm (Fin s) (move a g)

theorem coeff_nonneg (σ : Equiv.Perm V → ℝ) (hσ : ∀ h, 0 ≤ σ h)
    (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) : 0 ≤ coeff i m σ x h Q := by
  unfold coeff
  split
  · exact div_nonneg (hσ h) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Summing over the auxiliary sets recovers the weight of h. -/
theorem coeff_sum (hi : i ≤ m) (hm : m ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ)
    (x : Tuple V i) (h : Equiv.Perm V) : (∑ Q, coeff i m σ x h Q) = σ h := by
  let P := onLayer i h (MatrixTransfer.index x)
  have hc : ((univ : Finset (Layer V m)).filter (fun Q => P.val ⊆ Q.val)).card =
      (Fintype.card V - i).choose (m-i) := by
    rw [← SupersetMap.count_supersets hi P]
    refine card_bij' (fun Q _ => Q.val)
      (fun S hs => ⟨S, (mem_powersetCard.mp (mem_filter.mp hs).1).2⟩) ?_ ?_ ?_ ?_
    · intro Q hQ
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, Q.property⟩,
        (mem_filter.mp hQ).2⟩
    · intro S hs
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have hp : 0 < (((Fintype.card V - i).choose (m-i)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold coeff
  rw [← sum_filter, sum_const, nsmul_eq_mul, hc, mul_div_cancel₀ _ hp.ne']

omit [Fintype A] in
theorem mass_sum (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Equiv.Perm V → ℝ) (μ : A → ℝ) (u : Layer V m → L → A → ℝ)
    (hu1 : ∀ Q b, ∑ l, u Q l b = μ b)
    (x : Tuple V i) (g : Equiv.Perm V × A) :
    (∑ t, mass i σ u x t g) = σ g.1 * μ g.2 := by
  rw [Fintype.sum_prod_type_right]
  simp only [mass, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hu1, ← sum_mul, coeff_sum hi hm]

omit [Fintype A] [Fintype L] in
private lemma mass_info (σ : Equiv.Perm V → ℝ) (u : Layer V m → L → A → ℝ)
    (x : Tuple V i) (t : Equiv.Perm V × Layer V m × L) (g : Equiv.Perm V × A)
    (hg : mass i σ u x t g ≠ 0) :
    t.1 = g.1 ∧ (onLayer i t.1 (MatrixTransfer.index x)).val ⊆ t.2.1.val ∧
      u t.2.1 t.2.2 g.2 ≠ 0 := by
  unfold mass coeff at hg
  split at hg
  · rename_i he
    split at hg
    · rename_i hsub
      exact ⟨he, hsub, fun hz => hg (by rw [hz, mul_zero])⟩
    · simp at hg
  · exact (hg rfl).elim

omit [Fintype A] [Fintype L] in
/-- A class of positive mass determines the image of the prefix.
For an empty class we may use the original prefix. -/
theorem output_exists (a : A → Equiv.Perm V) (σ : Equiv.Perm V → ℝ)
    (u : Layer V m → L → A → ℝ)
    (ha : ∀ Q l b c, u Q l b ≠ 0 → u Q l c ≠ 0 → ∀ v ∈ Q.val, a b v = a c v)
    (x : Tuple V i) (t : Equiv.Perm V × Layer V m × L) :
    ∃ y : Tuple V i, ∀ g, mass i σ u x t g ≠ 0 → onTuple i (move a g) x = y := by
  by_cases h : ∃ g, mass i σ u x t g ≠ 0
  · obtain ⟨g₀, h₀⟩ := h
    refine ⟨onTuple i (move a g₀) x, fun g hg => ?_⟩
    obtain ⟨he, hsub, hu⟩ := mass_info σ u x t g hg
    obtain ⟨he₀, _, hu₀⟩ := mass_info σ u x t g₀ h₀
    apply Function.Embedding.ext
    intro j
    change a g.2 (g.1 (x j)) = a g₀.2 (g₀.1 (x j))
    rw [← he, ← he₀]
    apply ha _ _ _ _ hu hu₀
    apply hsub
    change t.1 (x j) ∈ (MatrixTransfer.index x).val.map t.1.toEmbedding
    rw [MatrixTransfer.index_val]
    exact mem_map.mpr ⟨x j, mem_image_of_mem _ (mem_univ j), rfl⟩
  · exact ⟨x, fun g hg => (h ⟨g, hg⟩).elim⟩

/-- The cells data in the class walk construction. -/
noncomputable def cells (i m s : ℕ) (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (a : A → Equiv.Perm V) (σ : Equiv.Perm V → ℝ) (μ : A → ℝ)
    (hσ : ∀ h, 0 ≤ σ h) (hσ1 : ∑ h, σ h = 1)
    (hμ : ∀ b, 0 ≤ μ b) (hμ1 : ∑ b, μ b = 1)
    (u : Layer V m → L → A → ℝ) (hu : ∀ Q l b, 0 ≤ u Q l b)
    (hu1 : ∀ Q b, ∑ l, u Q l b = μ b)
    (ha : ∀ Q l b c, u Q l b ≠ 0 → u Q l c ≠ 0 → ∀ v ∈ Q.val, a b v = a c v) :
    Cells (walk i s a σ μ hσ hσ1 hμ hμ1) (Equiv.Perm V × Layer V m × L) where
  mass := mass i σ u
  nonneg x t g := by
    unfold mass
    split
    · exact mul_nonneg (coeff_nonneg σ hσ x _ _) (hu _ _ _)
    · exact le_rfl
  split_mass := mass_sum hi hm σ μ u hu1
  Y x t := Classical.choose (output_exists a σ u ha x t)
  agree x t := Classical.choose_spec (output_exists a σ u ha x t)

end ClassWalk

end

-- ClassMatrix.lean
section

/-!
## The restriction class matrix

Summing a pair of moves in the same cell removes both copies of h.
The resulting matrix is exactly the relabelled superset average in Lemma 6.
-/

open Finset LowDegree PrefixMixing MatrixTransfer ClassWalk
namespace ClassMatrix
noncomputable section

variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {i m s : ℕ}

lemma scaled (p x y r : ℝ) : (p * x) * (p * y) / (p * r) = p * (x * y / r) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [show (p * x) * (p * y) = p * (p * (x * y)) by ring, mul_div_mul_left _ _ hp, mul_div_assoc]

variable (a : A → Equiv.Perm V) (σ : Equiv.Perm V → ℝ) (u : Layer V m → L → A → ℝ)
    {W : Walk (Equiv.Perm V × A) (Tuple V i) (Fin s → V)}
    (J : Cells W (Equiv.Perm V × Layer V m × L))
    (hj : J.mass = mass i σ u)

include hj in
lemma weight (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) (l : L) :
    J.wt x (h, Q, l) = coeff i m σ x h Q * ∑ b, u Q l b := by
  unfold Cells.wt
  rw [Fintype.sum_prod_type, hj, sum_eq_single h]
  · simp [mass, mul_sum]
  · intro k _ hk
    simp [mass, Ne.symm hk]
  · simp

omit [Fintype V] [DecidableEq V] [Fintype A] in
lemma same_image (h : Equiv.Perm V) (b c : A) (z t : Tuple V s) :
    postperm (Fin s) (move a (h, b)) z = postperm (Fin s) (move a (h, c)) t ↔
    onTuple s (a b) (onTuple s h z) = onTuple s (a c) (onTuple s h t) :=
  ⟨fun he => Function.Embedding.ext (congrFun he),
   fun he => congrArg (fun u : Tuple V s => (u : Fin s → V)) he⟩

lemma delta_sum {X Y : Type*} [Fintype X] [Fintype Y] (x : X)
    (f : X × Y → ℝ) (hz : ∀ p : X × Y, x ≠ p.1 → f p = 0) :
    ∑ p, f p = ∑ y, f (x, y) := by
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · exact fun _ _ h => sum_eq_zero fun _ _ => hz _ (Ne.symm h)
  · simp

include hj in
lemma class_pair (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) (l : L)
    (z t : Tuple V s) :
    (∑ g, ∑ g', if postperm (Fin s) (move a g) z = postperm (Fin s) (move a g') t then
      J.mass x (h, Q, l) g * J.mass x (h, Q, l) g' / J.wt x (h, Q, l) else 0) =
    coeff i m σ x h Q * ∑ b, ∑ c,
      if onTuple s (a b) (onTuple s h z) = onTuple s (a c) (onTuple s h t) then
        u Q l b * u Q l c / (∑ k, u Q l k) else 0 := by
  rw [delta_sum h, mul_sum]
  case hz => intro p hp; simp [hj, mass, hp]
  apply sum_congr rfl
  intro b _
  rw [delta_sum h, mul_sum]
  case hz => intro p hp; simp [hj, mass, hp]
  apply sum_congr rfl
  intro c _
  rw [weight σ u J hj, hj]
  by_cases he : onTuple s (a b) (onTuple s h z) = onTuple s (a c) (onTuple s h t)
  · rw [ite_eq_left ((same_image a h b c z t).mpr he), ite_eq_left he]
    simp only [mass, ↓reduceIte, scaled]
  · rw [ite_eq_right (mt (same_image a h b c z t).mp he), ite_eq_right he, mul_zero]

include hj in
theorem matrix_eq (x : Tuple V i) (z t : Tuple V s) :
    J.matrix (fun g => postperm (Fin s) (move a g)) x z t =
      relabel i σ (ClassField.field s a u) (index x, z, t) := by
  unfold Cells.matrix relabel
  rw [Fintype.sum_prod_type, walk_apply]
  apply sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type]
  change _ = σ h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
    ∑ Q : Layer V m, if (onLayer i h (index x)).val ⊆ Q.val then
      ClassField.field s a u (Q, onTuple s h z, onTuple s h t) else 0)
  rw [← mul_assoc, mul_one_div, mul_sum]
  apply sum_congr rfl
  intro Q _
  simp only [class_pair a σ u J hj, ← mul_sum]
  unfold coeff
  split
  · rfl
  · rw [zero_mul, mul_zero]

end
end ClassMatrix

end

-- BallMixing.lean
section

/-!
# The restriction-class walk

The class label of b on Q can be taken to be the restriction of a b to Q.
The structural input is the invariant quotient formula on the complement
of each prefix, with its fixed-point and diagonal bounds.
-/
open Finset LowDegree LayerNorm PrefixMixing MatrixTransfer ConditionalMixing
namespace BallMixing
noncomputable section
variable {V A L Ω : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L]
    [Fintype Ω] {i m s D : ℕ}

/-- The weights given by `if label Q b = l then ν b else 0`. -/
def weights (label : Layer V m → A → L) [DecidableEq L] (ν : A → ℝ)
    (Q : Layer V m) (l : L) (b : A) : ℝ := if label Q b = l then ν b else 0

/-- Equation (M) for the walk choosing h and then an independent b from the ball. -/
theorem mean_test [DecidableEq L] (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2 * s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (a : A → Equiv.Perm V) (ν : A → ℝ) (hν : ∀ b, 0 ≤ ν b) (ht : ∑ b, ν b = 1)
    (label : Layer V m → A → L)
    (ha : ∀ Q b d, label Q b = label Q d → ∀ v ∈ Q.val, a b v = a d v)
    (c p δ α r : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hrate : α + (4 / 5 : ℝ) ^ s + δ ≤ r ^ 2)
    (hnum : (max ξ (beta m i (D-2 * s))) ^ 2 * (Fintype.card V : ℝ) ^ s ≤ p * δ ^ 2)
    (Q : Quotients Ω (relabel i (uniformWeight _)
         (ClassField.field s a (weights label ν))) α)
    (hsize : 100 * s ≤ Fintype.card V - i)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |((ClassWalk.walk i s a σ ν hσ hone hν ht).step ^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r ^ q * Real.sqrt ((Fintype.card V : ℝ) ^ s)
        := by
  let u := weights label ν
  have hu (P : Layer V m) (l : L) (b : A) : 0 ≤ u P l b := by
    unfold u weights
    split
    · exact hν _
    · exact le_rfl
  have hu1 (P : Layer V m) (b : A) : ∑ l, u P l b = ν b := by simp [u, weights]
  have hu2 (P : Layer V m) : ∑ l, ∑ b, u P l b = 1 := by
    rw [sum_comm]
    simp only [hu1, ht]
  have hag (P : Layer V m) (l : L) (b d : A) (hb : u P l b ≠ 0) (hd : u P l d ≠ 0) :
      ∀ v ∈ P.val, a b v = a d v := by
    have he (j : A) (hj : u P l j ≠ 0) : label P j = l := by
      by_contra hne
      simp [u, weights, hne] at hj
    exact ha P b d ((he b hb).trans (he d hd).symm)
  let J := ClassWalk.cells i m s hi hm a σ ν hσ hone hν ht u hu hu1 hag
  exact ConditionalMixing.mean_test hi hm hs hn σ hσ hone hinv hξ hmix (ClassField.field s a u)
    _ J (ClassWalk.move a) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (ClassMatrix.matrix_eq a σ u J rfl) c p δ α r hc hc1 hδ hr hrate hnum
    (ClassField.nonneg s a u hu) (ClassField.row s a u hu hu2) Q hsize q hf hf1 μ hμ hprob

end
end BallMixing

end

-- InvariantMixture.lean
section

/-! ## Replacing an invariant matrix by the average of its conjugates -/

open Finset Conjugation LowDegree
namespace InvariantMixture
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] {s : ℕ}

/-- A plain mixture of permutation matrices. The identity weight is d. -/
def kernel (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (z t : Tuple V s) : ℝ :=
  (if z = t then d else 0) + ∑ j, if onTuple s (w j) z = t then b j else 0

theorem row (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (v : (Fin s → V) → ℝ) (z : Tuple V s) (h : Equiv.Perm V) :
    (∑ t : Tuple V s, kernel d b w (onTuple s h z) (onTuple s h t) * (v z * v t)) =
      d * v z ^ 2 + ∑ j, b j * (v z * v (conjugate (w j) h z)) := by
  have he (j : Ω) (t : Tuple V s) :
      onTuple s (w j) (onTuple s h z) = onTuple s h t ↔
        (onTuple s h).symm (onTuple s (w j) (onTuple s h z)) = t :=
    ((onTuple s h).symm_apply_eq).symm
  simp only [kernel, Equiv.apply_eq_iff_eq, he, add_mul, sum_add_distrib, sum_mul,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_comm, pow_two]
  simp only [sum_ite_eq, mem_univ,↓reduceIte]
  rfl

/-- Invariance of the entries suffices. No uniformity of the original
coefficients on conjugacy classes is required. -/
theorem average (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (v : (Fin s → V) → ℝ)
    (hi : ∀ h : Equiv.Perm V, ∀ z t : Tuple V s,
      kernel d b w (onTuple s h z) (onTuple s h t) = kernel d b w z t) :
    (∑ z : Tuple V s, ∑ t, kernel d b w z t * (v z * v t)) =
      d * (∑ z : Tuple V s, v z ^ 2) +
        ∑ j, b j * (∑ z : Tuple V s, v z * conjugateMean (w j) v z) := by
  have he (z : Tuple V s) :
      (∑ t, kernel d b w z t * (v z * v t)) =
        d * v z ^ 2 + ∑ j, b j * (v z * conjugateMean (w j) v z) := by
    let T := ∑ t, kernel d b w z t * (v z * v t)
    have hT (h : Equiv.Perm V) : T - d * v z ^ 2 =
        ∑ j, b j * (v z * v (conjugate (w j) h z)) := by
      have hr := row d b w v z h
      simp only [hi] at hr
      exact sub_eq_iff_eq_add'.mpr hr
    have hsum := sum_congr (s₁ := univ) rfl (fun h _ => hT h)
    rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hsum
    have hpos : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    apply sub_eq_iff_eq_add'.mp
    apply mul_left_cancel₀ hpos
    rw [show (∑ t, kernel d b w z t * (v z * v t)) = T from rfl, hsum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, ← mul_sum, conjugateMean, ← mul_div_assoc, ← mul_div_assoc,
      mul_div_cancel₀ _ hpos]
  simp only [he, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]

end
end InvariantMixture

end

end BabaiDiameter
