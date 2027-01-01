/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Upper

/-!
# Polynomial strips and a fresh slope

Old strips extended by a fresh variable retain separation by triangular
decoding. A new strip with exactly D places in that variable is separated
by reading its top half first. All choices are over Q. A finite number of
univariate polynomial noncollisions suffice to choose the fresh slope.
-/

@[expose] public section

open Finset Filter
noncomputable section

namespace Slopes.Strips
variable {A B : Finset ℚ} {n D : ℕ} {t x y s r : ℚ}

open Classical in
/-- Evaluate the first n coefficients of a rational polynomial at t. -/
def poly (t : ℚ) (n : ℕ) (a : ℕ → ℚ) := ∑ i ∈ range n, t ^ i * a i

open Classical in
/-- Extend the first n entries of a sequence by zero. -/
def extend (a : ℕ → ℚ) (n : ℕ) (i : ℕ) := if i < n then a i else 0
open Classical in
/-- Shift a sequence by D positions, filling the initial positions with zero. -/
def shift (a : ℕ → ℚ) (D : ℕ) (i : ℕ) := if D ≤ i then a (i - D) else 0

open Classical in
lemma poly_succ (t : ℚ) (n : ℕ) (a : ℕ → ℚ) :
    poly t (n + 1) a = t * poly t n (fun i ↦ a (i + 1)) + a 0 := by
  unfold poly
  rw [sum_range_succ', mul_sum]
  simp only [pow_succ', pow_zero, mul_assoc, one_mul]

open Classical in
lemma grows (a : ℕ → ℚ) (h : ∃ i < n, a i ≠ 0) :
    ∃ b : ℚ, 0 < b ∧ ∀ᶠ t : ℚ in atTop, b ≤ |poly t n a| := by
  induction n generalizing a with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ n ih =>
    by_cases hs : ∃ i < n, a (i + 1) ≠ 0
    · obtain ⟨b, hb, ht⟩ := ih (fun i ↦ a (i + 1)) hs
      refine ⟨1, by decide, ?_⟩
      filter_upwards [ht, eventually_gt_atTop ((1 +|a 0|) / b), eventually_gt_atTop (0 : ℚ)]
        with t h1 h2 h3
      rw [poly_succ]
      have he := abs_sub_abs_le_abs_sub (t * poly t n (fun i ↦ a (i + 1))) (-(a 0))
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos h3] at he
      linarith [(div_lt_iff₀ hb).mp h2, mul_le_mul_of_nonneg_left h1 h3.le]
    · push Not at hs
      have h0 : a 0 ≠ 0 := by
        obtain ⟨i, hi, hne⟩ := h
        cases i with
        | zero => exact hne
        | succ i => exact (hne (hs i (by omega))).elim
      refine ⟨|a 0|, abs_pos.mpr h0, Eventually.of_forall fun t ↦ ?_⟩
      have he : poly t n (fun i ↦ a (i + 1)) = 0 :=
        sum_eq_zero fun i hi ↦ by simp only [hs _ (mem_range.mp hi), mul_zero]
      rw [poly_succ, he, mul_zero, zero_add]

open Classical in
lemma eventual_injective (a b : ℕ → ℚ) (n : ℕ) :
    ∀ᶠ t : ℚ in atTop, poly t n a = poly t n b → ∀ i < n, a i = b i := by
  by_cases h : ∃ i < n, a i - b i ≠ 0
  · obtain ⟨c, hc, ht⟩ := grows (fun i ↦ a i - b i) h
    filter_upwards [ht] with t he hpoly
    have heq : poly t n (fun i ↦ a i - b i) = poly t n a - poly t n b := by
      simp only [poly, mul_sub, sum_sub_distrib]
    rw [heq, hpoly, sub_self, abs_zero] at he
    exact (not_lt_of_ge he hc).elim
  · push Not at h
    exact Eventually.of_forall (fun _ _ i hi ↦ sub_eq_zero.mp (h i hi))

open Classical in
/-- Read the ith coefficient of a finite vector, returning zero outside its range. -/
def digit (a : Fin n → ↥A) (i : ℕ) : ℚ := if h : i < n then (a ⟨i, h⟩).val else 0

open Classical in
/-- The set of polynomial values with n coefficients selected from A. -/
def layer (t : ℚ) (n : ℕ) (A : Finset ℚ) : Finset ℚ :=
  (univ : Finset (Fin n → ↥A)).image (fun a ↦ poly t n (digit a))

open Classical in
lemma layer_iff : x ∈ layer t n A ↔ ∃ a : ℕ → ℚ,
    (∀ i < n, a i ∈ A) ∧ poly t n a = x := by
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := mem_image.mp h
    refine ⟨digit a, fun i hi ↦ ?_, rfl⟩
    simpa only [digit, dite_eq_left hi] using (a ⟨i, hi⟩).property
  · rintro ⟨a, ha, rfl⟩
    refine mem_image.mpr ⟨fun i ↦ ⟨_, ha i i.isLt⟩, mem_univ _, ?_⟩
    exact sum_congr rfl (fun i hi ↦ by simp only [digit, dite_eq_left (mem_range.mp hi)])

open Classical in
lemma card_le (t : ℚ) (n : ℕ) (A : Finset ℚ) : (layer t n A).card ≤ A.card ^ n :=
  card_image_le.trans (by rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe])

open Classical in
lemma card_eventually (A : Finset ℚ) (n : ℕ) :
    ∀ᶠ t : ℚ in atTop, (layer t n A).card = A.card ^ n := by
  have H : ∀ᶠ t : ℚ in atTop, ∀ a b : Fin n → ↥A,
      poly t n (digit a) = poly t n (digit b) → ∀ i < n, digit a i = digit b i := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    exact fun b ↦ eventual_injective _ _ _
  filter_upwards [H] with t h
  unfold layer
  rw [card_image_of_injOn, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  intro a _ b _ he
  funext i
  exact Subtype.ext (by simpa only [digit, dite_eq_left i.isLt] using h a b he i i.isLt)

open Classical in
lemma layer_zero (ha : 0 ∈ A) (t : ℚ) (n : ℕ) : 0 ∈ layer t n A :=
  layer_iff.mpr ⟨fun _ ↦ 0, fun _ _ ↦ ha, by simp [poly]⟩

open Classical in
/-- The Cartesian square of a rational finite set. -/
def plane (A : Finset ℚ) := A ×ˢ A
open Classical in
/-- The output projection of the Cartesian square of A. -/
def img (s : ℚ) (A : Finset ℚ) := proj s (plane A)
open Classical in
/-- Injectivity of the specified output projection on the Cartesian square of A. -/
def Distinct (s : ℚ) (A : Finset ℚ) : Prop := ∀ x ∈ A, ∀ y ∈ A,
  ∀ u ∈ A, ∀ v ∈ A, x + s * y = u + s * v → x = u ∧ y = v

open Classical in
lemma distinct_card : Distinct s A ↔ (img s A).card = A.card ^ 2 := by
  unfold img plane proj
  rw [← show (A ×ˢ A).card = A.card ^ 2 by rw [card_product, sq], card_image_iff]
  constructor
  · rintro h ⟨x, y⟩ hp ⟨u, v⟩ hq he
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hq
    obtain ⟨rfl, rfl⟩ := h x hx y hy u hu v hv he
    rfl
  · intro h x hx y hy u hu v hv he
    exact Prod.mk.inj (h (x₁ := (x, y)) (x₂ := (u, v))
      (mem_product.mpr ⟨hx, hy⟩) (mem_product.mpr ⟨hu, hv⟩) he)

open Classical in
lemma poly_linear (t s : ℚ) (n : ℕ) (a b : ℕ → ℚ) :
    poly t n (fun i ↦ a i + s * b i) = poly t n a + s * poly t n b := by
  simp only [poly, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

open Classical in
lemma poly_extend (t : ℚ) (n D : ℕ) (a : ℕ → ℚ) :
    poly t (D + n) (extend a n) = poly t n a := by
  unfold poly
  rw [← sum_subset (range_mono (Nat.le_add_left n D))]
  · exact sum_congr rfl fun i hi ↦ by simp only [extend, ite_eq_left (mem_range.mp hi)]
  · intro i _ hi
    simp only [extend, ite_eq_right (mt mem_range.mpr hi), mul_zero]

open Classical in
lemma poly_shift (t : ℚ) (n D : ℕ) (a : ℕ → ℚ) :
    poly t (D + n) (shift a D) = t ^ D * poly t n a := by
  unfold poly
  rw [sum_range_add, mul_sum]
  have he : (∑ i ∈ range D, t ^ i * shift a D i) = 0 := sum_eq_zero fun i hi ↦ by
    simp only [shift, ite_eq_right (not_le.mpr (mem_range.mp hi)), mul_zero]
  rw [he, zero_add]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [shift, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, pow_add, mul_assoc]

open Classical in
lemma mem_img {x y : ℚ} (hx : x ∈ A) (hy : y ∈ A) (s : ℚ) : x + s * y ∈ img s A :=
  mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩

open Classical in
lemma img_old (t r : ℚ) (n : ℕ) (A : Finset ℚ) :
    (img r (layer t n A)).card ≤ (img r A).card ^ n := by
  apply le_trans _ (card_le t n (img r A))
  apply card_le_card
  intro z hz
  obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hz
  obtain ⟨a, ha, rfl⟩ := layer_iff.mp (mem_product.mp h).1
  obtain ⟨b, hb, rfl⟩ := layer_iff.mp (mem_product.mp h).2
  exact layer_iff.mpr ⟨_, fun i hi ↦ mem_img (ha i hi) (hb i hi) r, poly_linear t r n a b⟩

open Classical in
lemma img_new (t : ℚ) (n : ℕ) (h0 : 0 ∈ A) :
    (img t (layer t n A)).card ≤ (img 1 A).card ^ (1 + n) := by
  apply le_trans _ (card_le t (1 + n) (img 1 A))
  apply card_le_card
  intro z hz
  obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hz
  obtain ⟨a, ha, rfl⟩ := layer_iff.mp (mem_product.mp h).1
  obtain ⟨b, hb, rfl⟩ := layer_iff.mp (mem_product.mp h).2
  refine layer_iff.mpr ⟨fun i ↦ extend a n i + 1 * shift b 1 i, ?_, ?_⟩
  · intro i hi
    apply mem_img
    · unfold extend; split
      · exact ha i (by assumption)
      · exact h0
    · unfold shift; split
      · exact hb _ (by omega)
      · exact h0
  · rw [poly_linear, poly_extend, poly_shift, pow_one, one_mul]

open Classical in
/-- Combine two coefficient sequences in the shifted polynomial-strip construction. -/
def combine (n D : ℕ) (s : ℚ) (a b : ℕ → ℚ) (i : ℕ) :=
  extend (fun j ↦ a j + s * b j) n i + 1 * shift b D i

open Classical in
lemma poly_combine (t s : ℚ) (n D : ℕ) (a b : ℕ → ℚ) :
    poly t (D + n) (combine n D s a b) = poly t n a + (s + t ^ D) * poly t n b := by
  unfold combine
  rw [poly_linear, poly_extend, poly_shift, poly_linear]
  ring

open Classical in
lemma recover (s : ℚ) (hD : 0 < D) (hd : n = D ∨ Distinct s A)
    {a b c d : ℕ → ℚ} (ha : ∀ i < n, a i ∈ A) (hb : ∀ i < n, b i ∈ A)
    (hc : ∀ i < n, c i ∈ A) (he : ∀ i < n, d i ∈ A)
    (heq : ∀ i < D + n, combine n D s a b i = combine n D s c d i) :
    ∀ i < n, a i = c i ∧ b i = d i := by
  have hg (i : ℕ) (hi : i < n) (hu : ∀ j < i, b j = d j) : a i + s * b i = c i + s * d i := by
    have h := heq i (by omega)
    have hz : shift b D i = shift d D i := by
      unfold shift
      split
      · exact hu _ (by omega)
      · rfl
    simp only [combine, extend, ite_eq_left hi, hz, add_left_inj] at h
    exact h
  rcases hd with hn | hs
  · have hv (i : ℕ) (hi : i < n) : b i = d i := by
      have h := heq (D + i) (by omega)
      simpa only [combine, extend, ite_eq_right (show ¬D + i < n by omega), shift,
        ite_eq_left (Nat.le_add_right D i), Nat.add_sub_cancel_left, one_mul, zero_add] using h
    intro i hi
    have h := hg i hi (fun j hj ↦ hv j (by omega))
    rw [hv i hi] at h
    exact ⟨add_right_cancel h, hv i hi⟩
  · intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      exact hs _ (ha _ hi) _ (hb _ hi) _ (hc _ hi) _ (he _ hi)
        (hg i hi (fun j hj ↦ (ih j hj (by omega)).2))

open Classical in
lemma separated (s : ℚ) (hD : 0 < D) (hd : n = D ∨ Distinct s A) :
    ∀ᶠ t : ℚ in atTop, Distinct (s + t ^ D) (layer t n A) := by
  have H : ∀ᶠ t : ℚ in atTop, ∀ a b c d : Fin n → ↥A,
      poly t (D + n) (combine n D s (digit a) (digit b)) =
        poly t (D + n) (combine n D s (digit c) (digit d)) →
      ∀ i < D + n, combine n D s (digit a) (digit b) i = combine n D s (digit c) (digit d) i := by
    simp only [eventually_all]
    exact fun a b c d ↦ eventual_injective _ _ _
  have mem (a : Fin n → ↥A) (i : ℕ) (hi : i < n) : digit a i ∈ A := by
    simpa only [digit, dite_eq_left hi] using (a ⟨i, hi⟩).property
  filter_upwards [H] with t ht
  intro x hx y hy u hu v hv h
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  obtain ⟨c, _, rfl⟩ := mem_image.mp hu
  obtain ⟨d, _, rfl⟩ := mem_image.mp hv
  have he := ht a b c d (by rw [poly_combine, poly_combine]; exact h)
  have hr := recover s hD hd (mem a) (mem b) (mem c) (mem d) he
  exact ⟨sum_congr rfl (fun i hi ↦ by rw [(hr i (mem_range.mp hi)).1]),
    sum_congr rfl (fun i hi ↦ by rw [(hr i (mem_range.mp hi)).2])⟩

open Classical in
/-- A scalar encoding of a product of two strips. A generic choice of
the encoding preserves cardinality at the target projection. -/
def join (t : ℚ) (A B : Finset ℚ) := proj t (A ×ˢ B)

open Classical in
lemma join_image (t s : ℚ) (A B : Finset ℚ) :
    img s (join t A B) = join t (img s A) (img s B) := by
  ext w
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hh, rfl⟩ := mem_image.mp h
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp (mem_product.mp hh).1
    obtain ⟨⟨c, d⟩, hq, rfl⟩ := mem_image.mp (mem_product.mp hh).2
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨hc, hd⟩ := mem_product.mp hq
    exact mem_image.mpr ⟨(a + s * c, b + s * d), mem_product.mpr
      ⟨mem_img ha hc s, mem_img hb hd s⟩, by dsimp; ring⟩
  · intro h
    obtain ⟨⟨x, y⟩, hh, rfl⟩ := mem_image.mp h
    obtain ⟨⟨a, c⟩, hp, rfl⟩ := mem_image.mp (mem_product.mp hh).1
    obtain ⟨⟨b, d⟩, hq, rfl⟩ := mem_image.mp (mem_product.mp hh).2
    obtain ⟨ha, hc⟩ := mem_product.mp hp
    obtain ⟨hb, hd⟩ := mem_product.mp hq
    exact mem_image.mpr ⟨(a + t * b, c + t * d), mem_product.mpr
      ⟨mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩,
      mem_image.mpr ⟨(c, d), mem_product.mpr ⟨hc, hd⟩, rfl⟩⟩, by dsimp; ring⟩

open Classical in
lemma join_card (t : ℚ) (A B : Finset ℚ) :
    (join t A B).card ≤ A.card * B.card := card_image_le.trans_eq (card_product ..)

open Classical in
lemma product (ha : Distinct s A) (hb : Distinct s B) (h₁ : 0 ∈ A) (h₂ : 0 ∈ B) :
    ∃ W : Finset ℚ, 0 ∈ W ∧ W.card = A.card * B.card ∧ Distinct s W ∧
      ∀ r, (img r W).card ≤ (img r A).card * (img r B).card := by
  obtain ⟨t, ht⟩ := Total.injective_code (img s A ×ˢ img s B)
  have hq : (img s (join t A B)).card = (A.card * B.card) ^ 2 := by
    rw [join_image, join, proj, card_image_of_injOn ht, card_product, distinct_card.mp ha,
      distinct_card.mp hb, mul_pow]
  have he : (join t A B).card = A.card * B.card := by
    apply le_antisymm (join_card ..)
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ)) (Nat.zero_le _)
    rw [← hq, sq]
    exact (card_image_le.trans_eq (card_product ..))
  refine ⟨join t A B, mem_image.mpr ⟨(0, 0), mem_product.mpr ⟨h₁, h₂⟩, by simp⟩,
    he, distinct_card.mpr (by rw [he, hq]), ?_⟩
  intro r
  rw [join_image]
  exact join_card ..

end Slopes.Strips
