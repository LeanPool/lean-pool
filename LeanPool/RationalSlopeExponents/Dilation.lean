/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.SumsetBounds
public import LeanPool.RationalSlopeExponents.RationalSlopes

/-! # Scalar estimates for a set with small differences -/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Dilation
open Dilates

open Classical in
/-- The image of a finite rational set under multiplication by r. -/
def scale (r : ℚ) (A : Finset ℚ) : Finset ℚ := A.image (r *·)
open Classical in
/-- The difference set with the s-dilate grows by at most a factor B. -/
def Good (A : Finset ℚ) (s : ℚ) (B : ℝ) : Prop :=
  ((minus A (scale s A)).card : ℝ) ≤ B * A.card

open Classical in
/-- A universal exponent C bounding output dilation growth from input dilation growth. -/
def Bound (R : List ℚ) (s : ℚ) (C : ℕ) : Prop :=
  ∀ A : Finset ℚ, A.Nonempty → ∀ K : ℝ, 1 ≤ K → Good A 1 K →
    (∀ r ∈ R, Good A r K) → Good A s (K ^ C)

variable {R : List ℚ} {A X : Finset ℚ} {s r : ℚ} {K : ℝ} {B C : ℕ}

open Classical in
lemma plus_iff {V : Type} [AddCommGroup V] {T U : Finset V} {z : V} :
    z ∈ plus T U ↔ ∃ x ∈ T, ∃ y ∈ U, x + y = z := mem_image₂

open Classical in
lemma minus_iff {V : Type} [AddCommGroup V] {T U : Finset V} {z : V} :
    z ∈ minus T U ↔ ∃ x ∈ T, ∃ y ∈ U, x - y = z := mem_image₂

open Classical in
lemma proj_eq (U A : Finset ℚ) (s : ℚ) : proj s (U ×ˢ A) = plus U (scale s A) := by
  ext v
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp h
    exact plus_iff.mpr ⟨_, (mem_product.mp hxy).1, _, mem_image_of_mem _ (mem_product.mp hxy).2,
      rfl⟩
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := plus_iff.mp h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩

@[simp] lemma scale_one (A : Finset ℚ) : scale 1 A = A := by simp [scale]
open Classical in
lemma scale_card (hr : r ≠ 0) (A : Finset ℚ) : (scale r A).card = A.card :=
  card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel₀ hr h)

open Classical in
lemma scale_mul (r s : ℚ) (A : Finset ℚ) : scale r (scale s A) = scale (r * s) A := by
  simp [scale, image_image, mul_assoc, Function.comp_def]

open Classical in
lemma scale_minus (r : ℚ) (X A : Finset ℚ) :
    scale r (minus X A) = minus (scale r X) (scale r A) := by
  ext v
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    obtain ⟨x, hx, a, ha, rfl⟩ := minus_iff.mp hz
    exact minus_iff.mpr ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ ha, (mul_sub r x a).symm⟩
  · intro h
    obtain ⟨y, hy, z, hz, rfl⟩ := minus_iff.mp h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_, minus_iff.mpr ⟨x, hx, a, ha, rfl⟩, mul_sub r x a⟩

open Classical in
lemma minus_symm (A X : Finset ℚ) : (minus A X).card = (minus X A).card := by
  have he : scale (-1) (minus A X) = minus X A := by
    ext v
    constructor
    · intro h
      obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      obtain ⟨x, hx, a, ha, rfl⟩ := minus_iff.mp hz
      exact minus_iff.mpr ⟨a, ha, x, hx, by ring⟩
    · intro h
      obtain ⟨x, hx, a, ha, rfl⟩ := minus_iff.mp h
      exact mem_image.mpr ⟨_, minus_iff.mpr ⟨a, ha, x, hx, rfl⟩, by ring⟩
  rw [← he, scale_card (by norm_num)]

open Classical in
lemma neg_plus (X U : Finset ℚ) : plus (scale (-1) X) U = minus U X := by
  ext v
  constructor
  · intro h
    obtain ⟨z, hz, u, hu, rfl⟩ := plus_iff.mp h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact minus_iff.mpr ⟨u, hu, x, hx, by ring⟩
  · intro h
    obtain ⟨u, hu, x, hx, rfl⟩ := minus_iff.mp h
    exact plus_iff.mpr ⟨_, mem_image_of_mem _ hx, u, hu, by ring⟩

open Classical in
lemma minus_triangle (U V W : Finset ℚ) :
    ((minus U W).card : ℝ) * V.card ≤ (minus U V).card * (minus V W).card := by
  have h := triangle U W (scale (-1) V)
  rw [neg_plus, neg_plus, scale_card (by norm_num), minus_symm W V] at h
  exact_mod_cast h

open Classical in
lemma plus_triangle (X A V : Finset ℚ) :
    ((plus X V).card : ℝ) * A.card ≤ (plus X A).card * (minus A V).card := by
  have h := minus_triangle V A (scale (-1) X)
  have he (U : Finset ℚ) : minus U (scale (-1) X) = plus X U := by
    rw [← neg_plus, scale_mul, neg_mul_neg, one_mul, scale_one]
  rw [he, he, minus_symm V A, mul_comm ((minus A V).card : ℝ)] at h
  exact h

open Classical in
lemma zero (A : Finset ℚ) : Good A 0 1 := by
  have hs : minus A (scale 0 A) ⊆ A := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := minus_iff.mp hv
    obtain ⟨z, _, rfl⟩ := mem_image.mp hy
    simpa using hx
  unfold Good
  rw [one_mul]
  exact Nat.cast_le.mpr (card_le_card hs)

open Classical in
lemma Good.mono {b c : ℝ} (hg : Good A s b) (h : b ≤ c) : Good A s c :=
  hg.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

open Classical in
lemma mult (ha : A.Nonempty) (hk : 1 ≤ K)
    (hu : Good A r (K ^ B)) (hv : Good A s (K ^ C)) : Good A (r * s) (K ^ (B + C)) := by
  have hn : 0 ≤ K := by linarith
  by_cases hr : r = 0
  · rw [hr, zero_mul]
    exact (zero A).mono (one_le_pow₀ hk)
  have ht := minus_triangle A (scale r A) (scale (r * s) A)
  rw [← scale_mul, ← scale_minus, scale_card hr, scale_card hr, scale_mul] at ht
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  unfold Good at *
  apply le_of_mul_le_mul_right _ hp
  apply ht.trans
  apply (mul_le_mul hu hv (by positivity) (by positivity)).trans_eq
  rw [pow_add]; ring

open Classical in
lemma quotient (ha : A.Nonempty) (hk : 1 ≤ K) (hs : s ≠ 0)
    (hu : Good A r (K ^ B)) (hv : Good A s (K ^ C)) : Good A (r / s) (K ^ (B + C)) := by
  rw [div_eq_mul_inv]
  apply mult ha hk hu
  unfold Good
  rw [← scale_card hs (minus _ _), scale_minus, scale_mul, mul_inv_cancel₀ hs, scale_one,
    minus_symm (scale s A) A]
  exact hv

open Classical in
lemma add_residuals (A : Finset ℚ) (r s : ℚ) :
    (minus A (scale (r + s) A)).card * A.card ^ 2 ≤
      (minus A (plus A A)).card * ((minus A (scale r A)).card * (minus A (scale s A)).card) := by
  let D := minus A (scale (r + s) A)
  have hw (z : ↥D) : ∃ y ∈ A, ∃ x ∈ A, y - (r + s) * x = z.val := by
    obtain ⟨y, hy, b, hb, e⟩ := minus_iff.mp z.property
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact ⟨y, hy, x, hx, e⟩
  choose y hy x hx he using hw
  let f (z : ↥D × ↥A × ↥A) :
      ↥(minus A (plus A A)) × ↥(minus A (scale r A)) × ↥(minus A (scale s A)) :=
    (⟨y z.1 - (z.2.1.val + z.2.2.val), minus_iff.mpr ⟨_, hy z.1, _,
      plus_iff.mpr ⟨_, z.2.1.property, _, z.2.2.property, rfl⟩, rfl⟩⟩,
     ⟨z.2.1.val - r * x z.1, minus_iff.mpr ⟨_, z.2.1.property, _, mem_image_of_mem _ (hx z.1),
       rfl⟩⟩,
     ⟨z.2.2.val - s * x z.1, minus_iff.mpr ⟨_, z.2.2.property, _, mem_image_of_mem _ (hx z.1),
       rfl⟩⟩)
  have hf : Function.Injective f := by
    rintro ⟨a, u, v⟩ ⟨b, w, t⟩ h
    have h1 : y a - (u.val + v.val) = y b - (w.val + t.val) := congrArg (fun z ↦ z.1.val) h
    have h2 : u.val - r * x a = w.val - r * x b := congrArg (fun z ↦ z.2.1.val) h
    have h3 : v.val - s * x a = t.val - s * x b := congrArg (fun z ↦ z.2.2.val) h
    have hab : a = b := by
      apply Subtype.ext
      rw [← he, ← he]
      linarith
    subst b
    exact Prod.ext rfl (Prod.ext (Subtype.ext (sub_left_inj.mp h2))
      (Subtype.ext (sub_left_inj.mp h3)))
  simpa only [D, Fintype.card_prod, Fintype.card_coe, sq] using Fintype.card_le_of_injective _ hf

open Classical in
lemma add (ha : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hu : Good A r (K ^ B)) (hv : Good A s (K ^ C)) : Good A (r + s) (K ^ (B + C + 3)) := by
  have hn : 0 ≤ K := by linarith
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  unfold Good at *
  rw [scale_one] at h1
  have ht := (triple ha (Or.inr h1) hk).1
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  apply le_trans (by exact_mod_cast add_residuals A r s :
    ((minus A (scale (r + s) A)).card : ℝ) * A.card ^ 2 ≤
      ((minus A (plus A A)).card : ℝ) * ((minus A (scale r A)).card * (minus A (scale s A)).card))
  apply (mul_le_mul ht (mul_le_mul hu hv (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq
  rw [pow_add, pow_add]; ring

open Classical in
lemma twice (ha : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K) : Good A 2 (K ^ 3) := by
  unfold Good at *
  rw [scale_one] at h1
  apply le_trans _ (triple ha (Or.inr h1) hk).1
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  obtain ⟨x, hx, t, ht, rfl⟩ := minus_iff.mp hv
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
  exact minus_iff.mpr ⟨_, hx, _, plus_iff.mpr ⟨y, hy, y, hy, rfl⟩, by ring⟩

open Classical in
lemma negone (ha : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K) : Good A (-1) (K ^ 2) := by
  have hn : 0 ≤ K := by linarith
  unfold Good at *
  rw [scale_one] at h1
  have ht : minus A (scale (-1) A) ⊆ plus A A := by
    intro v hv
    obtain ⟨x, hx, z, hz, rfl⟩ := minus_iff.mp hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact plus_iff.mpr ⟨x, hx, y, hy, by ring⟩
  apply (Nat.cast_le.mpr (card_le_card ht)).trans
  obtain ⟨X, hX, hc, _, h2⟩ := small_witness ha (Or.inr h1)
  obtain ⟨x, hx⟩ := hX
  have hle : (plus A A).card ≤ (plus X (plus A A)).card := by
    apply card_le_card_of_injOn (fun y ↦ x + y)
    · exact fun _ h ↦ plus_iff.mpr ⟨x, hx, _, h, rfl⟩
    · exact fun _ _ _ _ h ↦ add_left_cancel h
  apply (Nat.cast_le.mpr hle).trans
  exact h2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity))

open Classical in
lemma Good.raise {b c : ℕ} (hk : 1 ≤ K) (h : b ≤ c) (hs : Good A s (K ^ b)) :
    Good A s (K ^ c) := hs.mono (pow_le_pow_right₀ hk h)

open Classical in
lemma natural (ha : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    {n h : ℕ} (hl : n < 2 ^ h) : Good A (n : ℚ) (K ^ (7 * h)) := by
  induction h generalizing n with
  | zero =>
    rw [pow_zero] at hl
    rw [show n = 0 by omega, Nat.cast_zero, mul_zero, pow_zero]
    exact zero A
  | succ h ih =>
    rw [pow_succ] at hl
    have hb := ih (n := n / 2) (by omega)
    have hc : Good A ((n%2 : ℕ) : ℚ) (K ^ 1) := by
      rw [pow_one]
      have he : n%2 = 0 ∨ n%2 = 1 := by omega
      rcases he with he|he
      · rw [he, Nat.cast_zero]
        exact (zero A).mono hk
      · simpa [he] using h1
    have he : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) + ((n%2 : ℕ) : ℚ) := by
      exact_mod_cast (show n = 2 * (n / 2) + n%2 by omega)
    rw [he]
    exact Good.raise hk (by omega) (add ha hk h1 (mult ha hk (twice ha hk h1) hb) hc)

open Classical in
lemma integer (ha : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    {a : ℤ} {h : ℕ} (hl : |a| ≤ 2 ^ h) : Good A (a : ℚ) (K ^ (7 * (h + 1) + 2)) := by
  have ht : a.natAbs < 2 ^ (h + 1) := by
    have hh : |a| < 2 ^ (h + 1) := by rw [pow_succ]; linarith [show (0 : ℤ) < 2 ^ h by positivity]
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hu := natural ha hk h1 ht
  have he : a = a.natAbs ∨ a = - (a.natAbs : ℤ) := by omega
  rcases he with he|he
  · rw [he, Int.cast_natCast]
    exact Good.raise hk (by omega) hu
  · have hf : (a : ℚ) = (a.natAbs : ℚ) * (-1) := by
      have hh := congrArg (fun x : ℤ ↦ (x : ℚ)) he
      simpa using hh
    rw [hf]
    exact mult ha hk hu (negone ha hk h1)

open Classical in
lemma horner (ha : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hr : Good A r K) (t : ℕ) (a : ℕ → ℚ)
    (hh : ∀ i < t, Good A (a i) (K ^ C)) :
    Good A (∑ i ∈ range t, r ^ i * a i) (K ^ (t * (C + 4))) := by
  induction t generalizing a with
  | zero => simpa using zero A
  | succ t ih =>
    have he : (∑ i ∈ range (t + 1), r ^ i * a i) =
        r * (∑ i ∈ range t, r ^ i * a (i + 1)) + a 0 := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_succ', mul_assoc, pow_zero, one_mul]
    rw [he]
    have hv := ih (fun i ↦ a (i + 1)) (fun i hi ↦ hh _ (by omega))
    have hu := mult ha hk (show Good A r (K ^ 1) by simpa using hr) hv
    rw [show (t + 1) * (C + 4) = 1 + t * (C + 4) + C + 3 by ring]
    exact add ha hk h1 hu (hh 0 (by omega))

open Classical in
/-- An explicit evaluation cost for k variables, degree d and coefficient height h. -/
def cost (k d h : ℕ) := (d + 1) ^ k * (7 * (h + 1) + 2 + 4 * k)

open Classical in
lemma cost_mono (k h : ℕ) {d e : ℕ} (hde : d ≤ e) : cost k d h ≤ cost k e h := by
  unfold cost
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ hde) k)

open Classical in
lemma cost_succ (k d h : ℕ) : (d + 1) * (cost k d h + 4) ≤ cost (k + 1) d h := by
  unfold cost
  have hp : 0 < (d + 1) ^ k := by positivity
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_right (d + 1) (show 1 ≤ (d + 1) ^ k from hp)]

open Classical in
theorem eval_bound {d h : ℕ} (ht : Eval R d h s) : Bound R s (cost R.length d h) := by
  induction R generalizing d s with
  | nil =>
    rw [Eval] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    intro A hA K hk h1 _
    simpa [cost] using integer hA hk h1 ha
  | cons r R ih =>
    rw [Eval] at ht
    obtain ⟨t, a, hle, ha, rfl⟩ := ht
    intro A hA K hk h1 hs
    have hu (i : ℕ) (hi : i < t) : Good A (a i) (K ^ (cost R.length d h)) := by
      have hv := ih (ha i hi) A hA K hk h1 (fun z hz ↦ hs z (List.mem_cons_of_mem r hz))
      exact Good.raise hk (cost_mono _ _ (Nat.sub_le d i)) hv
    apply Good.raise hk _ (horner hA hk h1 (hs r (by simp)) t a hu)
    exact (Nat.mul_le_mul_right _ hle).trans (cost_succ R.length d h)

open Classical in
theorem ratio_bound {D : ℕ} (ht : Ratio R s D) : Bound R s (2 * cost R.length D D) := by
  obtain ⟨x, y, hx, hy, hn, rfl⟩ := ht
  intro A hA K hk h1 hs
  rw [two_mul]
  exact quotient hA hk hn (eval_bound hx A hA K hk h1 hs) (eval_bound hy A hA K hk h1 hs)

end Slopes.Dilation
