/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Strips

/-!
# Slopes of exact complexity with nearly extremal projection exponents

Adjoining t to the list changes the target from s to s+t^D. To rule
out polynomial ratios of smaller complexity we use the same strip
separation as for the new component, but on a finite alphabet containing
every old coefficient of the hypothetical lower-degree relation.
-/

@[expose] public section

open Finset Filter
noncomputable section

namespace Slopes.Strips
open Slopes.Total Slopes.Dilation

variable {R : List ℚ} {s t r : ℚ} {n k D d h L H : ℕ}

open Classical in
lemma eval_layer {B : Finset ℚ} {x : ℚ} (hB : 0 ∈ B)
    (hw : ∀ i ≤ d, ∀ a, Eval R i h a → a ∈ B)
    (hx : Eval (t :: R) d h x) (hn : d < n) : x ∈ layer t n B := by
  rw [Eval] at hx
  obtain ⟨m, a, hm, ha, rfl⟩ := hx
  refine layer_iff.mpr ⟨extend a m, ?_, ?_⟩
  · intro i _
    unfold extend
    split
    · exact hw _ (Nat.sub_le ..) _ (ha i (by assumption))
    · exact hB
  · have he := poly_extend t m (n - m) a
    rw [Nat.sub_add_cancel (show m ≤ n by omega)] at he
    exact he

open Classical in
lemma finite_eval (R : List ℚ) (D : ℕ) :
    ∃ B : Finset ℚ, 0 ∈ B ∧ ∀ d ≤ D, ∀ h ≤ D, ∀ x, Eval R d h x → x ∈ B := by
  induction R with
  | nil =>
    refine ⟨insert 0 ((Icc (-(2 : ℤ) ^ D) ((2 : ℤ) ^ D)).image (fun a : ℤ ↦ (a : ℚ))),
      mem_insert_self .., ?_⟩
    intro d _ h hh x hx
    rw [Eval] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have ht := ha.trans (pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hh)
    exact mem_insert_of_mem (mem_image.mpr ⟨a, mem_Icc.mpr (abs_le.mp ht), rfl⟩)
  | cons r R ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨layer r (D + 1) B, layer_zero hB _ _, ?_⟩
    intro d hd h' hh x hx
    exact eval_layer hB (fun i hi ↦ h _ (hi.trans hd) _ hh) hx (by omega)

open Classical in
lemma no_lower_degree (R : List ℚ) (s : ℚ) (hD : 0 < D) :
    ∀ᶠ t : ℚ in atTop, ∀ d < D, ¬ Ratio (t :: R) (s + t ^ D) d := by
  obtain ⟨B, hB, h⟩ := finite_eval R D
  filter_upwards [separated s hD (A := B) (n := D) (Or.inl rfl)] with t ht
  intro d hd hr
  obtain ⟨x, y, hx, hy, hn, he⟩ := hr
  have hw : ∀ i ≤ d, ∀ a, Eval R i d a → a ∈ B :=
    fun i hi ↦ h _ (hi.trans hd.le) d hd.le
  have hp := eval_layer hB hw hx hd
  have hq := eval_layer hB hw hy hd
  have hz := layer_zero hB t D
  have hh := ht 0 hz y hq x hp 0 hz (by rw [(eq_div_iff hn).mp he]; ring)
  exact hn hh.2

open Classical in
lemma eval_one (R : List ℚ) (d h : ℕ) : Eval R d h 1 := by
  have ht : |(1 : ℤ)| ≤ 2 ^ h := by
    rw [abs_one]
    exact one_le_pow₀ (by norm_num)
  simpa using eval_integer R d h ht

open Classical in
lemma eval_adjoin (t : ℚ) (hD : 0 < D) (hx : Eval R D D s) :
    Eval (t :: R) D D (s + t ^ D) := by
  let c (i : ℕ) : ℚ := if i = 0 then s else if i = D then 1 else 0
  rw [Eval]
  refine ⟨D + 1, c, le_rfl, ?_, ?_⟩
  · intro i _
    unfold c
    by_cases h0 : i = 0
    · subst i; simpa using hx
    rw [ite_eq_right h0]
    split
    · exact eval_one ..
    · simpa using eval_integer R (D - i) D (a := 0) (by simp)
  · rw [sum_range_succ, sum_eq_single_of_mem 0 (mem_range.mpr hD)]
    · simp [c, hD.ne']
    · intro i hi h0
      simp [c, h0, ne_of_lt (mem_range.mp hi)]

open Classical in
lemma bound_power (t : ℚ) (D : ℕ) (R : List ℚ) :
    Bound (t :: R) (t ^ D) (D + 1) := by
  intro A ha K hk h1 h
  induction D with
  | zero =>
    -- The identity map needs one unit of cost.
    exact (by simpa using h1)
  | succ D ih =>
    rw [pow_succ]
    exact mult ha hk ih (by rw [pow_one]; exact h _ (by simp))

open Classical in
lemma bound_adjoin (t : ℚ) (h : Bound R s k) (D : ℕ) :
    Bound (t :: R) (s + t ^ D) (k + (D + 1) + 3) := by
  intro A ha K hk h1 hg
  apply Dilation.add ha hk h1
  · exact h A ha K hk h1 (fun r hr ↦ hg r (List.mem_cons_of_mem t hr))
  · exact bound_power t D R A ha K hk h1 hg

open Classical in
/-- The construction begins with the target 1, and adds the D-th
power of each slope. The empty list is only an induction base. -/
noncomputable def powerSum : List ℚ → ℕ → ℚ
  | [], _ => 1
  | t :: R, D => powerSum R D + t ^ D

open Classical in
/-- The power-sum output relation and genericity conditions for the sharpness construction. -/
structure Target (R : List ℚ) (s : ℚ) (D : ℕ) : Prop where
  expr : s = powerSum R D
  distinct : R.Nodup
  large : 1 ≤ s
  order : ∀ r ∈ R, 1 < r ∧ r < s
  eval : Eval R D D s
  bounded : Bound R s (1 + R.length * (D + 4))
  exactD : 0 < R.length → PositiveComplexity R s D

open Classical in
lemma target_base (D : ℕ) : Target [] 1 D := by
  refine ⟨rfl, List.nodup_nil, le_rfl, by simp, eval_one .., ?_, by simp⟩
  intro A _ K _ h1 _
  simpa using h1

open Classical in
theorem Target.adjoin (hs : Target R s D) (hD : 0 < D) :
    ∀ᶠ t : ℚ in atTop, Target (t :: R) (s + t ^ D) D := by
  filter_upwards [eventually_gt_atTop s, no_lower_degree R s hD] with t ht hn
  have ht1 := lt_of_le_of_lt hs.large ht
  have ht2 : t ≤ t ^ D := by
    simpa using pow_le_pow_right₀ ht1.le (show 1 ≤ D by omega)
  have hv := eval_adjoin t hD hs.eval
  have ho := hs.large
  refine ⟨by rw [hs.expr, powerSum],
    List.nodup_cons.mpr ⟨fun hm ↦ (not_lt_of_ge ht.le) (hs.order _ hm).2,
    hs.distinct⟩, by linarith, ?_, hv, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨ht1, by linarith⟩
    obtain ⟨hu, hw⟩ := hs.order r hr
    exact ⟨hu, by linarith⟩
  · rw [List.length_cons,
    show 1 + (R.length + 1) * (D + 4) = 1 + R.length * (D + 4) + (D + 1) + 3 by ring]
    exact bound_adjoin t hs.bounded D
  · intro _
    exact ⟨hD, ⟨_, 1, hv, eval_one .., by decide, by rw [div_one]⟩, fun d _ ↦ hn d⟩

open Classical in
/-- A large auxiliary polynomial strip with prescribed size and input projection bounds. -/
structure Thick (R : List ℚ) (L H m : ℕ) (C : Finset ℚ) : Prop where
  zero : 0 ∈ C
  card : C.card = H ^ m
  sum : (img 1 C).card ≤ (2 * H) ^ m
  slope : ∀ r ∈ R, (img r C).card ^ L ≤ (2 * H) ^ (m * (L + 1))

open Classical in
/-- A strip with prescribed size, small input projections and injective output projection. -/
structure Thin (R : List ℚ) (s : ℚ) (L H m a : ℕ) (A : Finset ℚ) : Prop where
  zero : 0 ∈ A
  card : A.card = H ^ a
  sum : (img 1 A).card ≤ (2 * H) ^ a
  slope : ∀ r ∈ R, (img r A).card ^ L ≤ (2 * H) ^ (a * L + m + a)
  sep : Distinct s A

variable {C A : Finset ℚ} {a m : ℕ}

open Classical in
lemma thick_base (L : ℕ) (hH : 0 < H) :
    ∃ C : Finset ℚ, Thick [] L H 1 C := by
  let I (n : ℕ) := (range n).image (fun i : ℕ ↦ (i : ℚ))
  have hc (n : ℕ) : (I n).card = n := by
    unfold I
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  refine ⟨I H, mem_image.mpr ⟨0, mem_range.mpr hH, by simp⟩,
    by rw [hc, pow_one], ?_, by simp⟩
  rw [pow_one, ← hc (2 * H)]
  apply card_le_card
  intro z hz
  obtain ⟨⟨x, y⟩, hu, rfl⟩ := mem_image.mp hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_product.mp hu).1
  obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_product.mp hu).2
  rw [mem_range] at hi hj
  exact mem_image.mpr ⟨i + j, mem_range.mpr (by omega), by simp⟩

open Classical in
lemma thin_base (L H : ℕ) : Thin [] 1 L H 1 0 {0} := by
  refine ⟨by simp, by simp, ?_, by simp, ?_⟩
  · simp [img, plane, proj]
  · simp [Distinct]

open Classical in
lemma Thick.adjoin (hc : Thick R L H m C) :
    ∀ᶠ t : ℚ in atTop, Thick (t :: R) L H (m * L) (layer t L C) := by
  filter_upwards [card_eventually C L] with t ht
  refine ⟨layer_zero hc.zero _ _, by rw [ht, hc.card, pow_mul], ?_, ?_⟩
  · rw [pow_mul]
    exact (img_old ..).trans (Nat.pow_le_pow_left hc.sum _)
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · apply (Nat.pow_le_pow_left (img_new _ _ hc.zero) L).trans
    apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc.sum _) L).trans_eq
    rw [← pow_mul, ← pow_mul, show m * ((1 + L) * L) = m * L * (L + 1) by ring]
  · apply (Nat.pow_le_pow_left (img_old ..) L).trans
    apply (Nat.pow_le_pow_left (hc.slope _ hr) L).trans_eq
    rw [← pow_mul, show m * (L + 1) * L = m * L * (L + 1) by ring]

open Classical in
lemma Thin.adjoin (ha : Thin R s L H m a A) (hc : Thick R L H m C)
    (hD : 0 < D) (hH : 0 < H) :
    ∀ᶠ t : ℚ in atTop, ∃ W : Finset ℚ,
      Thin (t :: R) (s + t ^ D) L H (m * L) (a * L + m * D) W := by
  filter_upwards [card_eventually A L, card_eventually C D,
    separated s hD (Or.inr ha.sep : L = D ∨ Distinct s A),
    separated s hD (A := C) (n := D) (Or.inl rfl)] with t ht hu hs hd
  obtain ⟨W, h0, hw, hsep, hall⟩ := product hs hd (layer_zero ha.zero _ _) (layer_zero hc.zero _ _)
  refine ⟨W, h0, by rw [hw, ht, hu, ha.card, hc.card, pow_add, pow_mul, pow_mul], ?_, ?_, hsep⟩
  · apply (hall 1).trans
    rw [pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul ((img_old ..).trans (Nat.pow_le_pow_left ha.sum _))
      ((img_old ..).trans (Nat.pow_le_pow_left hc.sum _))
  intro r hr
  apply (Nat.pow_le_pow_left (hall r) L).trans
  rw [mul_pow]
  rcases List.mem_cons.mp hr with rfl|hr
  · have hp := (img_new r L ha.zero).trans (Nat.pow_le_pow_left ha.sum _)
    have hq := (img_new r D hc.zero).trans (Nat.pow_le_pow_left hc.sum _)
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left hp L) (Nat.pow_le_pow_left hq L)).trans
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by positivity)
    nlinarith [Nat.zero_le (m * D)]
  · have hp := (Nat.pow_le_pow_left (img_old t r L A) L).trans
      (Nat.pow_le_pow_left (ha.slope _ hr) L)
    have hq : (img r (layer t D C)).card ^ L ≤ ((2 * H) ^ (m * (L + 1))) ^ D := by
      apply (Nat.pow_le_pow_left (img_old t r D C) L).trans
      rw [← pow_mul, mul_comm D L, pow_mul]
      exact Nat.pow_le_pow_left (hc.slope _ hr) D
    apply (Nat.mul_le_mul hp hq).trans_eq
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring

open Classical in
theorem build (k L : ℕ) (hD : 0 < D) (hH : 0 < H) :
    ∃ (R : List ℚ) (s : ℚ) (m a : ℕ) (C A : Finset ℚ), R.length = k ∧ Target R s D ∧
      Thick R L H m C ∧ Thin R s L H m a A ∧ a * L = k * D * m ∧ m = L ^ k := by
  induction k with
  | zero =>
    obtain ⟨C, hc⟩ := thick_base L hH
    exact ⟨[], 1, 1, 0, C, {0}, rfl, target_base D, hc, thin_base L H, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨R, s, m, a, C, A, hr, hs, hc, ha, he, hm⟩ := ih
    obtain ⟨t, ht, hv, W, hw⟩ :=
      ((hs.adjoin hD).and ((hc.adjoin).and (ha.adjoin hc hD hH))).exists
    refine ⟨t :: R, s + t ^ D, m * L, a * L + m * D, layer t L C, W, by simp [hr], ht, hv, hw, ?_,
      ?_⟩
    · rw [he]; ring
    · rw [hm, pow_succ]

open Classical in
lemma inputs_max (ha : Thin R s L H m a A) (hH : 0 < H) :
    ∃ K : ℕ, 1 ≤ K ∧ Inputs R (plane A) K ∧
      K ^ L ≤ (2 * H) ^ (a * L + m + a) := by
  let S := (0 :: 1 :: R).toFinset
  have hz : (0 : ℚ) ∈ S := by simp [S]
  obtain ⟨r, hr, hh⟩ := exists_max_image S (fun r ↦ (img r A).card) ⟨0, hz⟩
  have h0 : img 0 A = A := by
    ext z
    constructor
    · intro h
      obtain ⟨⟨x, y⟩, hu, rfl⟩ := mem_image.mp h
      simpa using (mem_product.mp hu).1
    · intro h
      simpa using mem_img h ha.zero 0
  have hA : A.card ≤ (img r A).card := by simpa only [h0] using hh 0 hz
  have hne : A.Nonempty := ⟨_, ha.zero⟩
  refine ⟨(img r A).card, (card_pos.mpr hne).trans_le hA, ⟨?_, ?_⟩, ?_⟩
  · apply (card_le_card _).trans hA
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    exact (mem_product.mp hp).2
  · intro q hq
    exact hh q (by simpa [S] using hq)
  · have hu : r = 0 ∨ r = 1 ∨ r ∈ R := by simpa [S] using hr
    rcases hu with rfl | rfl|hr
    · rw [h0, ha.card, ← pow_mul]
      exact (Nat.pow_le_pow_left (show H ≤ 2 * H by omega) _).trans
        (Nat.pow_le_pow_right (by positivity) (by omega))
    · apply (Nat.pow_le_pow_left ha.sum L).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by positivity) (by omega)
    · exact ha.slope _ hr

open Classical in
lemma estimate_base (ha : Thin R s L H m a A) (hH : 0 < H) :
    2 * (a : ℝ) * L * Real.log H ≤ SD R s * ((a : ℝ) * L + m + a) * Real.log (2 * (H : ℝ)) := by
  obtain ⟨K, hk, hi, hp⟩ := inputs_max ha hH
  have h0 : (plane A).Nonempty := ⟨(0, 0), mem_product.mpr ⟨ha.zero, ha.zero⟩⟩
  have hs := admissible_SD R s
  have hv := hs.2 _ _ h0 hk hi
  change Real.log (img s A).card ≤ _ at hv
  rw [distinct_card.mp ha.sep, ha.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
    Real.log_pow] at hv
  have h : 0 < (K : ℝ) ^ L := pow_pos (by exact_mod_cast hk) _
  have hl := Real.log_le_log h (by exact_mod_cast hp :
    (K : ℝ) ^ L ≤ (2 * (H : ℝ)) ^ (a * L + m + a))
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl hv
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) L),
    mul_le_mul_of_nonneg_left hl hs.1]

open Classical in
lemma estimate (ha : Thin R s L (2 ^ L) m a A) (he : a * L = k * D * m) (hm : 0 < m) :
    2 * (k : ℝ) * D * L ^ 2 ≤ SD R s * (((k : ℝ) * D + 1) * L + k * D) * (L + 1) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := estimate_base ha (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at ht
  have he' : (a : ℝ) * L = k * (D : ℝ) * m := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ (show 0 < (m : ℝ) * Real.log 2 by positivity)
  have h1 := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) L)
  calc
    _ = 2 * (a : ℝ) * L * (L * Real.log 2) * L := by
      rw [mul_assoc (2 : ℝ) a L, he']; ring
    _ ≤ _ := h1
    _ = _ := by
      have hh : ((a : ℝ) * L + m + a) * L = (((k : ℝ) * D + 1) * L + k * D) * m := by
        rw [add_mul, he']; ring
      rw [mul_right_comm _ _ (L : ℝ), mul_assoc (SD R s), hh]; ring

open Classical in
/-- Normalized slope data in the conventions of the paper. -/
structure Instance (k D : ℕ) (R : List ℚ) (s : ℚ) : Prop where
  length : R.length = k
  nodup : R.Nodup
  excludes : ∀ r ∈ R, r ≠ 0 ∧ r ≠ 1
  outside : s ≠ 0 ∧ s ≠ 1 ∧ s ∉ R
  complexity : PositiveComplexity R s D

open Classical in
theorem Target.valid (ht : Target R s D) (he : R.length = k) (hk : 0 < k) :
    Instance k D R s := by
  have hp : 0 < R.length := by omega
  have hs : 1 < s := by
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil R (show R ≠ [] by
      intro h; simp [h] at hp)
    exact (ht.order r hr).1.trans (ht.order r hr).2
  refine ⟨he, ht.distinct, ?_, ⟨by linarith, hs.ne', ?_⟩, ht.exactD hp⟩
  · intro r hr
    have hh := (ht.order r hr).1
    exact ⟨by linarith, hh.ne'⟩
  · intro h
    exact lt_irrefl s (ht.order s h).2

open Classical in
lemma close_numeric {q L σ ε : ℝ} (hq : 0 ≤ q) (hl : 1 ≤ L) (hs : σ ≤ 2)
    (he : 0 < ε) (hlg : 2 * (3 * q + 1) < L * ε)
    (ht : 2 * q * L ^ 2 ≤ σ * ((q + 1) * L + q) * (L + 1)) :
    2 - σ < 2 / (q + 1) + ε := by
  have hp : 0 < L := by linarith
  have ha : 0 ≤ (2 * q + 1) * L + q := by positivity
  have hb : (2 * q + 1) * L + q ≤ (3 * q + 1) * L := by nlinarith
  have hh : (2 - σ) * (q + 1) - 2 < ε := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ L ^ 2 by positivity)
    linarith [mul_lt_mul_of_pos_right hlg hp, mul_le_mul_of_nonneg_right hs ha]
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg he.le hq]

open Classical in
/-- Exact complexity, rational input slopes and an arbitrarily small
additive error at the upper bound 2/(kD+1) for the infimum deficit. -/
theorem near_extremal (hk : 0 < k) (hD : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∃ R : List ℚ, Instance k D R (powerSum R D) ∧
      2 - SD R (powerSum R D) < 2 / ((k : ℝ) * D + 1) + ε := by
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * (3 * (k : ℝ) * D + 1) / ε)
  have hp : 0 < (L : ℝ) := lt_trans (by positivity) hL
  have hp' : 0 < L := by exact_mod_cast hp
  obtain ⟨R, s, m, a, C, A, hr, hs, _, ha, heq, hm⟩ :=
    build k L hD (show 0 < 2 ^ L by positivity)
  refine ⟨R, ?_⟩
  rw [← hs.expr]
  refine ⟨hs.valid hr hk, ?_⟩
  apply close_numeric (by positivity) (by exact_mod_cast hp' : (1 : ℝ) ≤ L) (SD_le (two R s)) he
  · linarith [(div_lt_iff₀ he).mp hL]
  · have ht := estimate ha heq (by rw [hm]; positivity)
    convert ht using 1
    ring

open Classical in
theorem power_bound (R : List ℚ) (D : ℕ) :
    Bound R (powerSum R D) (1 + R.length * (D + 4)) := by
  induction R with
  | nil =>
    intro A _ K _ h _
    simpa [powerSum] using h
  | cons t R ih =>
    rw [powerSum, List.length_cons, show 1 + (R.length + 1) * (D + 4) =
      1 + R.length * (D + 4) + (D + 1) + 3 by ring]
    exact bound_adjoin t ih D

open Classical in
theorem power_gap (hk : 0 < k) (hD : 0 < D) (hr : R.length = k) :
    1 / (92 * (k : ℝ) * D) ≤ 2 - SD R (powerSum R D) := by
  have h := scalar_upper (power_bound R D)
  rw [hr] at h
  push_cast at h
  rw [le_sub_comm]
  apply h.trans
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith

open Classical in
/-- The set of deficits from two at exactly k additional slopes and complexity D. -/
def deficits (k D : ℕ) : Set ℝ :=
  {z | ∃ R s, Instance k D R s ∧ z = 2 - SD R s}

open Classical in
/-- The deficits restricted to outputs of the form one plus a sum of D-th powers. -/
def powerDeficits (k D : ℕ) : Set ℝ :=
  {z | ∃ R, Instance k D R (powerSum R D) ∧ z = 2 - SD R (powerSum R D)}

open Classical in
lemma power_subset (k D : ℕ) : powerDeficits k D ⊆ deficits k D := by
  rintro z ⟨R, hr, hz⟩
  exact ⟨R, _, hr, hz⟩

open Classical in
lemma deficit_nonneg (k D : ℕ) : 0 ∈ lowerBounds (deficits k D) := by
  rintro z ⟨R, s, _, rfl⟩
  exact sub_nonneg.mpr (SD_le (two R s))

open Classical in
lemma power_nonempty (hk : 0 < k) (hD : 0 < D) : (powerDeficits k D).Nonempty := by
  obtain ⟨R, hr, _⟩ := near_extremal hk hD (show (0 : ℝ) < 1 by norm_num)
  exact ⟨_, R, hr, rfl⟩

open Classical in
theorem power_sharp (hk : 0 < k) (hD : 0 < D) :
    1 / (92 * (k : ℝ) * D) ≤ sInf (powerDeficits k D) ∧
      sInf (powerDeficits k D) ≤ 2 / ((k : ℝ) * D + 1) := by
  constructor
  · apply le_csInf (power_nonempty hk hD)
    rintro z ⟨R, hr, rfl⟩
    exact power_gap hk hD hr.length
  · by_contra! h
    obtain ⟨R, hr, he⟩ := near_extremal hk hD (sub_pos.mpr h)
    have hb : BddBelow (powerDeficits k D) :=
      ⟨0, fun _ hz ↦ deficit_nonneg k D (power_subset k D hz)⟩
    have hl := csInf_le hb (show 2 - SD R (powerSum R D) ∈ powerDeficits k D from
      ⟨R, hr, rfl⟩)
    linarith

open Classical in
/-- The upper half of the paper's sharpness theorem, for positive k. -/
theorem sharp_pos (hk : 0 < k) (hD : 0 < D) :
    sInf (deficits k D) ≤ 2 / ((k : ℝ) * D + 1) := by
  apply le_trans _ (power_sharp hk hD).2
  exact csInf_le_csInf ⟨0, deficit_nonneg k D⟩ (power_nonempty hk hD) (power_subset k D)

open Classical in
lemma dyadic (hD : 0 < D) : Instance 0 D [] (2 ^ D) := by
  have hs : (1 : ℚ) < 2 ^ D := one_lt_pow₀ (by norm_num) hD.ne'
  refine ⟨rfl, List.nodup_nil, by simp, ⟨by positivity, hs.ne', by simp⟩, hD,
    ⟨(2 : ℚ) ^ D, 1, ?_, eval_one .., by decide, by simp⟩, ?_⟩
  · rw [Eval]
    exact ⟨(2 : ℤ) ^ D, by rw [abs_of_pos (by positivity)], by push_cast; rfl⟩
  intro d _ hd hr
  obtain ⟨x, y, hx, hy, hn, he⟩ := hr
  rw [Eval] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, _, rfl⟩ := hy
  have hb : b ≠ 0 := by exact_mod_cast hn
  have hh : (2 : ℤ) ^ D * b = a := by exact_mod_cast (eq_div_iff hn).mp he
  rw [← hh, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ D)] at ha
  have hl : (1 : ℤ) ≤ |b| := by
    have h := abs_pos.mpr hb
    omega
  have he := (le_mul_of_one_le_right (by positivity) hl :
    (2 : ℤ) ^ D ≤ 2 ^ D *|b|).trans ha
  exact (not_lt_of_ge he) (pow_lt_pow_right₀ (by norm_num) hd)

open Classical in
lemma dyadic_output (D : ℕ) : (proj (2 ^ D) (Slopes.grid [] D)).card = (2 ^ D) ^ 2 := by
  have h (n : ℕ) : (box [] n).card = 2 ^ n := by
    rw [box, card_image_of_injective _ Nat.cast_injective, card_range]
  unfold proj Slopes.grid
  rw [card_image_of_injOn, card_product, h, sq]
  rintro ⟨x, y⟩ hp ⟨u, v⟩ hq he
  obtain ⟨a, ha, rfl⟩ := nil_mem.mp (mem_product.mp hp).1
  obtain ⟨b, _, rfl⟩ := nil_mem.mp (mem_product.mp hp).2
  obtain ⟨c, hc, rfl⟩ := nil_mem.mp (mem_product.mp hq).1
  obtain ⟨d, _, rfl⟩ := nil_mem.mp (mem_product.mp hq).2
  change (a : ℚ) + 2 ^ D * b = c + 2 ^ D * d at he
  have hv : a + 2 ^ D * b = c + 2 ^ D * d := by exact_mod_cast he
  have ht : a = c := by
    have hh := congrArg (· % (2 ^ D)) hv
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using hh
  subst c
  have hh := Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ D by positivity) (Nat.add_left_cancel hv)
  subst d
  rfl

open Classical in
theorem sharp_zero (hD : 0 < D) : sInf (deficits 0 D) ≤ 2 / ((D : ℝ) + 1) := by
  have hh : (Slopes.grid [] D).Nonempty :=
    ⟨(0, 0), mem_product.mpr ⟨zero_mem _ _, zero_mem _ _⟩⟩
  have hs := admissible_SD [] (2 ^ D)
  have ht := hs.2 _ _ hh (Slopes.big [] (Nat.succ_pos D)).le (Slopes.next_inputs [] D)
  have hc : (box [] (D + 1)).card = 2 ^ (D + 1) := by
    rw [box, card_image_of_injective _ Nat.cast_injective, card_range]
  rw [dyadic_output, hc, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
      Real.log_pow] at ht
  push_cast at ht
  apply le_trans (csInf_le ⟨0, deficit_nonneg 0 D⟩
    (show 2 - SD [] (2 ^ D) ∈ deficits 0 D from ⟨[], _, dyadic hD, rfl⟩))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
  linarith

open Classical in
theorem sharp_upper (k : ℕ) (hD : 0 < D) :
    sInf (deficits k D) ≤ 4 / (((k : ℝ) + 1) * D) := by
  by_cases hk : k = 0
  · subst k
    apply (sharp_zero hD).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) D]
  apply (sharp_pos (by omega : 0 < k) hD).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  nlinarith [Nat.cast_nonneg (α := ℝ) D]

open Classical in
theorem general_lower (k : ℕ) (hD : 0 < D) :
    1 / (28 * (cost k D D : ℝ) + 8) ≤ sInf (deficits k D) := by
  have hne : (deficits k D).Nonempty := by
    by_cases hk : k = 0
    · subst k
      exact ⟨_, [], _, dyadic hD, rfl⟩
    obtain ⟨z, hz⟩ := power_nonempty (show 0 < k by omega) hD
    exact ⟨z, power_subset k D hz⟩
  apply le_csInf hne
  rintro z ⟨R, s, h, rfl⟩
  rw [le_sub_comm, ← h.length]
  exact upper h.complexity.2.1

end Slopes.Strips
