/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Moments

/-! # From sliding intervals to the first aligned length

On each short aligned block only 2h sliding tests can contribute.
Multiplying their sum by n on [X,3X] costs at most 3X, by summing
tail restrictions. This inserts the harmonic weights exactly and uses
the single window I(2X,1), including both end blocks.
-/

@[expose] public section
noncomputable section

/-! ## Inserting the two marks at the first length

Only the cardinalities and reciprocal masses enter the error bound.
No uniform asymptotic error in counting arithmetic progressions is needed.
-/

section

open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {P Q : Finset ℕ} {N d : ℕ}

theorem count_multiples (N : ℕ) (hd : 0 < d) :
    multiples (Finset.Icc 1 N) (fun _ => 1) d = (↑(N / d) : ℝ) := by
  let V := Finset.Icc 1 (N / d)
  have him : (Finset.Icc 1 N).filter (fun n => d ∣ n) = V.image (fun i => d * i) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hl, hu⟩, hdn⟩
      refine ⟨n / d, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdn) hd,
        Nat.div_le_div_right hu⟩, Nat.mul_div_cancel' hdn⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      rw [mul_comm]
      exact ⟨⟨Nat.mul_pos hl hd, (Nat.le_div_iff_mul_le hd).mp hu⟩, dvd_mul_left _ _⟩
  have hinj : Function.Injective (fun i : ℕ => d * i) :=
    fun _ _ h => Nat.mul_left_cancel hd h
  unfold multiples
  rw [← Finset.sum_filter, him, Finset.sum_image hinj.injOn]
  simp [V]

theorem count_le (N : ℕ) (hd : 0 < d) :
    multiples (Finset.Icc 1 N) (fun _ => 1) d ≤ (N : ℝ) / d := by
  rw [count_multiples N hd, le_div_iff₀ (by positivity : 0 < (d : ℝ))]
  exact_mod_cast Nat.div_mul_le_self N d

theorem count_ge (N : ℕ) (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ multiples (Finset.Icc 1 N) (fun _ => 1) d := by
  rw [count_multiples N hd, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < (d : ℝ))]
  have h : N < N / d * d + d := Nat.lt_div_mul_add hd
  rw [add_mul, one_mul]
  exact_mod_cast h.le

theorem mark_sum_lower (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (N : ℕ) :
    (N : ℝ) - P.card / mass P ≤ ∑ n ∈ Finset.Icc 1 N, mark P n := by
  calc
    _ = (mass P)⁻¹ * ((N : ℝ) * mass P - P.card) := by field_simp
    _ = (mass P)⁻¹ * (∑ p ∈ P, ((N : ℝ) / p - 1)) := by
      congr 1
      unfold mass
      rw [Finset.mul_sum, Finset.sum_sub_distrib]
      simp [div_eq_mul_inv]
    _ ≤ (mass P)⁻¹ * (∑ p ∈ P, multiples (Finset.Icc 1 N) (fun _ => 1) p) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p h => count_ge N (hp p h).pos))
        (by positivity)
    _ = _ := by
      unfold multiples mark
      rw [Finset.sum_comm, Finset.mul_sum]

theorem mark_variance (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (mark P n - 1) ^ 2 ≤ ((N : ℝ) + 2 * P.card) / mass P := by
  have h := mark_sq_weighted (w := fun _ => 1) hp hm (Nat.cast_nonneg N)
    (fun p hp' => count_le N (hp p hp').pos)
    (fun p hp' q hq _ => count_le N (Nat.mul_pos (hp p hp').pos (hp q hq).pos))
  simp only [mul_one] at h
  have he (n : ℕ) : (mark P n - 1) ^ 2 = mark P n ^ 2 - 2 * mark P n + 1 := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hN : ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) = N := by simp
  rw [hN, add_div, mul_div_assoc]
  linarith only [h, mark_sum_lower hp hm N]

variable {S : Finset ℕ} {X c : ℝ} {a : Word} {H : ℕ} {W : Waves}

/-- Harmonic mean-square deviation on the initial support. -/
theorem harmonic_variance (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P)
    (hx : 0 < X) (hc : (P.card : ℝ) ≤ X)
    (hs : ∀ n ∈ S, X ≤ (n : ℝ) * 2 ∧ (n : ℝ) ≤ X * 2) :
    ∑ n ∈ S, (mark P n - 1) ^ 2 / (n : ℝ) ≤ 8 / mass P := by
  have hsub : S ⊆ Finset.Icc 1 ⌊X * 2⌋₊ := by
    intro n hn
    have hp' : (0 : ℝ) < n := by linarith [(hs n hn).1]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hp', Nat.le_floor (hs n hn).2⟩
  calc
    _ ≤ ∑ n ∈ S, (2 / X) * (mark P n - 1) ^ 2 := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hp' : (0 : ℝ) < n := by linarith [(hs n hn).1]
      rw [← mul_one_div, mul_comm (2 / X)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ hp' hx).mpr (by linarith [(hs n hn).1])) (sq_nonneg _)
    _ ≤ (2 / X) * (((↑⌊X * 2⌋₊:ℝ) + 2 * P.card) / mass P) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
          (mark_variance hp hm _)) (by positivity)
    _ ≤ _ := by
      have hfloor := Nat.floor_le (by positivity : 0 ≤ X * 2)
      field_simp
      rw [mul_comm X 2] at hfloor
      linarith

theorem weighted_error {u v : ℕ → ℝ} {M : ℝ} (hc : 0 < c)
    (hu : ∑ n ∈ S, u n ^ 2 / (n : ℝ) ≤ 6)
    (hv : ∑ n ∈ S, v n ^ 2 / (n : ℝ) ≤ 8 / M)
    (hm : 0 < M) (hb : 1000 ≤ M * c ^ 2) :
    ∑ n ∈ S, |u n| * |v n| / (n : ℝ) ≤ c / 4 := by
  have hs : (∑ n ∈ S, |u n| * |v n| / (n : ℝ)) ^ 2 ≤
      (∑ n ∈ S, u n ^ 2 / (n : ℝ)) * ∑ n ∈ S, v n ^ 2 / (n : ℝ) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
      (fun _ _ => by positivity) ?_
    intro n _
    rw [div_pow, mul_pow, sq_abs, sq_abs, div_mul_div_comm, sq (n : ℝ)]
  have h₁ := hs.trans (mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
  have h₂ : 6 * (8 / M) ≤ (c / 4) ^ 2 := by
    field_simp
    linarith
  nlinarith only [hc, h₁, h₂]

private theorem point_error (P Q : Finset ℕ) {n : ℕ} (hn : 0 < n) (ha : ‖a n‖ ≤ 1) :
    ‖plain n * conj (a n) / (n : ℂ) - fixed P Q n * conj (a n) / (n : ℂ)‖ ≤
      |mark P n - 1|/(n : ℝ) + |mark P n| * |mark Q n - 1|/(n : ℝ) := by
  have hL : ‖plain n‖ = 1 := by
    rw [plain, Complex.norm_real, Real.norm_eq_abs]
    nlinarith only [abs_nonneg (L n), sq_abs (L n), L_sq hn]
  have he : plain n - fixed P Q n =
      -plain n * (((mark P n - 1 + mark P n * (mark Q n - 1)) : ℝ) : ℂ) := by
    unfold plain fixed
    push_cast
    ring
  rw [← sub_div, ← sub_mul, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast,
    he, norm_mul, norm_neg, hL, one_mul, Complex.norm_real, Real.norm_eq_abs, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (mul_le_of_le_one_right (abs_nonneg _) ha).trans ?_
  simpa only [abs_mul] using abs_add_le (mark P n - 1) (mark P n * (mark Q n - 1))

/-- Quantitative cost of inserting both fixed marks. -/
theorem insertion_error (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hm : 2 ≤ mass P) (hn : 2 ≤ mass Q) (hx : 0 < X)
    (hp' : (P.card : ℝ) ≤ X) (hq' : (Q.card : ℝ) ≤ X)
    (hc : 0 < c) (h₁ : 1000 ≤ mass P * c ^ 2) (h₂ : 1000 ≤ mass Q * c ^ 2)
    (hs : InWindow X 1 a) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ‖ip plain a - ip (fixed P Q) a‖ ≤ c / 2 := by
  classical
  let T := (show (Function.support a).Finite from hs.finite).toFinset
  have ht (n : ℕ) : n ∈ T ↔ a n ≠ 0 := by simp [T]
  have hr (n : ℕ) (h : n ∈ T) : X ≤ (n : ℝ) * 2 ∧ (n : ℝ) ≤ X * 2 := by
    simpa using hs n ((ht n).mp h)
  have hw : Window T 4 := by
    constructor
    · intro n h
      have : 0 < (n : ℝ) := by linarith [(hr n h).1]
      exact_mod_cast this
    · intro n h m h'
      have : (n : ℝ) ≤ 4 * m := by linarith [(hr n h).2, (hr m h').1]
      exact_mod_cast this
  have fip (f : Word) : ip f a = ∑ n ∈ T, f n * conj (a n) / (n : ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    have hz : a n = 0 := by by_contra h; exact hn ((ht n).mpr h)
    simp [hz]
  have hpm : 0 < mass P := by linarith
  have hqm : 0 < mass Q := by linarith
  have hfirst : ∑ n ∈ T, |mark P n - 1|/(n : ℝ) ≤ c / 4 := by
    have hu : ∑ n ∈ T, (1 : ℝ) ^ 2 / (n : ℝ) ≤ 6 := by
      have hh := hw.harmonic
      norm_num at hh
      simpa only [one_pow] using
        ((show ∑ n ∈ T, 1 / (n : ℝ) ≤ 4 by simpa using hh).trans (show (4 : ℝ) ≤ 6 by norm_num))
    simpa using weighted_error (u := fun _ => 1) (v := fun n => mark P n - 1) hc hu
      (harmonic_variance hp hpm hx hp' hr) hpm h₁
  have hsecond : ∑ n ∈ T, |mark P n| * |mark Q n - 1|/(n : ℝ) ≤ c / 4 := by
    have hu := hw.mark_sq_le hp hm
    norm_num at hu
    exact weighted_error (u := mark P) (v := fun n => mark Q n - 1) hc hu
      (harmonic_variance hq hqm hx hq' hr) hqm h₂
  rw [fip, fip, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n h =>
    point_error P Q (hw.positive n h) (ha n)).trans
      (by rw [Finset.sum_add_distrib]; linarith))

/-- Transfer of a positive initial supremum. No maximizer is required. -/
theorem insert_marks (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hm : 2 ≤ mass P) (hn : 2 ≤ mass Q) (hx : 0 < X)
    (hp' : (P.card : ℝ) ≤ X) (hq' : (Q.card : ℝ) ≤ X)
    (hc : 0 < c) (h₁ : 1000 ≤ mass P * c ^ 2) (h₂ : 1000 ≤ mass Q * c ^ 2)
    (hH : 0 < H) (hstart : c ≤ best W plain X H 1) :
    c / 2 ≤ best W (fixed P Q) X H 1 := by
  have ht : best W plain X H 1 ≤ best W (fixed P Q) X H 1 + c / 2 := by
    apply best_le
    intro a ha hk
    have hb := insertion_error hp hq hm hn hx hp' hq' hc h₁ h₂ ha (hk.bound hH)
    have hr := (Complex.re_le_norm _).trans hb
    rw [Complex.sub_re] at hr
    linarith [ip_le_best (f := fixed P Q) hH ha hk]
  linarith

end Chowla.Ladder

end

open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic

variable {X h H : ℕ} {W : Waves} {a f : Word} {A : ℕ → Word} {k c : ℝ}

/-- A test is zero away from its specified sliding interval. -/
def On (u h : ℕ) (a : Word) : Prop := ∀ n, a n ≠ 0 → u ≤ n ∧ n < u + h

/-- Witnesses for a large mean of local correlations. -/
structure SlidingTests (W : Waves) (X h : ℕ) (A : ℕ → Word) : Prop where
  wave : ∀ u ∈ Finset.Ico X (2 * X), A u ∈ W.atoms
  supp : ∀ u ∈ Finset.Ico X (2 * X), On u h (A u)

/-- Sum of contributions from a dyadic interval of starting points. -/
def combined (X : ℕ) (A : ℕ → Word) : Word :=
  ∑ u ∈ Finset.Ico X (2 * X), A u

theorem scaled_sum {ι : Type*} {b : ι → Word} (s : Finset ι)
    (hb : ∀ i ∈ s, W.Scaled 1 (b i)) :
    W.Scaled s.card (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Waves.Scaled.zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_comm (s.card : ℝ)]
    exact (hb i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj)) zero_le_one (by positivity)

namespace SlidingTests

variable (D : SlidingTests W X h A)
include D

theorem supported (_hx : 0 < X) (hh : h ≤ X) (n : ℕ) (hn : combined X A n ≠ 0) :
    X ≤ n ∧ n ≤ 3 * X := by
  have ht : ∃ u ∈ Finset.Ico X (2 * X), A u n ≠ 0 := by
    by_contra! h
    apply hn
    rw [combined, Finset.sum_apply]
    exact Finset.sum_eq_zero h
  obtain ⟨u, hu, ha⟩ := ht
  obtain ⟨h₁, h₂⟩ := D.supp u hu n ha
  obtain ⟨h₃, h₄⟩ := Finset.mem_Ico.mp hu
  omega

theorem aligned (hx : 0 < X) (hh : h ≤ X) (hs : H ≤ h) :
    W.Aligned H (2 * (h : ℝ)) (combined X A) where
  nonneg := by positivity
  at_zero := by
    by_contra h
    exact hx.not_ge (D.supported hx hh 0 h).1
  read i := by
    let S := Finset.Ico X (2 * X)
    let T := S.filter (fun u => u ≤ (i + 1) * H ∧ i * H < u + h)
    have hsub : T ⊆ Finset.Ioc (i * H - h) ((i + 1) * H) := by
      intro u hu
      obtain ⟨hu, h₁, h₂⟩ := Finset.mem_filter.mp hu
      have h₃ := (Finset.mem_Ico.mp hu).1
      exact Finset.mem_Ioc.mpr ⟨by omega, h₁⟩
    have hc : T.card ≤ 2 * h := by
      have hb := Finset.card_le_card hsub
      rw [Nat.card_Ioc, Nat.add_mul, one_mul] at hb
      omega
    let b (u : ℕ) := cut (i * H) ((i + 1) * H) (A u)
    have he : cut (i * H) ((i + 1) * H) (combined X A) = ∑ u ∈ T, b u := by
      funext n
      rw [Finset.sum_apply]
      by_cases hn : i * H < n ∧ n ≤ (i + 1) * H
      · simp only [combined, b, cut, ite_eq_left hn, Finset.sum_apply]
        symm
        apply Finset.sum_subset (show T ⊆ S from Finset.filter_subset ..)
        intro u hu hu'
        by_contra hne
        obtain ⟨hl, hr⟩ := D.supp u hu n hne
        exact hu' (Finset.mem_filter.mpr ⟨hu, hl.trans hn.2, hn.1.trans hr⟩)
      · simp only [b, cut, ite_eq_right hn, Finset.sum_const_zero]
    rw [he]
    exact (scaled_sum T (fun u hu =>
      (Waves.Scaled.atom (D.wave u (Finset.mem_filter.mp hu).1)).restrict _ _)).mono
        (by positivity) (by exact_mod_cast hc)

end SlidingTests

/-- A finite sum of cuts realizing the multiplier n exactly. -/
def tapered (X : ℕ) (a : Word) : Word :=
  ∑ i ∈ Finset.range (3 * X), cut i (3 * X) a

theorem tapered_eq {n : ℕ} (hn : n ≤ 3 * X) :
    tapered X a n = (n : ℂ) * a n := by
  rw [tapered, Finset.sum_apply]
  simp only [cut, hn, and_true]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (3 * X)).filter (fun i => i < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hf, nsmul_eq_mul]

theorem tapered_zero {n : ℕ} (hn : 3 * X < n) :
    tapered X a n = 0 := by
  simp [tapered, Finset.sum_apply, cut, hn.not_ge]

theorem tapered_aligned (ha : W.Aligned H k a) :
    W.Aligned H (3 * (X : ℝ) * k) (tapered X a) := by
  have ht := Waves.Aligned.sum (w := fun _ => k)
    (v := fun i => cut i (3 * X) a) (Finset.range (3 * X)) (fun i _ => ha.cut_mem i (3 * X))
  simpa [tapered, nsmul_eq_mul] using ht

theorem tapered_supported (D : SlidingTests W X h A) (hx : 0 < X) (hh : h ≤ X) :
    InWindow (2 * (X : ℝ)) 1 (tapered X (combined X A)) := by
  intro n hn
  have hu : n ≤ 3 * X := le_of_not_gt fun h => hn (tapered_zero h)
  have ha : combined X A n ≠ 0 := by
    intro hz
    exact hn (by rw [tapered_eq hu, hz, mul_zero])
  have hl := (D.supported hx hh n ha).1
  have hl' : (X : ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n : ℝ) ≤ 3 * X := by exact_mod_cast hu
  rw [Real.rpow_one]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) X]

theorem sliding_identity (D : SlidingTests W X h A) (_hx : 0 < X) (hh : h ≤ X) (f : Word) :
    ip f (tapered X (combined X A)) =
      ∑ u ∈ Finset.Ico X (2 * X), corr f (A u) (Finset.Ico u (u + h)) := by
  let S := Finset.Icc 1 (3 * X)
  calc
    _ = ∑ n ∈ S, f n * conj (tapered X (combined X A) n) / (n : ℂ) := by
      refine tsum_eq_sum fun n hn => ?_
      by_cases hu : n ≤ 3 * X
      · have hz : n = 0 := by
          by_contra hne
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, hu⟩)
        simp [hz]
      · simp [tapered_zero (lt_of_not_ge hu)]
    _ = ∑ n ∈ S, f n * conj (combined X A n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hl
      rw [tapered_eq hu, map_mul, Complex.conj_natCast]
      field_simp
    _ = ∑ u ∈ Finset.Ico X (2 * X), ∑ n ∈ S, f n * conj (A u n) := by
      simp only [combined, Finset.sum_apply, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hsub : Finset.Ico u (u + h) ⊆ S := by
        intro n hn
        obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hn
        obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hu
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      symm
      refine Finset.sum_subset hsub fun n _ hn => ?_
      have hz : A u n = 0 := by
        by_contra hne
        exact hn (Finset.mem_Ico.mpr (D.supp u hu n hne))
      simp [hz]

theorem initial_best (D : SlidingTests W X h A) (hx : 0 < X) (hh : h ≤ X) (hH : 0 < H)
    (hs : H ≤ h) (hstart : c * X * h ≤
      (∑ u ∈ Finset.Ico X (2 * X), corr f (A u) (Finset.Ico u (u + h))).re) :
    c / 6 ≤ best W f (2 * (X : ℝ)) H 1 := by
  have he := ip_le_cost_mul_best (f := f) hH (tapered_supported D hx hh)
    (tapered_aligned (D.aligned hx hh hs))
  rw [sliding_identity D hx hh] at he
  have hh' : 0 < h := hH.trans_le hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X : ℝ) * h)
  linarith

/-- Rotation by a constant phase is allowed in the family of waves. -/
def Phased (W : Waves) : Prop :=
  ∀ (a : Word), a ∈ W.atoms → ∀ t : ℂ, ‖t‖ = 1 → (t • a) ∈ W.atoms

private def phase (v : ℂ) : ℂ := if v = 0 then 1 else v / (‖v‖:ℂ)

private theorem phase_unit (v : ℂ) : ‖phase v‖ = 1 := by
  by_cases hv : v = 0
  · simp [phase, hv]
  · rw [phase, ite_eq_right hv, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hv)]

private theorem phase_real (v : ℂ) : conj (phase v) * v = (‖v‖:ℂ) := by
  by_cases hv : v = 0
  · simp [phase, hv]
  · have h : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    rw [phase, ite_eq_right hv, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      mul_comm (conj v), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp

theorem initial_of_norm (D : SlidingTests W X h A) (hphase : Phased W)
    (hx : 0 < X) (hh : h ≤ X) (hH : 0 < H) (hs : H ≤ h)
    (hstart : c * X * h ≤
      ∑ u ∈ Finset.Ico X (2 * X), ‖corr f (A u) (Finset.Ico u (u + h))‖) :
    c / 6 ≤ best W f (2 * (X : ℝ)) H 1 := by
  let v (u : ℕ) := corr f (A u) (Finset.Ico u (u + h))
  let B (u : ℕ) := phase (v u) • A u
  have hB : SlidingTests W X h B := by
    refine ⟨fun u hu => hphase _ (D.wave u hu) _ (phase_unit _), ?_⟩
    intro u hu n hn
    exact D.supp u hu n fun hz => hn (by simp [B, hz])
  have he (u : ℕ) : corr f (B u) (Finset.Ico u (u + h)) = (‖v u‖:ℂ) := by
    rw [← phase_real]
    unfold B
    change _ = _ * corr f (A u) (Finset.Ico u (u + h))
    unfold corr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  apply initial_best hB hx hh hH hs
  simpa only [he, Complex.re_sum, Complex.ofReal_re] using hstart

end Chowla.Ladder
