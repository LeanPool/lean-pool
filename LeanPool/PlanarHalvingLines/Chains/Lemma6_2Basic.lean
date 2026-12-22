/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Dyadic ranges and entropy sums for chain families -/

@[expose] public section

namespace Halving
namespace Lemma62

open Finset Real

/-- The dyadic range given by `(decide (0 < z), Int.log 2 |z|)`. -/
noncomputable def dyadicRange (z : ℝ) : Bool × ℤ := (decide (0 < z), Int.log 2 |z|)

theorem gibbs {ι : Type*} [Fintype ι] (P w : ι → ℝ) (hP0 : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1)
    (hw0 : ∀ i, 0 ≤ w i) (hpos : ∀ i, 0 < P i → 0 < w i) {W : ℝ} (hW : 0 < W)
    (hsum : ∑ i, w i ≤ W) :
    ∑ i, P i * logb 2 (w i) ≤ ∑ i, P i * logb 2 (P i) + logb 2 W := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ i, P i * Real.log (w i) ≤
      P i * Real.log (P i) + P i * Real.log W + (w i / W - P i) := by
    intro i
    rcases (hP0 i).eq_or_lt with h | h
    · rw [← h]
      simp only [zero_mul, add_zero, sub_zero, zero_add]
      exact div_nonneg (hw0 i) hW.le
    · have hw := hpos i h
      have h1 := Real.log_le_sub_one_of_pos (show 0 < w i / (W * P i) by positivity)
      rw [Real.log_div hw.ne' (by positivity), Real.log_mul hW.ne' h.ne'] at h1
      have h2 : P i * (w i / (W * P i) - 1) = w i / W - P i := by
        field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 h.le
      rw [h2] at h3
      nlinarith
  have hs : ∑ i, P i * Real.log (w i) ≤ ∑ i, P i * Real.log (P i) + Real.log W := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => key i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hP1, ← Finset.sum_div] at h1
    have h3 : (∑ i, w i) / W ≤ 1 := (div_le_one hW).2 hsum
    linarith
  have e1 : ∀ x : ℝ, logb 2 x = Real.log x / Real.log 2 := fun x => rfl
  simp only [e1, mul_div_assoc']
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  exact div_le_div_of_nonneg_right hs hl2.le

section groups

variable {n : ℕ} (m : Fin n → ℝ)

/-- The sum over `J' ∈ univ.filter (· ≤ J)` of `m J'`. -/
noncomputable def psum (J : Fin n) : ℝ := ∑ J' ∈ univ.filter (· ≤ J), m J'

theorem psum_mono (hm : ∀ J, 0 ≤ m J) {J J' : Fin n} (h : J ≤ J') : psum m J ≤ psum m J' :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.trans h)
    (fun x _ _ => hm x)

theorem psum_nonneg (hm : ∀ J, 0 ≤ m J) (J : Fin n) : 0 ≤ psum m J :=
  Finset.sum_nonneg fun x _ => hm x

theorem psum_le_total (hm : ∀ J, 0 ≤ m J) (J : Fin n) : psum m J ≤ ∑ J, m J :=
  Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hm x)

theorem psum_eq (J : Fin n) : psum m J = ∑ J' ∈ univ.filter (· < J), m J' + m J := by
  unfold psum
  have : univ.filter (· ≤ J) = insert J (univ.filter (· < J)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    exact le_iff_eq_or_lt
  rw [this, sum_insert (by simp), add_comm]

/-- The sum over `J ∈ univ.filter (fun J => psum m J < c)` of `m J`. -/
noncomputable def tsum' (c : ℝ) : ℝ := ∑ J ∈ univ.filter (fun J => psum m J < c), m J

theorem tsum'_le (hm : ∀ J, 0 ≤ m J) {c : ℝ} (hc : 0 ≤ c) : tsum' m c ≤ c := by
  unfold tsum'
  set D := univ.filter (fun J => psum m J < c) with hDdef
  rcases D.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    exact hc
  · have hJ1 : D.max' h ∈ D := D.max'_mem h
    have hJ1' : psum m (D.max' h) < c := by
      simpa only [hDdef, mem_filter, mem_univ, true_and] using hJ1
    have hD : D = univ.filter (· ≤ D.max' h) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hx
        exact D.le_max' x hx
      · intro hx
        simp only [hDdef, mem_filter, mem_univ, true_and]
        exact lt_of_le_of_lt (psum_mono m hm hx) hJ1'
    rw [hD]
    exact hJ1'.le

theorem le_tsum' (hm : ∀ J, 0 ≤ m J) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ J, m J ≤ ε) {c : ℝ}
    (hc : c ≤ ∑ J, m J) : c - ε ≤ tsum' m c := by
  unfold tsum'
  set E := univ.filter (fun J => c ≤ psum m J) with hEdef
  rcases E.eq_empty_or_nonempty with h | h
  · have hall : univ.filter (fun J => psum m J < c) = univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, iff_true]
      by_contra hx
      push Not at hx
      have : x ∈ E := by simp only [hEdef, mem_filter, mem_univ, true_and]; exact hx
      rw [h] at this
      simp at this
    rw [hall]
    linarith
  · have hJ0 : E.min' h ∈ E := E.min'_mem h
    have hJ0' : c ≤ psum m (E.min' h) := by
      simpa only [hEdef, mem_filter, mem_univ, true_and] using hJ0
    have hD : univ.filter (fun J => psum m J < c) = univ.filter (· < E.min' h) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hx
        by_contra hx'
        push Not at hx'
        have := psum_mono m hm hx'
        linarith
      · intro hx
        by_contra hx'
        push Not at hx'
        have hxE : x ∈ E := by simp only [hEdef, mem_filter, mem_univ, true_and]; exact hx'
        have := E.min'_le x hxE
        exact absurd hx (not_lt.2 this)
    rw [hD]
    have := psum_eq m (E.min' h)
    have := hε (E.min' h)
    linarith

/-- The gidx given by `⌊psum m J / (2 * L)⌋₊`. -/
noncomputable def gidx (L : ℝ) (J : Fin n) : ℕ := ⌊psum m J / (2 * L)⌋₊

/-- The gnum given by `⌊(∑ J, m J) / (2 * L)⌋₊`. -/
noncomputable def gnum (L : ℝ) : ℕ := ⌊(∑ J, m J) / (2 * L)⌋₊

theorem gidx_mono (hm : ∀ J, 0 ≤ m J) {L : ℝ} (hL : 0 < L) : Monotone (gidx m L) := by
  intro J J' h
  unfold gidx
  apply Nat.floor_le_floor
  exact div_le_div_of_nonneg_right (psum_mono m hm h) (by linarith)

theorem gidx_lt_of_lt (hm : ∀ J, 0 ≤ m J) {L : ℝ} (hL : 0 < L) {J J' : Fin n}
    (h : gidx m L J < gidx m L J') : J < J' := by
  by_contra h'
  push Not at h'
  exact absurd (gidx_mono m hm hL h') (not_le.2 h)

theorem gidx_eq_iff (hm : ∀ J, 0 ≤ m J) {L : ℝ} (hL : 0 < L) (J : Fin n) (k : ℕ) :
    gidx m L J = k ↔ 2 * L * k ≤ psum m J ∧ psum m J < 2 * L * (k + 1) := by
  unfold gidx
  rw [Nat.floor_eq_iff (div_nonneg (psum_nonneg m hm J) (by linarith)),
    le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem gnum_le (hm : ∀ J, 0 ≤ m J) {L : ℝ} (hL : 0 < L) :
    2 * L * gnum m L ≤ ∑ J, m J := by
  unfold gnum
  have h := Nat.floor_le (div_nonneg (Finset.sum_nonneg fun J (_ : J ∈ univ) => hm J)
    (by linarith : (0 : ℝ) ≤ 2 * L))
  rw [le_div_iff₀ (by linarith)] at h
  linarith

theorem lt_gnum (L : ℝ) (hL : 0 < L) : ∑ J, m J < 2 * L * (gnum m L + 1) := by
  unfold gnum
  have h := Nat.lt_floor_add_one ((∑ J, m J) / (2 * L))
  rw [div_lt_iff₀ (by linarith)] at h
  linarith

theorem mass_eq (hm : ∀ J, 0 ≤ m J) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ∑ J ∈ univ.filter (fun J => gidx m L J = k), m J =
      tsum' m (2 * L * (k + 1)) - tsum' m (2 * L * k) := by
  unfold tsum'
  have hsub : univ.filter (fun J => psum m J < 2 * L * k) ⊆
      univ.filter (fun J => psum m J < 2 * L * (k + 1)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    nlinarith
  have hsd : univ.filter (fun J => gidx m L J = k) =
      univ.filter (fun J => psum m J < 2 * L * (k + 1)) \
        univ.filter (fun J => psum m J < 2 * L * k) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, gidx_eq_iff m hm hL, not_lt]
    tauto
  rw [hsd, eq_sub_iff_add_eq, sum_sdiff hsub]

theorem mass_ge (hm : ∀ J, 0 ≤ m J) {ε L : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ J, m J ≤ ε) (hεL : ε ≤ L)
    (hL : 0 < L) {k : ℕ} (hk : k < gnum m L) :
    L ≤ ∑ J ∈ univ.filter (fun J => gidx m L J = k), m J := by
  rw [mass_eq m hm hL]
  have hk' : ((k : ℝ) + 1) ≤ gnum m L := by exact_mod_cast hk
  have h1 := le_tsum' m hm hε0 hε (c := 2 * L * (k + 1))
    (le_trans (by nlinarith) (gnum_le m hm hL))
  have h2 := tsum'_le m hm (c := 2 * L * k) (by positivity)
  nlinarith

theorem mass_le (hm : ∀ J, 0 ≤ m J) {ε L : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ J, m J ≤ ε) (hεL : ε ≤ L)
    (hL : 0 < L) (k : ℕ) :
    ∑ J ∈ univ.filter (fun J => gidx m L J = k), m J ≤ 3 * L := by
  by_cases hk : 2 * L * k ≤ ∑ J, m J
  · rw [mass_eq m hm hL]
    have h1 := tsum'_le m hm (c := 2 * L * (k + 1)) (by positivity)
    have h2 := le_tsum' m hm hε0 hε hk
    nlinarith
  · push Not at hk
    have : univ.filter (fun J => gidx m L J = k) = ∅ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, gidx_eq_iff m hm hL, Finset.notMem_empty,
        iff_false, not_and, not_lt]
      intro h
      have := psum_le_total m hm x
      linarith
    rw [this, sum_empty]
    linarith

theorem middle_ge (hm : ∀ J, 0 ≤ m J) {ε L : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ J, m J ≤ ε)
    (hεL : ε ≤ L) (hL : 0 < L) :
    (∑ J, m J) - 7 * L ≤
      ∑ J ∈ univ.filter (fun J => 1 ≤ gidx m L J ∧ gidx m L J + 2 ≤ gnum m L), m J := by
  set M := gnum m L
  have hMle := gnum_le m hm hL
  have hMlt := lt_gnum m L hL
  set c := 2 * L * ((M : ℝ) - 1)
  have h1 : c - ε ≤ tsum' m c := le_tsum' m hm hε0 hε (by simp only [c]; nlinarith)
  have h2 : tsum' m (2 * L) ≤ 2 * L := tsum'_le m hm (by linarith)
  have h3 : tsum' m c ≤ tsum' m (2 * L) +
      ∑ J ∈ univ.filter (fun J => 1 ≤ gidx m L J ∧ gidx m L J + 2 ≤ M), m J := by
    unfold tsum'
    rw [← sum_union_inter]
    have hnn : 0 ≤ ∑ J ∈ univ.filter (fun J => psum m J < 2 * L) ∩
        univ.filter (fun J => 1 ≤ gidx m L J ∧ gidx m L J + 2 ≤ M), m J :=
      Finset.sum_nonneg fun J _ => hm J
    have hsub : univ.filter (fun J => psum m J < c) ⊆
        univ.filter (fun J => psum m J < 2 * L) ∪
          univ.filter (fun J => 1 ≤ gidx m L J ∧ gidx m L J + 2 ≤ M) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
      by_cases hx2 : psum m x < 2 * L
      · exact Or.inl hx2
      · right
        push Not at hx2
        have hp0 := psum_nonneg m hm x
        constructor
        · unfold gidx
          apply Nat.le_floor
          rw [le_div_iff₀ (by linarith)]
          push_cast
          linarith
        · have h4 : (gidx m L x : ℝ) ≤ psum m x / (2 * L) :=
            Nat.floor_le (div_nonneg hp0 (by linarith))
          have h5 : psum m x / (2 * L) < (M : ℝ) - 1 := by
            rw [div_lt_iff₀ (by linarith)]
            simp only [c] at hx
            linarith
          have h6 : (gidx m L x : ℝ) + 1 < M := by linarith
          have h7 : gidx m L x + 1 < M := by exact_mod_cast h6
          omega
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => hm J)
    linarith
  nlinarith

end groups

theorem sum_range_even_odd (F : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, F j =
      ∑ i ∈ range ((N + 1) / 2), F (2 * i) + ∑ i ∈ range (N / 2), F (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : (2 * k) / 2 = k := by omega
      rw [h1, h2, h3, sum_range_succ (fun i => F (2 * i))]
      ring
    · have h1 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h3 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2, h3, sum_range_succ (fun i => F (2 * i + 1))]
      ring

theorem mul_rpow_sub_one {x q : ℝ} (hx : 0 ≤ x) (hq : q ≠ 0) : x * x ^ (q - 1) = x ^ q := by
  conv_rhs => rw [show q = 1 + (q - 1) by ring]
  rw [rpow_add' hx (by simpa using hq), rpow_one]

theorem le_of_rpow_le {X Y C q : ℝ} (hY : 0 ≤ Y) (hC : 0 ≤ C) (hq : 1 ≤ q)
    (h : X ^ q ≤ C * Y ^ q) : X ≤ (1 + C) * Y := by
  have hq0 : q ≠ 0 := (by linarith : (0:ℝ) < q).ne'
  rcases le_or_gt X Y with hXY | hXY
  · nlinarith [mul_nonneg hC hY]
  · have hX0 : 0 < X := lt_of_le_of_lt hY hXY
    rcases hY.eq_or_lt with hY0 | hY0
    · rw [← hY0, zero_rpow hq0, mul_zero] at h
      have := rpow_pos_of_pos hX0 q
      linarith
    · have h1 : X * Y ^ (q - 1) ≤ X * X ^ (q - 1) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow hY hXY.le (by linarith)) hX0.le
      rw [mul_rpow_sub_one hX0.le hq0] at h1
      have h2 : C * Y ^ q = C * Y * Y ^ (q - 1) := by
        rw [mul_assoc, mul_rpow_sub_one hY hq0]
      have hYq : 0 < Y ^ (q - 1) := rpow_pos_of_pos hY0 _
      have h3 : X * Y ^ (q - 1) ≤ C * Y * Y ^ (q - 1) := by linarith
      have h4 : X ≤ C * Y := le_of_mul_le_mul_right h3 hYq
      nlinarith [mul_nonneg hC hY]

theorem max_rpow_le {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (_hq : 0 ≤ q) :
    max x y ^ q ≤ x ^ q + y ^ q := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    linarith [rpow_nonneg hx q]
  · rw [max_eq_left h]
    linarith [rpow_nonneg hy q]

theorem add_rpow_le {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    (x + y) ^ q ≤ 2 ^ q * (x ^ q + y ^ q) := by
  have h1 : x + y ≤ 2 * max x y := by
    have := le_max_left x y
    have := le_max_right x y
    linarith
  calc (x + y) ^ q ≤ (2 * max x y) ^ q := rpow_le_rpow (by linarith) h1 hq
    _ = 2 ^ q * max x y ^ q := mul_rpow (by norm_num) (le_trans hx (le_max_left _ _))
    _ ≤ 2 ^ q * (x ^ q + y ^ q) :=
        mul_le_mul_of_nonneg_left (max_rpow_le hx hy hq) (rpow_nonneg (by norm_num) _)

theorem rpow_le_of_le_thr {w η q : ℝ} (hw : 0 ≤ w) (hη : w ≤ η) (hq : 1 ≤ q) :
    w ^ q ≤ η ^ (q - 1) * w := by
  rw [← mul_rpow_sub_one hw (by linarith : q ≠ 0), mul_comm]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hw hη (by linarith)) hw

end Lemma62
end Halving
