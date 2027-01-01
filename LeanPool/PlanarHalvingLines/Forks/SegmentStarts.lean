/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Steps

/-! # Lifting telescoping bounds to segment starts -/

@[expose] public section

namespace Halving.Forks

theorem telescope (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ih]
    ring

open Finset Real

namespace NodeTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : NodeTree ι) (s : Finset ι → ℝ) (κ : ℝ)

/-- The filtered set `(Finset.range T.D).filter (fun a => T.st s κ i a = a)` used by `NodeTree`. -/
noncomputable def starts (i : ι) : Finset ℕ := (Finset.range T.D).filter (fun a => T.st s κ i a = a)
theorem sum_by_starts (i : ι) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.range T.D, F n = ∑ a ∈ T.starts s κ i, ∑ n ∈ Finset.Ico a (T.ex s κ i a), F n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := T.st s κ i) (t := T.starts s κ i)]
  · apply Finset.sum_congr rfl
    intro a ha
    simp only [starts, Finset.mem_filter, Finset.mem_range] at ha
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ((T.seg_iff s κ ha.2 ha.1)).symm
  · intro n hn
    rw [Finset.mem_range] at hn
    obtain ⟨h1, _, _, h4⟩ := T.seg_of_lt s κ (i := i) hn
    simp only [starts, Finset.mem_filter, Finset.mem_range]
    exact ⟨h4, h1⟩

theorem sum_over_starts (X : ι → ℕ → ℝ) :
    ∑ i, ∑ a ∈ T.starts s κ i, X i a =
      ∑ a ∈ Finset.range T.D, ∑ i ∈ Finset.univ.filter (fun i => T.st s κ i a = a), X i a := by
  apply Finset.sum_comm'
  intro i a
  simp [starts, and_comm]

theorem lift_starts (X Y : ι → ℕ → ℝ)
    (h : ∀ a i0, T.st s κ i0 a = a → a < T.D →
      ∑ i ∈ T.node a i0, X i a ≤ ∑ i ∈ T.node a i0, Y i a) :
    ∑ i, ∑ a ∈ T.starts s κ i, X i a ≤ ∑ i, ∑ a ∈ T.starts s κ i, Y i a := by
  rw [sum_over_starts, sum_over_starts]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mem_range] at ha
  have hcl : ∀ i ∈ Finset.univ.filter (fun i => T.st s κ i a = a), ∀ j ∈ T.node a i,
      j ∈ Finset.univ.filter (fun i => T.st s κ i a = a) := by
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [T.st_congr s κ hj a le_rfl, hi]
  rw [T.sum_group _ hcl, T.sum_group _ hcl]
  apply Finset.sum_le_sum
  intro W hW
  obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hW
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0
  exact h a i0 hi0 ha

theorem start_mem {i : ι} {a : ℕ} (ha : a ∈ T.starts s κ i) : T.st s κ i a = a ∧ a < T.D := by
  simp only [starts, Finset.mem_filter, Finset.mem_range] at ha
  exact ⟨ha.2, ha.1⟩

theorem sum_inc (i : ι) : ∑ n ∈ Finset.range T.D, T.inc n i = Real.log (Fintype.card ι) := by
  have : ∀ n ∈ Finset.range T.D, T.inc n i =
      Real.log ((T.node n i).card : ℝ) - Real.log ((T.node (n + 1) i).card : ℝ) := by
    intro n _
    unfold inc
    rw [Real.log_div (by exact_mod_cast (T.node_card_pos n i).ne')
      (by exact_mod_cast (T.node_card_pos (n + 1) i).ne')]
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub' (fun n => Real.log ((T.node n i).card : ℝ))]
  rw [T.node_zero, T.node_D]
  simp

end NodeTree

namespace NodeTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : NodeTree ι) (s : Finset ι → ℝ) (κ : ℝ)

/-- The udrop given by `vdrop s (T.node a i) (T.exitNode s κ a i)`. -/
noncomputable def udrop (i : ι) (a : ℕ) : ℝ := vdrop s (T.node a i) (T.exitNode s κ a i)
/-- The sum over `i` of `∑ n ∈ Finset.range T.D, (if T.rare l n i then T.inc n i else 0)`. -/
noncomputable def rareSum (l : ℝ) : ℝ :=
  ∑ i, ∑ n ∈ Finset.range T.D, (if T.rare l n i then T.inc n i else 0)

theorem seg_inc (i : ι) {a : ℕ} (haD : a < T.D) :
    ∑ n ∈ Finset.Ico a (T.ex s κ i a), T.inc n i =
      Real.log (((T.node a i).card : ℝ) / (T.exitNode s κ a i).card) := by
  have : ∀ n ∈ Finset.Ico a (T.ex s κ i a), T.inc n i =
      Real.log ((T.node n i).card : ℝ) - Real.log ((T.node (n + 1) i).card : ℝ) := by
    intro n _
    unfold inc
    rw [Real.log_div (by exact_mod_cast (T.node_card_pos n i).ne')
      (by exact_mod_cast (T.node_card_pos (n + 1) i).ne')]
  rw [Finset.sum_congr rfl this, telescope (fun n => Real.log ((T.node n i).card : ℝ))
    (T.lt_ex s κ haD).le, Real.log_div (by exact_mod_cast (T.node_card_pos _ _).ne')
    (by exact_mod_cast (T.node_card_pos _ _).ne')]
  rfl

end NodeTree

namespace NodeTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : NodeTree ι) (s : Finset ι → ℝ) (κ : ℝ)

section leaf

variable {b : ℝ}

theorem s_pos (hb : 0 < b) (hs2b : ∀ n i, 2 * b ≤ s (T.node n i))
    (_hmono : ∀ n i, s (T.node (n + 1) i) ≤ s (T.node n i))
    (n : ℕ) (i : ι) : 0 < s (T.node n i) := by linarith [hs2b n i]

theorem s_anti (_hb : 0 < b) (_hs2b : ∀ n i, 2 * b ≤ s (T.node n i))
    (hmono : ∀ n i, s (T.node (n + 1) i) ≤ s (T.node n i))
    (i : ι) {n n' : ℕ} (h : n ≤ n') : s (T.node n' i) ≤ s (T.node n i) := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (hmono m i).trans ih

variable (hb : 0 < b) (hs2b : ∀ n i, 2 * b ≤ s (T.node n i))
  (hmono : ∀ n i, s (T.node (n + 1) i) ≤ s (T.node n i))
include hb hs2b hmono

theorem udrop_nonneg (i : ι) {a : ℕ} (ha : a ∈ T.starts s κ i) : 0 ≤ T.udrop s κ i a := by
  have hD := (T.start_mem s κ ha).2
  unfold udrop vdrop exitNode
  apply Real.log_nonneg
  rw [le_div_iff₀ (T.s_pos s hb hs2b hmono _ _), one_mul]
  exact T.s_anti s hb hs2b hmono i (T.lt_ex s κ hD).le

theorem small_starts (_hκ : 0 < κ) (i : ι) :
    ((T.starts s κ i).filter (fun a => T.udrop s κ i a < κ)).card ≤ 1 := by
  have hpos := T.s_pos s hb hs2b hmono
  have hD : ∀ a ∈ (T.starts s κ i).filter (fun a => T.udrop s κ i a < κ), T.ex s κ i a = T.D := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨hst, haD⟩ := T.start_mem s κ ha.1
    by_contra hne
    have hlt : T.ex s κ i a < T.D := lt_of_le_of_ne (T.ex_le_D s κ haD) hne
    have hd := T.exit_drop s κ hst haD hlt
    have : κ ≤ T.udrop s κ i a := by
      unfold udrop vdrop exitNode
      rw [Real.le_log_iff_exp_le (div_pos (hpos _ _) (hpos _ _)), le_div_iff₀ (hpos _ _)]
      have h3 := mul_le_mul_of_nonneg_left hd (Real.exp_pos κ).le
      calc Real.exp κ * s (T.node (T.ex s κ i a) i)
          ≤ Real.exp κ * (Real.exp (-κ) * s (T.node a i)) := h3
        _ = s (T.node a i) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith [ha.2]
  rw [Finset.card_le_one]
  intro a ha a' ha'
  have e1 := hD a ha
  have e2 := hD a' ha'
  rw [Finset.mem_filter] at ha ha'
  obtain ⟨hst, haD⟩ := T.start_mem s κ ha.1
  obtain ⟨hst', haD'⟩ := T.start_mem s κ ha'.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := T.st_in_seg s κ hst haD a' h.le (by rw [e1]; exact haD')
    rw [hst'] at this; omega
  · have := T.st_in_seg s κ hst' haD' a h.le (by rw [e2]; exact haD)
    rw [hst] at this; omega

theorem starts_card (hκ : 0 < κ) (i : ι) :
    κ * ((T.starts s κ i).card : ℝ) ≤ κ + ∑ a ∈ T.starts s κ i, T.udrop s κ i a := by
  have hsm := T.small_starts s κ hb hs2b hmono hκ i
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := T.starts s κ i) (fun a => T.udrop s κ i a < κ)
  have hbig : κ * (((T.starts s κ i).filter (fun a => ¬ T.udrop s κ i a < κ)).card : ℝ)
      ≤ ∑ a ∈ T.starts s κ i, T.udrop s κ i a := by
    calc κ * (((T.starts s κ i).filter (fun a => ¬ T.udrop s κ i a < κ)).card : ℝ)
        = ∑ a ∈ (T.starts s κ i).filter (fun a => ¬ T.udrop s κ i a < κ), κ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ (T.starts s κ i).filter (fun a => ¬ T.udrop s κ i a < κ), T.udrop s κ i a := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_filter] at ha
          exact not_lt.mp ha.2
      _ ≤ ∑ a ∈ T.starts s κ i, T.udrop s κ i a := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro a ha _
          exact T.udrop_nonneg s κ hb hs2b hmono i ha
  have : ((T.starts s κ i).card : ℝ) = ((T.starts s κ i).filter (fun a => T.udrop s κ i a < κ)).card
      + ((T.starts s κ i).filter (fun a => ¬ T.udrop s κ i a < κ)).card := by
    exact_mod_cast hsplit.symm
  have h1 : (((T.starts s κ i).filter (fun a => T.udrop s κ i a < κ)).card : ℝ) ≤ 1 := by
    exact_mod_cast hsm
  rw [this, mul_add]
  nlinarith

end leaf

end NodeTree

end Halving.Forks
