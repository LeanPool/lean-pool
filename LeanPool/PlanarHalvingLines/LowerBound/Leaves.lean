/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.LowerBound.Lemma6_1

/-! # Dispersed leaves and their dyadic slope ranges -/

@[expose] public section

namespace Halving.LowerBound

open Finset Real

/--
The sdyadic range given by `(0 < v ↔ pos = true) ∧ (2 : ℝ) ^ i ≤ |v| ∧ |v| < (2 : ℝ) ^ (i +
1)`.
-/
def SDyadicRange (pos : Bool) (i : ℤ) (v : ℝ) : Prop :=
  (0 < v ↔ pos = true) ∧ (2 : ℝ) ^ i ≤ |v| ∧ |v| < (2 : ℝ) ^ (i + 1)

noncomputable instance (pos : Bool) (i : ℤ) (v : ℝ) : Decidable (SDyadicRange pos i v) := by
  unfold SDyadicRange; infer_instance

/-- The numerical disp hyp used in the lower bound estimate. -/
def DispHyp {Ω : Type*} (pr : Ω → ℝ) (Fs : Finset Ω) (Y : Ω → ℝ) (α u0 : ℝ) : Prop :=
  (∀ ω ∈ Fs, Y ω ≠ 0) ∧ α ≤ ∑ ω ∈ Fs, pr ω ∧
    ∀ (pos : Bool) (i : ℤ), ∑ ω ∈ Fs with SDyadicRange pos i (Y ω), pr ω ≤ (2 : ℝ) ^ (-u0)

section Steps

variable {Ω Hc Jc : Type*} [Fintype Ω] [Fintype Hc] [DecidableEq Hc] [Fintype Jc]
  [DecidableEq Jc]
variable (p : Ω → ℝ) (F : ℕ → Ω → Hc) (J : ℕ → Ω → Jc)

/-- The sum over `ω with F l ω = h` of `p ω`. -/
noncomputable def PH (l : ℕ) (h : Hc) : ℝ := ∑ ω with F l ω = h, p ω
/-- The sum over `ω with F l ω = h ∧ J l ω = j` of `p ω`. -/
noncomputable def PHJ (l : ℕ) (h : Hc) (j : Jc) : ℝ := ∑ ω with F l ω = h ∧ J l ω = j, p ω
/-- The cpr given by `PHJ p F J l h j / PH p F l h`. -/
noncomputable def cpr (l : ℕ) (h : Hc) (j : Jc) : ℝ := PHJ p F J l h j / PH p F l h
/-- The tinfo given by `-logb 2 (cpr p F J l (F l ω) (J l ω))`. -/
noncomputable def tinfo (l : ℕ) (ω : Ω) : ℝ := -logb 2 (cpr p F J l (F l ω) (J l ω))
/-- The sum over `j` of `cpr p F J l h j * (-logb 2 (cpr p F J l h j))`. -/
noncomputable def Ent (l : ℕ) (h : Hc) : ℝ :=
  ∑ j, cpr p F J l h j * (-logb 2 (cpr p F J l h j))

variable {p}

section

omit [Fintype Hc]

lemma PHJ_sum (l : ℕ) (h : Hc) : ∑ j, PHJ p F J l h j = PH p F l h := by
  unfold PHJ PH
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun ω => F l ω = h)) (t := univ)
    (g := J l) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [filter_filter]

omit [Fintype Jc] [DecidableEq Jc] in
lemma PH_nonneg (hp : ∀ ω, 0 ≤ p ω) (l : ℕ) (h : Hc) : 0 ≤ PH p F l h :=
  sum_nonneg fun ω _ => hp ω

omit [Fintype Jc] in
lemma PHJ_nonneg (hp : ∀ ω, 0 ≤ p ω) (l : ℕ) (h : Hc) (j : Jc) : 0 ≤ PHJ p F J l h j :=
  sum_nonneg fun ω _ => hp ω

omit [Fintype Jc] in
lemma cpr_nonneg (hp : ∀ ω, 0 ≤ p ω) (l : ℕ) (h : Hc) (j : Jc) : 0 ≤ cpr p F J l h j :=
  div_nonneg (PHJ_nonneg F J hp l h j) (PH_nonneg F hp l h)

lemma cpr_sum (l : ℕ) (h : Hc) (hpos : 0 < PH p F l h) : ∑ j, cpr p F J l h j = 1 := by
  unfold cpr; rw [← sum_div, PHJ_sum, div_self hpos.ne']

omit [Fintype Jc] in
lemma PH_mul_cpr [Finite Jc] (hp : ∀ ω, 0 ≤ p ω) (l : ℕ) (h : Hc) (j : Jc) :
    PH p F l h * cpr p F J l h j = PHJ p F J l h j := by
  let := Fintype.ofFinite Jc
  rcases (PH_nonneg F hp l h).eq_or_lt with h0 | hpos
  · have : PHJ p F J l h j = 0 := by
      apply le_antisymm _ (PHJ_nonneg F J hp l h j)
      rw [h0, ← PHJ_sum F J l h]
      exact single_le_sum (fun j _ => PHJ_nonneg F J hp l h j) (mem_univ j)
    rw [this, ← h0, zero_mul]
  · unfold cpr; field_simp

lemma cell_sum (hp : ∀ ω, 0 ≤ p ω) (l : ℕ) (h : Hc) (g : Jc → ℝ) :
    ∑ ω with F l ω = h, p ω * g (J l ω) = PH p F l h * ∑ j, cpr p F J l h j * g j := by
  rw [mul_sum]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun ω => F l ω = h)) (t := univ)
    (g := J l) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, PH_mul_cpr F J hp, PHJ, sum_mul, filter_filter]
  refine sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2.2]

end

lemma sum_cells (hp : ∀ ω, 0 ≤ p ω) (l : ℕ) (g : Hc → Jc → ℝ) :
    ∑ ω, p ω * g (F l ω) (J l ω) = ∑ h, PH p F l h * ∑ j, cpr p F J l h j * g h j := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := F l) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun h _ => ?_
  rw [← cell_sum F J hp l h (g h)]
  refine sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2]

lemma sum_PH (_hp : ∀ ω, 0 ≤ p ω) (l : ℕ) : ∑ h, PH p F l h = ∑ ω, p ω := by
  unfold PH
  exact sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := F l) (fun _ _ => mem_univ _) p

variable (p)
variable (rI : ℕ → Hc → ℝ) (rJ : ℕ → Hc → Jc → ℝ)

/-- The cst given by `logb 2 (rI l h / rJ l h j)`. -/
noncomputable def cst (l : ℕ) (h : Hc) (j : Jc) : ℝ := logb 2 (rI l h / rJ l h j)

/-- The sum over `ω` of `p ω * ∑ l ∈ range Lm, cst rI rJ l (F l ω) (J l ω)`. -/
noncomputable def AngCost (Lm : ℕ) : ℝ :=
  ∑ ω, p ω * ∑ l ∈ range Lm, cst rI rJ l (F l ω) (J l ω)

/-- The sum over `ω` of `p ω * ∑ l ∈ range Lm, tinfo p F J l ω`. -/
noncomputable def Etot (Lm : ℕ) : ℝ := ∑ ω, p ω * ∑ l ∈ range Lm, tinfo p F J l ω

open Classical in
/--
The bc given by `α / 4 < ∑ j with (2 : ℝ) ^ (-(c2 * u0 l h)) < cpr p F J l h j, cpr p F J l h
j`.
-/
def Bc (α c2 : ℝ) (u0 : ℕ → Hc → ℝ) (l : ℕ) (h : Hc) : Prop :=
  α / 4 < ∑ j with (2 : ℝ) ^ (-(c2 * u0 l h)) < cpr p F J l h j, cpr p F J l h j
/-- The cond p given by `if F l ω = h then p ω / PH p F l h else 0`. -/
noncomputable def condP (l : ℕ) (h : Hc) (ω : Ω) : ℝ :=
  if F l ω = h then p ω / PH p F l h else 0

/--
The existence condition `∃ (Fs : Finset Ω) (Y : Ω → ℝ), DispHyp (condP p F l h) Fs Y α (u0 l
h)`.
-/
def DispAt (α : ℝ) (u0 : ℕ → Hc → ℝ) (l : ℕ) (h : Hc) : Prop :=
  ∃ (Fs : Finset Ω) (Y : Ω → ℝ), DispHyp (condP p F l h) Fs Y α (u0 l h)

variable {p}

omit [Fintype Hc] in
lemma cell_basic (hp : ∀ ω, 0 ≤ p ω) (q Cq : ℝ) (hq : 0 < q) (hCq : 0 < Cq) (l : ℕ) (h : Hc)
    (hpos : 0 < PH p F l h) (hrI : 0 < rI l h) (hrJ0 : ∀ j, 0 ≤ rJ l h j)
    (hrJ : ∀ j, 0 < cpr p F J l h j → 0 < rJ l h j)
    (h10 : ∑ j with 0 < cpr p F J l h j, rJ l h j ^ q ≤ Cq * rI l h ^ q) :
    (1 / q) * Ent p F J l h - (1 / q) * logb 2 Cq ≤
      ∑ j, cpr p F J l h j * cst rI rJ l h j := by
  set s := univ.filter (fun j => 0 < cpr p F J l h j)
  have hzero : ∀ j ∉ s, cpr p F J l h j = 0 := by
    intro j hj
    simp only [s, mem_filter, mem_univ, true_and, not_lt] at hj
    exact le_antisymm hj (cpr_nonneg F J hp l h j)
  have hs1 : ∑ j ∈ s, cpr p F J l h j = 1 := by
    rw [← cpr_sum F J l h hpos]
    exact sum_subset (subset_univ s) (fun j _ hj => hzero j hj)
  have hc := split_cost s (cpr p F J l h) (rJ l h) (rI l h) Cq q hq hrI hCq
    (fun j _ => cpr_nonneg F J hp l h j) hs1 (fun j _ => hrJ0 j) (fun j _ => hrJ j) h10
  have e1 : ∑ j ∈ s, cpr p F J l h j * (-logb 2 (cpr p F J l h j)) = Ent p F J l h :=
    sum_subset (subset_univ s) (fun j _ hj => by rw [hzero j hj]; simp)
  have e2 : ∑ j ∈ s, cpr p F J l h j * logb 2 (rI l h / rJ l h j) =
      ∑ j, cpr p F J l h j * cst rI rJ l h j :=
    sum_subset (subset_univ s) (fun j _ hj => by rw [hzero j hj]; simp)
  rw [e1, e2] at hc
  exact hc
open Classical in
theorem eq6_3_cells (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω ≤ 1) (Lm : ℕ) (q Cq c3 c5 α c2 : ℝ)
    (hq : 0 < q) (hCq : 1 ≤ Cq) (hc5 : 0 ≤ c5)
    (u0 : ℕ → Hc → ℝ) (good : ℕ → Hc → Prop)
    (h10 : ∀ l < Lm, ∀ h, 0 < PH p F l h → 0 < rI l h ∧ (∀ j, 0 ≤ rJ l h j) ∧
      (∀ j, 0 < cpr p F J l h j → 0 < rJ l h j) ∧
      ∑ j with 0 < cpr p F J l h j, rJ l h j ^ q ≤ Cq * rI l h ^ q)
    (hgood : ∀ l < Lm, ∀ h, 0 < PH p F l h → good l h → DispAt p F α u0 l h)
    (hL5 : ∀ l < Lm, ∀ h, 0 < PH p F l h → good l h → DispAt p F α u0 l h →
      ¬ Bc p F J α c2 u0 l h →
      (1 / q) * Ent p F J l h + c3 * u0 l h - c5 ≤ ∑ j, cpr p F J l h j * cst rI rJ l h j) :
    (1 / q) * Etot p F J Lm - Lm * ((1 / q) * logb 2 Cq + c5)
        + c3 * ∑ l ∈ range Lm, ∑ h,
            (if good l h ∧ ¬ Bc p F J α c2 u0 l h then PH p F l h * u0 l h else 0)
      ≤ AngCost p F J rI rJ Lm := by
  have hlogC : 0 ≤ logb 2 Cq := logb_nonneg (by norm_num) hCq
  have hK : 0 ≤ (1 / q) * logb 2 Cq + c5 := by positivity
  have hA : AngCost p F J rI rJ Lm =
      ∑ l ∈ range Lm, ∑ h, PH p F l h * ∑ j, cpr p F J l h j * cst rI rJ l h j := by
    unfold AngCost
    rw [sum_congr rfl (fun ω _ => mul_sum (range Lm) _ (p ω)), sum_comm]
    exact sum_congr rfl fun l _ => sum_cells F J hp l (cst rI rJ l)
  have hE : Etot p F J Lm = ∑ l ∈ range Lm, ∑ h, PH p F l h * Ent p F J l h := by
    unfold Etot
    rw [sum_congr rfl (fun ω _ => mul_sum (range Lm) _ (p ω)), sum_comm]
    refine sum_congr rfl fun l _ => ?_
    exact sum_cells F J hp l (fun h j => -logb 2 (cpr p F J l h j))
  have hcell : ∀ l ∈ range Lm, ∀ h,
      (1 / q) * (PH p F l h * Ent p F J l h) - PH p F l h * ((1 / q) * logb 2 Cq + c5)
        + c3 * (if good l h ∧ ¬ Bc p F J α c2 u0 l h then PH p F l h * u0 l h else 0)
      ≤ PH p F l h * ∑ j, cpr p F J l h j * cst rI rJ l h j := by
    intro l hl h
    have hl' := mem_range.1 hl
    rcases (PH_nonneg F hp l h).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    obtain ⟨hrI, hrJ0, hrJ, hpow⟩ := h10 l hl' h hpos
    have hb := cell_basic F J rI rJ hp q Cq hq (by linarith) l h hpos hrI hrJ0 hrJ hpow
    split_ifs with hg
    · have h5 := hL5 l hl' h hpos hg.1 (hgood l hl' h hpos hg.1) hg.2
      have : (1 / q) * Ent p F J l h - (1 / q) * logb 2 Cq - c5 + c3 * u0 l h ≤
          ∑ j, cpr p F J l h j * cst rI rJ l h j := by
        have : 0 ≤ (1 / q) * logb 2 Cq := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left this hpos.le
      nlinarith
    · have : (1 / q) * Ent p F J l h - (1 / q) * logb 2 Cq - c5 ≤
          ∑ j, cpr p F J l h j * cst rI rJ l h j := by linarith
      have := mul_le_mul_of_nonneg_left this hpos.le
      nlinarith
  have hsum := sum_le_sum fun l hl => sum_le_sum fun h (_ : h ∈ univ) => hcell l hl h
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul] at hsum
  have hPHsum : ∑ l ∈ range Lm, ∑ h, PH p F l h ≤ Lm := by
    calc ∑ l ∈ range Lm, ∑ h, PH p F l h ≤ ∑ l ∈ range Lm, (1 : ℝ) :=
          sum_le_sum fun l _ => by rw [sum_PH F hp]; exact hp1
      _ = Lm := by simp
  have hLm := mul_le_mul_of_nonneg_right hPHsum hK
  rw [hA, hE]
  linarith

open Classical in
theorem eq6_3_B (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω ≤ 1) (Lm : ℕ) (α c2 ctK : ℝ) (hα : 0 < α)
    (hctK : 0 < ctK) (u0 : ℕ → Hc → ℝ) (a : ℕ → Ω → ℝ) (Ob : ℕ → Hc → Prop)
    (hR : ∀ ω, ∑ l ∈ range Lm, (if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (hthr : ∀ l h, c2 * u0 l h < ctK / 6) :
    ∑ l ∈ range Lm, ∑ h, (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0)
      ≤ (4 / α) * (1 + (6 / ctK) *
          ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) := by
  let Tl : ℕ → Ω → Prop := fun l ω =>
    (2 : ℝ) ^ (-(c2 * u0 l (F l ω))) < cpr p F J l (F l ω) (J l ω)
  have hpoint : ∀ l ω, Ob l (F l ω) → Tl l ω →
      1 ≤ (if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0)
        + (6 / ctK) * max (a l ω - tinfo p F J l ω) 0 := by
    intro l ω hO hT
    have hcp : 0 < cpr p F J l (F l ω) (J l ω) := lt_trans (by positivity) hT
    have ht : tinfo p F J l ω < c2 * u0 l (F l ω) := by
      unfold tinfo
      have := logb_lt_logb (b := 2) (by norm_num) (by positivity) hT
      rw [logb_rpow (by norm_num) (by norm_num)] at this
      linarith
    by_cases hRl : a l ω < ctK / 3
    · rw [ite_eq_left ⟨hO, hRl⟩]
      have : 0 ≤ (6 / ctK) * max (a l ω - tinfo p F J l ω) 0 := by positivity
      linarith
    · rw [ite_eq_right (fun h => hRl h.2), zero_add]
      have h1 : ctK / 3 ≤ a l ω := not_lt.1 hRl
      have h2 := hthr l (F l ω)
      have hm : ctK / 6 ≤ max (a l ω - tinfo p F J l ω) 0 :=
        le_trans (by linarith) (le_max_left _ _)
      calc (1 : ℝ) = (6 / ctK) * (ctK / 6) := by field_simp
        _ ≤ (6 / ctK) * max (a l ω - tinfo p F J l ω) 0 :=
          mul_le_mul_of_nonneg_left hm (by positivity)
  have hseg : ∀ l, (α / 4) * ∑ h, (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0) ≤
      ∑ ω, p ω * (if Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω then (1 : ℝ) else 0) := by
    intro l
    have hreg := sum_cells F J hp l (fun h j =>
      if Ob l h ∧ Bc p F J α c2 u0 l h ∧ (2 : ℝ) ^ (-(c2 * u0 l h)) < cpr p F J l h j
      then (1 : ℝ) else 0)
    simp only [Tl]
    rw [hreg, mul_sum]
    apply sum_le_sum
    intro h _
    by_cases hO : Ob l h
    · by_cases hB : Bc p F J α c2 u0 l h
      · simp only [hO, hB, true_and, ite_true]
        have hB' := hB
        unfold Bc at hB'
        rw [sum_filter] at hB'
        have hPH := PH_nonneg F hp l h
        have e : ∑ j, cpr p F J l h j *
            (if (2 : ℝ) ^ (-(c2 * u0 l h)) < cpr p F J l h j then (1 : ℝ) else 0) =
            ∑ j, (if (2 : ℝ) ^ (-(c2 * u0 l h)) < cpr p F J l h j then cpr p F J l h j else 0) :=
          sum_congr rfl fun j _ => by split_ifs <;> simp
        rw [e, mul_comm]
        exact mul_le_mul_of_nonneg_left hB'.le hPH
      · simp [hO, hB]
    · simp [hO]
  have hsumseg := sum_le_sum fun l (_ : l ∈ range Lm) => hseg l
  rw [← mul_sum] at hsumseg
  have hdom : ∀ ω, ∑ l ∈ range Lm, p ω *
      (if Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω then (1 : ℝ) else 0) ≤
      p ω * (1 + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) := by
    intro ω
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hp ω)
    calc ∑ l ∈ range Lm,
          (if Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω then (1 : ℝ) else 0)
        ≤ ∑ l ∈ range Lm, ((if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0)
            + (6 / ctK) * max (a l ω - tinfo p F J l ω) 0) := by
          apply sum_le_sum
          intro l _
          have hnn : 0 ≤ (6 / ctK) * max (a l ω - tinfo p F J l ω) 0 := by positivity
          have hi : 0 ≤ (if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          by_cases h1 : Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω
          · rw [ite_eq_left h1]; exact hpoint l ω h1.1 h1.2.2
          · rw [ite_eq_right h1]; linarith
      _ = ∑ l ∈ range Lm, (if Ob l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0)
            + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ 1 + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 := by
          linarith [hR ω]
  have hswap : ∑ l ∈ range Lm, ∑ ω, p ω *
      (if Ob l (F l ω) ∧ Bc p F J α c2 u0 l (F l ω) ∧ Tl l ω then (1 : ℝ) else 0) ≤
      ∑ ω, p ω * (1 + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) := by
    rw [sum_comm]; exact sum_le_sum fun ω _ => hdom ω
  have hfin : ∑ ω, p ω * (1 + (6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) ≤
      1 + (6 / ctK) * ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 := by
    simp only [mul_add, mul_one, sum_add_distrib]
    have : ∑ ω, p ω * ((6 / ctK) * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0) =
        (6 / ctK) * ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 := by
      rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
    linarith
  have key : (α / 4) * ∑ l ∈ range Lm, ∑ h,
      (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0)
      ≤ 1 + (6 / ctK) * ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0 :=
    le_trans hsumseg (le_trans hswap hfin)
  have h4 : (0 : ℝ) < α / 4 := by positivity
  calc ∑ l ∈ range Lm, ∑ h, (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0)
      = (4 / α) * ((α / 4) *
          ∑ l ∈ range Lm, ∑ h, (if Ob l h ∧ Bc p F J α c2 u0 l h then PH p F l h else 0)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

open Classical in
theorem eq6_3_D (hp : ∀ ω, 0 ≤ p ω) (Lm : ℕ) (α c2 C Dmax : ℝ) (hC : 0 ≤ C) (hDm0 : 0 ≤ Dmax)
    (Dl : ℕ → Hc → ℝ) (hD0 : ∀ l h, 0 ≤ Dl l h) (hDmax : ∀ l h, Dl l h ≤ Dmax)
    (Oc good : ℕ → Hc → Prop) (eNG PB : ℝ)
    (hNG : ∑ l ∈ range Lm, ∑ h,
      (if Oc l h ∧ ¬ good l h then PH p F l h * Dl l h else 0) ≤ eNG)
    (hPB : ∑ l ∈ range Lm, ∑ h,
      (if Oc l h ∧ Bc p F J α c2 (fun l h => C * Dl l h / 2) l h then PH p F l h else 0) ≤ PB) :
    (C / 2) * (∑ l ∈ range Lm, ∑ h, (if Oc l h then PH p F l h * Dl l h else 0) - eNG - Dmax * PB)
      ≤ ∑ l ∈ range Lm, ∑ h, (if good l h ∧ ¬ Bc p F J α c2 (fun l h => C * Dl l h / 2) l h
          then PH p F l h * (C * Dl l h / 2) else 0) := by
  set B := Bc p F J α c2 (fun l h => C * Dl l h / 2) with hBdef
  have hterm : ∀ l h, (if Oc l h then PH p F l h * Dl l h else 0) ≤
      (if good l h ∧ ¬ B l h then PH p F l h * Dl l h else 0)
        + (if Oc l h ∧ ¬ good l h then PH p F l h * Dl l h else 0)
        + Dmax * (if Oc l h ∧ B l h then PH p F l h else 0) := by
    intro l h
    have hPH := PH_nonneg F hp l h
    have hPD : 0 ≤ PH p F l h * Dl l h := mul_nonneg hPH (hD0 l h)
    have hDm : PH p F l h * Dl l h ≤ Dmax * PH p F l h := by
      rw [mul_comm Dmax]; exact mul_le_mul_of_nonneg_left (hDmax l h) hPH
    have hDm0 : 0 ≤ Dmax := le_trans (hD0 l h) (hDmax l h)
    by_cases hO : Oc l h <;> by_cases hg : good l h <;> by_cases hb : B l h <;>
      simp [hO, hg, hb] <;> nlinarith
  have hsum := sum_le_sum fun l (_ : l ∈ range Lm) => sum_le_sum fun h (_ : h ∈ univ) => hterm l h
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have e : ∑ l ∈ range Lm, ∑ h, (if good l h ∧ ¬ B l h then PH p F l h * (C * Dl l h / 2) else 0)
      = (C / 2) * ∑ l ∈ range Lm, ∑ h, (if good l h ∧ ¬ B l h then PH p F l h * Dl l h else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun h _ => ?_
    split_ifs <;> ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have := mul_le_mul_of_nonneg_left hPB hDm0
  linarith

open Classical in
theorem eq6_3 (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω ≤ 1) (Lm : ℕ) (q Cq c3 c5 α c2 C Dmax ctK : ℝ)
    (hq : 0 < q) (hCq : 1 ≤ Cq) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hC : 0 ≤ C) (hDm0 : 0 ≤ Dmax) (hctK : 0 < ctK) (hthr : c2 * (C * Dmax / 2) < ctK / 6)
    (Dl : ℕ → Hc → ℝ) (hD0 : ∀ l h, 0 ≤ Dl l h) (hDmax : ∀ l h, Dl l h ≤ Dmax)
    (Oc good : ℕ → Hc → Prop) (eNG : ℝ)
    (hNG : ∑ l ∈ range Lm, ∑ h,
      (if Oc l h ∧ ¬ good l h then PH p F l h * Dl l h else 0) ≤ eNG)
    (a : ℕ → Ω → ℝ)
    (hR : ∀ ω, ∑ l ∈ range Lm, (if Oc l (F l ω) ∧ a l ω < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (h10 : ∀ l < Lm, ∀ h, 0 < PH p F l h → 0 < rI l h ∧ (∀ j, 0 ≤ rJ l h j) ∧
      (∀ j, 0 < cpr p F J l h j → 0 < rJ l h j) ∧
      ∑ j with 0 < cpr p F J l h j, rJ l h j ^ q ≤ Cq * rI l h ^ q)
    (hgood : ∀ l < Lm, ∀ h, 0 < PH p F l h → good l h →
      DispAt p F α (fun l h => C * Dl l h / 2) l h)
    (hL5 : ∀ l < Lm, ∀ h, 0 < PH p F l h → good l h →
      DispAt p F α (fun l h => C * Dl l h / 2) l h →
      ¬ Bc p F J α c2 (fun l h => C * Dl l h / 2) l h →
      (1 / q) * Ent p F J l h + c3 * (C * Dl l h / 2) - c5 ≤
        ∑ j, cpr p F J l h j * cst rI rJ l h j) :
    (1 / q) * Etot p F J Lm - Lm * ((1 / q) * logb 2 Cq + c5)
        + c3 * ((C / 2) * (∑ l ∈ range Lm, ∑ h, (if Oc l h then PH p F l h * Dl l h else 0)
            - eNG - Dmax * ((4 / α) * (1 + (6 / ctK) *
              ∑ ω, p ω * ∑ l ∈ range Lm, max (a l ω - tinfo p F J l ω) 0))))
      ≤ AngCost p F J rI rJ Lm := by
  set u0 : ℕ → Hc → ℝ := fun l h => C * Dl l h / 2 with hu0
  have hcells := eq6_3_cells F J rI rJ hp hp1 Lm q Cq c3 c5 α c2 hq hCq hc5 u0 good h10 hgood hL5
  have hthr' : ∀ l h, c2 * u0 l h < ctK / 6 := by
    intro l h
    have : c2 * u0 l h ≤ c2 * (C * Dmax / 2) := by
      apply mul_le_mul_of_nonneg_left _ hc2
      simp only [hu0]
      have := mul_le_mul_of_nonneg_left (hDmax l h) hC
      linarith
    linarith
  have hB := eq6_3_B F J hp hp1 Lm α c2 ctK hα hctK u0 a Oc hR hthr'
  have hD := eq6_3_D F J hp Lm α c2 C Dmax hC hDm0 Dl hD0 hDmax Oc good eNG _ hNG hB
  have := mul_le_mul_of_nonneg_left hD hc3
  linarith

end Steps

theorem sep_two_cells {X Y t γ u1 u2 : ℝ} (hγ : 0 < γ) (hu1 : 0 ≤ u1 ∧ u1 ≤ 1)
    (hsep : γ ≤ |u1 - u2|) (h1 : |u1 * X - Y| < t) (h2 : |u2 * X - Y| < t) :
    |X| < 2 * t / γ ∧ |Y| < (1 + 2 / γ) * t := by
  have hX : |u1 - u2| * |X| < 2 * t := by
    rw [← abs_mul]
    calc |(u1 - u2) * X| = |(u1 * X - Y) - (u2 * X - Y)| := by ring_nf
      _ ≤ |u1 * X - Y| + |u2 * X - Y| := abs_sub _ _
      _ < 2 * t := by linarith
  have hXγ : γ * |X| < 2 * t := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsep (abs_nonneg X)) hX
  have hXb : |X| < 2 * t / γ := by rw [lt_div_iff₀ hγ]; linarith
  refine ⟨hXb, ?_⟩
  have hu1X : |u1 * X| ≤ |X| := by
    rw [abs_mul, abs_of_nonneg hu1.1]
    exact mul_le_of_le_one_left (abs_nonneg X) hu1.2
  have : |Y| ≤ |u1 * X - Y| + |u1 * X| := by
    calc |Y| = |(u1 * X) - (u1 * X - Y)| := by ring_nf
      _ ≤ |u1 * X| + |u1 * X - Y| := abs_sub _ _
      _ = _ := add_comm _ _
  have e : (1 + 2 / γ) * t = t + 2 * t / γ := by ring
  rw [e]; linarith

theorem one_cell_far {X Y t γ μ : ℝ} (hγ : 0 < γ) (hμ : μ ≤ max |X| |Y|)
    (ht : (1 + 2 / γ) * t ≤ μ) (U1 U2 : Set ℝ) (hU1 : ∀ u ∈ U1, 0 ≤ u ∧ u ≤ 1)
    (hsep : ∀ u ∈ U1, ∀ v ∈ U2, γ ≤ |u - v|) :
    (∀ u ∈ U1, t ≤ |u * X - Y|) ∨ (∀ v ∈ U2, t ≤ |v * X - Y|) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩ := hcon
  obtain ⟨hX, hY⟩ := sep_two_cells hγ (hU1 u hu) (hsep u hu v hv) h1 h2
  have ht0 : 0 ≤ t := le_trans (abs_nonneg _) h1.le
  have hXY : 2 * t / γ ≤ (1 + 2 / γ) * t := by
    have : 2 * t / γ = 2 / γ * t := by ring
    rw [this]; nlinarith
  have : max |X| |Y| < μ := by
    rw [max_lt_iff]; constructor <;> linarith
  linarith

theorem dyadicRange_depth_card (t T s0 : ℝ) (ht : 0 < t) (hs0 : 0 < s0) (i : ℤ) (N : ℕ)
    (hN : 2 * T ≤ t * 2 ^ N) (S : Finset ℕ)
    (hS : ∀ j ∈ S, ∃ v : ℝ, (2 : ℝ) ^ i ≤ v ∧ v < 2 ^ (i + 1) ∧ t * s0 ≤ v * 2 ^ j ∧
      v * 2 ^ j ≤ T * s0) :
    S.card ≤ N := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · simp [hE]
  set j0 := S.min' hne
  have hj0 := hS j0 (S.min'_mem hne)
  have hsub : S ⊆ Ico j0 (j0 + N) := by
    intro j hj
    rw [mem_Ico]
    refine ⟨S.min'_le j hj, ?_⟩
    obtain ⟨v1, hv1a, hv1b, hv1c, _⟩ := hj0
    obtain ⟨v2, hv2a, _, _, hv2d⟩ := hS j hj
    have h2i : (0 : ℝ) < 2 ^ i := by positivity
    have hp0 : (0 : ℝ) < 2 ^ j0 := by positivity
    have hpj : (0 : ℝ) < 2 ^ j := by positivity
    have e1 : t * s0 < 2 * 2 ^ i * 2 ^ j0 := by
      have : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [zpow_add_one₀ (by norm_num)]; ring
      calc t * s0 ≤ v1 * 2 ^ j0 := hv1c
        _ < 2 ^ (i + 1) * 2 ^ j0 := mul_lt_mul_of_pos_right hv1b hp0
        _ = 2 * 2 ^ i * 2 ^ j0 := by rw [this]
    have e2 : 2 ^ i * 2 ^ j ≤ T * s0 :=
      le_trans (mul_le_mul_of_nonneg_right hv2a hpj.le) hv2d
    have e3 : t * 2 ^ j < 2 * T * 2 ^ j0 := by
      have := mul_lt_mul_of_pos_of_nonneg' e1 e2 (by positivity) (by positivity)
      have h' : t * s0 * (2 ^ i * 2 ^ j) = (s0 * 2 ^ i) * (t * 2 ^ j) := by ring
      have h'' : 2 * 2 ^ i * 2 ^ j0 * (T * s0) = (s0 * 2 ^ i) * (2 * T * 2 ^ j0) := by ring
      rw [h', h''] at this
      exact lt_of_mul_lt_mul_left this (by positivity)
    have e4 : (2 : ℝ) ^ j < 2 ^ (j0 + N) := by
      rw [pow_add]
      have : t * 2 ^ j < t * (2 ^ j0 * 2 ^ N) := by nlinarith
      exact lt_of_mul_lt_mul_left this ht.le
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 e4
  calc S.card ≤ (Ico j0 (j0 + N)).card := card_le_card hsub
    _ = N := by simp

theorem dyadicRange_mass {Ω : Type*} [Finite Ω] (σ : Ω → ℝ) (hσ : ∀ ω, 0 ≤ σ ω) (G : Finset Ω)
    (jd : Ω → ℕ) (val : Ω → ℝ) (t T s0 ε : ℝ) (ht : 0 < t) (hs0 : 0 < s0) (N : ℕ)
    (hN : 2 * T ≤ t * 2 ^ N)
    (hval : ∀ ω ∈ G, t * s0 ≤ |val ω| * 2 ^ jd ω ∧ |val ω| * 2 ^ jd ω ≤ T * s0)
    (hdepth : ∀ j, ∑ ω ∈ G with jd ω = j, σ ω ≤ 4 * ε) (i : ℤ) :
    ∑ ω ∈ G with (2 : ℝ) ^ i ≤ |val ω| ∧ |val ω| < 2 ^ (i + 1), σ ω ≤ 4 * N * ε := by
  let := Fintype.ofFinite Ω
  set Gi := G.filter (fun ω => (2 : ℝ) ^ i ≤ |val ω| ∧ |val ω| < 2 ^ (i + 1))
  set S := Gi.image jd
  have hS : S.card ≤ N := by
    apply dyadicRange_depth_card t T s0 ht hs0 i N hN S
    intro j hj
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hj
    obtain ⟨hωG, hb1, hb2⟩ := by simpa [Gi] using hω
    exact ⟨|val ω|, hb1, hb2, (hval ω hωG).1, (hval ω hωG).2⟩
  have hε : 0 ≤ 4 * ε := le_trans (sum_nonneg fun ω _ => hσ ω) (hdepth 0)
  rw [← sum_fiberwise_of_maps_to (s := Gi) (t := S) (g := jd) (fun ω hω => mem_image_of_mem jd hω)]
  calc ∑ j ∈ S, ∑ ω ∈ Gi with jd ω = j, σ ω ≤ ∑ j ∈ S, 4 * ε := by
        apply sum_le_sum
        intro j _
        refine le_trans ?_ (hdepth j)
        apply sum_le_sum_of_subset_of_nonneg
        · intro ω hω
          simp only [Gi, mem_filter] at hω ⊢
          exact ⟨hω.1.1, hω.2⟩
        · intro ω _ _; exact hσ ω
    _ = S.card * (4 * ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (4 * ε) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hε
    _ = 4 * N * ε := by ring

theorem dyadicRange_cond_le (N C D : ℝ) (hN : 4 * N ≤ (2 : ℝ) ^ ((C / 2 - 2) * D)) :
    4 * N * (2 : ℝ) ^ (-(C * D)) / (2 : ℝ) ^ (-(2 * D)) ≤ (2 : ℝ) ^ (-(C * D / 2)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [div_le_iff₀ (by positivity)]
  calc 4 * N * (2 : ℝ) ^ (-(C * D)) ≤ (2 : ℝ) ^ ((C / 2 - 2) * D) * (2 : ℝ) ^ (-(C * D)) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ = (2 : ℝ) ^ (-(C * D / 2)) * (2 : ℝ) ^ (-(2 * D)) := by
        rw [← rpow_add h2, ← rpow_add h2]; ring_nf

theorem heavy_disp {Ω Lf : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq Lf] (σ : Ω → ℝ)
    (hσ : ∀ ω, 0 ≤ σ ω) (Cl Fs : Finset Ω) (hFC : Fs ⊆ Cl) (C D α : ℝ)
    (hCl : (2 : ℝ) ^ (-(2 * D)) ≤ ∑ ω ∈ Cl, σ ω)
    (hFα : α * ∑ ω ∈ Cl, σ ω ≤ ∑ ω ∈ Fs, σ ω)
    (Y : Ω → ℝ) (jd : Ω → ℕ) (t T s0 : ℝ) (ht : 0 < t) (hs0 : 0 < s0) (N : ℕ)
    (hN : 2 * T ≤ t * 2 ^ N)
    (hval : ∀ ω ∈ Fs, t * s0 ≤ |Y ω| * 2 ^ jd ω ∧ |Y ω| * 2 ^ jd ω ≤ T * s0)
    (leaf : Ω → Lf) (hleaf4 : ∀ j, ((Fs.filter fun ω => jd ω = j).image leaf).card ≤ 4)
    (hleafm : ∀ ω ∈ Fs, fibMass σ leaf (leaf ω) ≤ (2 : ℝ) ^ (-(C * D)))
    (hNC : 4 * (N : ℝ) ≤ (2 : ℝ) ^ ((C / 2 - 2) * D)) :
    DispHyp (fun ω => if ω ∈ Cl then σ ω / ∑ ω' ∈ Cl, σ ω' else 0) Fs Y α (C * D / 2) := by
  simp only [DispHyp]
  set S := ∑ ω ∈ Cl, σ ω with hS
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hCl
  have hπ : ∀ (G : Finset Ω), G ⊆ Fs →
      ∑ ω ∈ G, (if ω ∈ Cl then σ ω / S else 0) = (∑ ω ∈ G, σ ω) / S := by
    intro G hG
    rw [sum_div]
    exact sum_congr rfl fun ω hω => ite_eq_left (hFC (hG hω))
  have hdepth : ∀ j, ∑ ω ∈ Fs with jd ω = j, σ ω ≤ 4 * (2 : ℝ) ^ (-(C * D)) := by
    intro j
    have hcard := hleaf4 j
    set Sj := Fs.filter fun ω => jd ω = j with hSj
    rw [← sum_fiberwise_of_maps_to (s := Sj) (t := Sj.image leaf) (g := leaf)
      (fun ω hω => mem_image_of_mem leaf hω)]
    calc ∑ b ∈ Sj.image leaf, ∑ ω ∈ Sj with leaf ω = b, σ ω
        ≤ ∑ b ∈ Sj.image leaf, (2 : ℝ) ^ (-(C * D)) := by
          apply sum_le_sum
          intro b hb
          obtain ⟨ω, hω, rfl⟩ := mem_image.1 hb
          have hωF : ω ∈ Fs := by
            rw [hSj, mem_filter] at hω; exact hω.1
          refine le_trans ?_ (hleafm ω hωF)
          unfold fibMass
          apply sum_le_sum_of_subset_of_nonneg
          · intro ω' hω'
            simp only [mem_filter, mem_univ, true_and] at hω' ⊢
            exact hω'.2
          · intro ω' _ _; exact hσ ω'
      _ = (Sj.image leaf).card * (2 : ℝ) ^ (-(C * D)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * (2 : ℝ) ^ (-(C * D)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro ω hω hY
    have h1 := (hval ω hω).1
    rw [hY, abs_zero, zero_mul] at h1
    have : 0 < t * s0 := mul_pos ht hs0
    linarith
  · rw [hπ Fs subset_rfl, le_div_iff₀ hSpos]
    exact hFα
  · intro pos i
    rw [hπ (Fs.filter fun ω => SDyadicRange pos i (Y ω)) (filter_subset _ _)]
    have hsub : ∑ ω ∈ Fs with SDyadicRange pos i (Y ω), σ ω ≤
        ∑ ω ∈ Fs with (2 : ℝ) ^ i ≤ |Y ω| ∧ |Y ω| < 2 ^ (i + 1), σ ω := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro ω hω
        simp only [mem_filter] at hω ⊢
        exact ⟨hω.1, hω.2.2⟩
      · intro ω _ _; exact hσ ω
    have hdyadicRange := dyadicRange_mass σ hσ Fs jd Y t T s0 ((2 : ℝ) ^ (-(C *
        D))) ht hs0 N hN hval
      hdepth i
    have hcond := dyadicRange_cond_le (N : ℝ) C D hNC
    have h4N : 0 ≤ 4 * (N : ℝ) * (2 : ℝ) ^ (-(C * D)) := by positivity
    have h2D : (0 : ℝ) < (2 : ℝ) ^ (-(2 * D)) := by positivity
    have hX := le_trans hsub hdyadicRange
    calc (∑ ω ∈ Fs with SDyadicRange pos i (Y ω), σ ω) / S
        ≤ (4 * (N : ℝ) * (2 : ℝ) ^ (-(C * D))) / (2 : ℝ) ^ (-(2 * D)) := by
          rw [div_le_div_iff₀ hSpos h2D]
          calc (∑ ω ∈ Fs with SDyadicRange pos i (Y ω), σ ω) * (2 : ℝ) ^ (-(2 * D))
              ≤ (4 * (N : ℝ) * (2 : ℝ) ^ (-(C * D))) * (2 : ℝ) ^ (-(2 * D)) :=
                mul_le_mul_of_nonneg_right hX h2D.le
            _ ≤ (4 * (N : ℝ) * (2 : ℝ) ^ (-(C * D))) * S := mul_le_mul_of_nonneg_left hCl h4N
      _ ≤ (2 : ℝ) ^ (-(C * D / 2)) := hcond

theorem mul_rpow_neg_le_one {D : ℝ} (hD : 0 ≤ D) : D * (2 : ℝ) ^ (-D) ≤ 1 := by
  have hl := log_two_ge_half
  have hl1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hexp : 1 + D * Real.log 2 + (D * Real.log 2) ^ 2 / 2 ≤ (2 : ℝ) ^ D := by
    rw [rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
    exact Real.quadratic_le_exp_of_nonneg (by positivity)
  rw [rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith [sq_nonneg (D - 2), mul_nonneg hD hD]

end Halving.LowerBound
