/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Continuation
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.LayerLaw
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Initial and terminal cuts of the telescoping comparison (pl:3430–3435). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

theorem tel_groupValue_suffix_zero {L : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (J : Cls) (s : ℤ) (ω : Config 1) :
    groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0 (telSuffixField L 0 (-s) ω) =
      groupValue L pr.m pr.q (pr.grp J) (pr.price J) s ω := by
  have he (y : ℤ) :
      layeredProfile L pr.m pr.q (telSuffixField L 0 (-s) ω) y =
        layeredProfile L pr.m pr.q ω (y - s) := by
    unfold layeredProfile
    symm
    let f (w : ℤ) := (layeredTime L 0 pr.m ω (y - s) w : EReal) +
      ((-(pr.q * ((w : ℝ) - (y - s : ℤ))) : ℝ) : EReal)
    change (⨅ w : ℤ, f w) = _
    rw [show (⨅ w : ℤ, f w) = ⨅ w : ℤ, f (w + -s) from
      ((Equiv.addRight (-s)).surjective.iInf_comp f).symm]
    have ht (w : ℤ) :
        layeredTime L 0 pr.m ω (y - s) (w + -s) =
          layeredTime L 0 pr.m (translate (vtx 0 (-s)) ω) y w := by
      simpa only [add_zero, zero_mul, sub_eq_add_neg] using
        layeredTime_translate hL 0 pr.m 0 (-s) y w ω
    have hc (w : ℤ) : layeredTime L 0 pr.m (translate (vtx 0 (-s)) ω) y w =
        layeredTime L 0 pr.m (telSuffixField L 0 (-s) ω) y w :=
      tel_layeredTime_congr L 0 pr.m (fun e _ h0 _ => by
        simp only [telSuffixField, Nat.cast_zero, ite_eq_left h0]) y w
    congr 1
    funext w
    dsimp only [f]
    rw [ht, hc]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_neg]
    congr 3
    ring
  simp only [groupValue, sub_zero, he]

private theorem tel_initCutoff_groups (pr : LayerProblem)
    (hgrp : ∀ J, (pr.grp J).Nonempty)
    (hsp : ∀ y ∈ pr.grp .A, ∀ w ∈ pr.grp .B, y < w) :
    (∀ y ∈ pr.grp .A, y ≤ initCutoff pr) ∧ (∀ w ∈ pr.grp .B, initCutoff pr < w) := by
  let a := (pr.grp .A).max' (hgrp .A)
  let b := (pr.grp .B).min' (hgrp .B)
  have ha := Finset.max'_mem (pr.grp .A) (hgrp .A)
  have hb := Finset.min'_mem (pr.grp .B) (hgrp .B)
  have hab : a < b := hsp a ha b hb
  have hcut : initCutoff pr = (a + b) / 2 := by
    unfold initCutoff
    rw [← Finset.coe_max' (hgrp .A), ← Finset.coe_min' (hgrp .B)]
    rfl
  rw [hcut]
  exact ⟨fun y hy => (Finset.le_max' _ y hy).trans (by omega),
    fun w hw => (show (a + b) / 2 < b by omega).trans_le (Finset.min'_le _ w hw)⟩

theorem tel_dispMin_zero (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L) (d : ℕ)
    (pr : LayerProblem) (hgrp : ∀ J, (pr.grp J).Nonempty)
    (hsp : ∀ y ∈ pr.grp .A, ∀ w ∈ pr.grp .B, y < w) (ω : Config 1) (b : ℝ)
    (hcont : ∀ y, continuation μ t L pr ω 0 y ≠ ⊥)
    (hcont' : ∀ y, continuation μ t L pr (telSuffixField L 0 (-(d : ℤ)) ω) 0 y ≠ ⊥) :
    dispMin μ t L d pr ω 0 b =
      min (levelMin μ t L pr .A (telSuffixField L 0 (-(d : ℤ)) ω) +
        (((pr.q - deriv (slopeCost μ) t) * (d : ℝ) : ℝ) : EReal))
        (levelMin μ t L pr .B ω + (b : EReal)) := by
  classical
  let T := telSuffixField L 0 (-(d : ℤ)) ω
  let C := (pr.q - deriv (slopeCost μ) t) * (d : ℝ)
  let A (y : ℤ) := arrival μ t L pr .A T 0 y + continuation μ t L pr T 0 y + (C : EReal)
  let B (y : ℤ) := arrival μ t L pr .B ω 0 y + continuation μ t L pr ω 0 y + (b : EReal)
  have hA (y : ℤ) (hy : y ∉ pr.grp .A) : A y = ⊤ := by
    simp only [A, T, arrival, ite_eq_right hy, EReal.top_add_of_ne_bot (hcont' y),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hB (y : ℤ) (hy : y ∉ pr.grp .B) : B y = ⊤ := by
    simp only [B, arrival, ite_eq_right hy, EReal.top_add_of_ne_bot (hcont y),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  obtain ⟨hlo, hhi⟩ := tel_initCutoff_groups pr hgrp hsp
  have hs (y : ℤ) :
      labelShift μ t L d pr ω 0 b y = if y ≤ initCutoff pr then (d : ℤ) else 0 := by
    unfold labelShift LabelOne
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
  have hc (y : ℤ) : continuation μ t L pr ω 0 (y - d) = continuation μ t L pr T 0 y + (C : EReal)
    := by
    simpa only [T, C, sub_eq_add_neg, Int.cast_neg, Int.cast_natCast, mul_neg, neg_neg] using
      tel_continuation_suffixField μ t hL pr ω 0 (-(d : ℤ)) y
  have hpoint (y : ℤ) : classMin μ t L pr ω 0 b y +
        continuation μ t L pr ω 0 (y - labelShift μ t L d pr ω 0 b y) =
      min (A y) (B y) := by
    rw [hs]
    by_cases hAy : y ∈ pr.grp .A
    · have hBy : y ∉ pr.grp .B := fun hb => (lt_irrefl y) (hsp y hAy y hb)
      rw [ite_eq_left (hlo y hAy), hc y, hB y hBy, inf_top_eq]
      simp only [A, classMin, arrival, ite_eq_right hBy, ite_eq_left hAy,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), inf_top_eq, add_assoc]
    · by_cases hBy : y ∈ pr.grp .B
      · rw [ite_eq_right (not_le_of_gt (hhi y hBy)), sub_zero, hA y hAy, top_inf_eq]
        simp only [B, classMin, arrival, ite_eq_right hAy, ite_eq_left hBy, top_inf_eq]
        rw [add_right_comm]
      · rw [hA y hAy, hB y hBy, min_self]
        simp only [classMin, arrival, ite_eq_right hAy, ite_eq_right hBy,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), min_self]
        exact EReal.top_add_of_ne_bot (hcont _)
  unfold dispMin
  simp_rw [hpoint]
  change (⨅ y, A y ⊓ B y) = _
  rw [iInf_inf_eq]
  change min (⨅ y, A y) (⨅ y, B y) = _
  simp only [A, B, ← tel_iInf_add_coe]
  rfl

private theorem tel_last_min_comparison {A B : ℤ → ℝ} {a b c C : ℝ}
    (hA : (⨅ y, (A y : EReal)) = (a : EReal))
    (hB : (⨅ y, (B y : EReal)) = (b : EReal)) :
    let Q := ⨅ y : ℤ, ((if A y < B y + (c + C) then A y else B y + c : ℝ) : EReal)
    ((min a (b + c) : ℝ) : EReal) ≤ Q ∧
      Q ≤ ((min a (b + c) + |C| : ℝ) : EReal) ∧
      (|c - (a - b)| > |C| → Q = ((min a (b + c) : ℝ) : EReal)) := by
  let S (y : ℤ) := if A y < B y + (c + C) then A y else B y + c
  let Q := ⨅ y : ℤ, (S y : EReal)
  change ((min a (b + c) : ℝ) : EReal) ≤ Q ∧ Q ≤ _ ∧ _
  have ha (y : ℤ) : a ≤ A y := EReal.coe_le_coe_iff.mp
    (hA.symm.trans_le (iInf_le (fun w => (A w : EReal)) y))
  have hb (y : ℤ) : b ≤ B y := EReal.coe_le_coe_iff.mp
    (hB.symm.trans_le (iInf_le (fun w => (B w : EReal)) y))
  have hlo : ((min a (b + c) : ℝ) : EReal) ≤ Q := by
    refine le_iInf fun y => EReal.coe_le_coe_iff.mpr ?_
    unfold S
    split_ifs
    · exact (min_le_left _ _).trans (ha y)
    · exact (min_le_right _ _).trans (by linarith only [hb y])
  have hupA (y : ℤ) : S y ≤ A y + |C| := by
    unfold S
    split_ifs with h
    · linarith only [abs_nonneg C]
    · linarith only [le_of_not_gt h, neg_abs_le C]
  have hupB (y : ℤ) : S y ≤ B y + c + |C| := by
    unfold S
    split_ifs with h
    · linarith only [h, le_abs_self C]
    · linarith only [abs_nonneg C]
  have hhiA : Q ≤ ((a + |C| : ℝ) : EReal) := by
    rw [EReal.coe_add, ← hA, tel_iInf_add_coe]
    exact le_iInf fun y => (iInf_le _ y).trans
      (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hupA y)
  have hhiB : Q ≤ ((b + c + |C| : ℝ) : EReal) := by
    rw [add_assoc, EReal.coe_add, ← hB, tel_iInf_add_coe]
    exact le_iInf fun y => (iInf_le _ y).trans
      (by rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_assoc]; exact hupB y)
  refine ⟨hlo, ?_, fun hfar => hlo.antisymm' ?_⟩
  · rw [← min_add_add_right]
    rcases le_total a (b + c) with hab | hba
    · rw [min_eq_left (show a + |C| ≤ b + c + |C| by linarith only [hab])]
      exact hhiA
    · rw [min_eq_right (show b + c + |C| ≤ a + |C| by linarith only [hba])]
      exact hhiB
  · rcases lt_abs.mp hfar with h | h
    · have hAb : a < b + c + C := by linarith only [h, neg_abs_le C]
      rw [min_eq_left (by linarith only [h, abs_nonneg C] : a ≤ b + c)]
      by_contra hn
      have hh : (⨅ y, (A y : EReal)) < min Q ((b + c + C : ℝ) : EReal) := by
        rw [hA, lt_min_iff]
        exact ⟨lt_of_not_ge hn, EReal.coe_lt_coe_iff.mpr hAb⟩
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp hh
      obtain ⟨hyQ, hyB⟩ := lt_min_iff.mp hy
      have hz : A y < B y + (c + C) := by
        have hh := EReal.coe_lt_coe_iff.mp hyB
        linarith only [hh, hb y]
      exact (not_lt_of_ge (iInf_le (fun w => (S w : EReal)) y))
        (by simpa only [S, ite_eq_left hz] using hyQ)
    · have hBa : b + c + C < a := by linarith only [h, le_abs_self C]
      rw [min_eq_right (by linarith only [h, abs_nonneg C] : b + c ≤ a)]
      by_contra hn
      have hh : (⨅ y, (B y : EReal)) < min (Q + ((-c : ℝ) : EReal)) ((a - c - C : ℝ) : EReal) := by
        rw [hB, lt_min_iff]
        refine ⟨?_, EReal.coe_lt_coe_iff.mpr (by linarith only [hBa])⟩
        have hle : ((b + c : ℝ) : EReal) < Q := lt_of_not_ge hn
        have hs := EReal.add_lt_add_right_coe hle (-c)
        simpa only [← EReal.coe_add, add_neg_cancel_right] using hs
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp hh
      obtain ⟨hyQ, hyA⟩ := lt_min_iff.mp hy
      have hz : ¬ A y < B y + (c + C) := by
        have hh := EReal.coe_lt_coe_iff.mp hyA
        linarith only [hh, ha y]
      have hlt : ((B y + c : ℝ) : EReal) < Q := by
        have hh := EReal.add_lt_add_right_coe hyQ c
        simpa only [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] using hh
      exact (not_lt_of_ge (iInf_le (fun w => (S w : EReal)) y))
        (by simpa only [S, ite_eq_right hz] using hlt)

theorem tel_dispMin_terminal_error (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (hm : 1 ≤ pr.m) (ω : Config 1)
    (harr : ∀ J y, arrival μ t L pr J ω pr.m y ≠ ⊥ ∧ arrival μ t L pr J ω pr.m y ≠ ⊤)
    (hcut : ∀ J, levelMin μ t L pr J ω =
      ⨅ w : ℤ, arrival μ t L pr J ω pr.m w + continuation μ t L pr ω pr.m w)
    (hlev : ∀ J, levelMin μ t L pr J ω ≠ ⊥ ∧ levelMin μ t L pr J ω ≠ ⊤) (c : ℝ) :
    let C := (pr.q - deriv (slopeCost μ) t) * (d : ℝ)
    let a := (levelMin μ t L pr .A ω).toReal
    let b := (levelMin μ t L pr .B ω).toReal
    let err := (dispMin μ t L d pr ω pr.m (c + C)).toReal - C - min a (b + c)
    0 ≤ err ∧ err ≤ |C| ∧ (|c - (a - b)| > |C| → err = 0) := by
  classical
  let δ := pr.q - deriv (slopeCost μ) t
  let C := δ * (d : ℝ)
  let A (J : Cls) (y : ℤ) := (arrival μ t L pr J ω pr.m y).toReal - δ * y
  let Z (J : Cls) := (levelMin μ t L pr J ω).toReal
  let S (y : ℤ) := if A .A y < A .B y + (c + C) then A .A y else A .B y + c
  let Q := ⨅ y : ℤ, (S y : EReal)
  have hA (J : Cls) : (⨅ y, (A J y : EReal)) = (Z J : EReal) := by
    rw [show (Z J : EReal) = levelMin μ t L pr J ω from EReal.coe_toReal (hlev J).2 (hlev J).1,
      hcut J]
    simp_rw [tel_continuation_terminal]
    congr 1
    funext y
    rw [← EReal.coe_toReal (harr J y).2 (harr J y).1, ← EReal.coe_add]
    rfl
  have hPiece (y : ℤ) :
      classMin μ t L pr ω pr.m (c + C) y +
        continuation μ t L pr ω pr.m (y - labelShift μ t L d pr ω pr.m (c + C) y) =
      (S y : EReal) + (C : EReal) := by
    have hlabel : LabelOne μ t L pr ω pr.m (c + C) y ↔ A .A y < A .B y + (c + C) := by
      have hm0 : pr.m ≠ 0 := by omega
      unfold LabelOne A
      simp only [ne_eq, hm0, not_false_eq_true, false_and, false_or, true_and]
      rw [← EReal.coe_toReal (harr .A y).2 (harr .A y).1,
        ← EReal.coe_toReal (harr .B y).2 (harr .B y).1, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      simp only [EReal.toReal_coe]
      constructor <;> intro h <;> linarith only [h]
    have hAreal := EReal.coe_toReal (harr .A y).2 (harr .A y).1
    have hBreal := EReal.coe_toReal (harr .B y).2 (harr .B y).1
    unfold labelShift S
    by_cases h : A .A y < A .B y + (c + C)
    · rw [ite_eq_left (hlabel.mpr h), ite_eq_left h, tel_continuation_terminal, classMin]
      have hlt : arrival μ t L pr .A ω pr.m y <
          arrival μ t L pr .B ω pr.m y + ((c + C : ℝ) : EReal) := by
        rcases hlabel.mpr h with ⟨h0, _⟩ | ⟨_, hlt⟩
        · omega
        · exact hlt
      rw [min_eq_left hlt.le]
      rw [← hAreal, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      simp only [A, δ, C, Int.cast_sub, Int.cast_natCast]
      ring
    · have hnot : ¬ LabelOne μ t L pr ω pr.m (c + C) y := fun h' => h (hlabel.mp h')
      rw [ite_eq_right hnot, ite_eq_right h, sub_zero, tel_continuation_terminal, classMin]
      have hle : arrival μ t L pr .B ω pr.m y + ((c + C : ℝ) : EReal) ≤
          arrival μ t L pr .A ω pr.m y := by
        apply le_of_not_gt
        intro hlt
        exact hnot (Or.inr ⟨by omega, hlt⟩)
      rw [min_eq_right hle, ← hBreal, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_eq_coe_iff]
      simp only [A, δ]
      ring
  have hD : dispMin μ t L d pr ω pr.m (c + C) = Q + (C : EReal) := by
    unfold dispMin
    simp_rw [hPiece]
    exact (tel_iInf_add_coe _ _).symm
  obtain ⟨hlo, hhi, hfar⟩ := tel_last_min_comparison (hA .A) (hA .B) (c := c) (C := C)
  have hp : Q ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo
  have ht : Q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi
  have hrlo := EReal.toReal_le_toReal hlo (EReal.coe_ne_bot _) ht
  have hrhi := EReal.toReal_le_toReal hhi hp (EReal.coe_ne_top _)
  have he : (dispMin μ t L d pr ω pr.m (c + C)).toReal = Q.toReal + C := by
    rw [hD, ← EReal.coe_toReal ht hp, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
  dsimp only
  change 0 ≤ (dispMin μ t L d pr ω pr.m (c + C)).toReal - C - min (Z .A) (Z .B + c) ∧
    (dispMin μ t L d pr ω pr.m (c + C)).toReal - C - min (Z .A) (Z .B + c) ≤ |C| ∧
    (|c - (Z .A - Z .B)| > |C| →
      (dispMin μ t L d pr ω pr.m (c + C)).toReal - C - min (Z .A) (Z .B + c) = 0)
  rw [he, add_sub_cancel_right]
  refine ⟨by simpa only [sub_nonneg, EReal.toReal_coe] using hrlo,
    by simpa only [sub_le_iff_le_add, add_comm |C|, EReal.toReal_coe] using hrhi, ?_⟩
  intro hc
  have hQ : Q = ((min (Z .A) (Z .B + c) : ℝ) : EReal) := hfar hc
  rw [hQ, EReal.toReal_coe, sub_self]

end FPPCurvature
