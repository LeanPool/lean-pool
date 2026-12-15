/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! A uniform one-radius tail from the interval tails of pl:3589–3590. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem layeredBox_chi_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    0 < chiRatio s r :=
  (div_pos hs hr).trans_le (le_max_left _ _)

private theorem layeredBox_chi_ge_one {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    1 ≤ chiRatio s r := by
  rcases le_total s r with h | h
  · exact ((le_div_iff₀ hs).mpr (by simpa using h)).trans (le_max_right _ _)
  · exact ((le_div_iff₀ hr).mpr (by simpa using h)).trans (le_max_left _ _)

private theorem layeredBox_dyadic_weight {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (K : ℕ) :
    (∑ j ∈ Finset.range K, (chiRatio (2 ^ j * s) r)⁻¹) ≤
      6 * (r / (r + s) - r / (r + 2 ^ K * s)) := by
  have hstep (x : ℝ) (hx : 0 < x) :
      (chiRatio x r)⁻¹ ≤ 6 * (r / (r + x) - r / (r + 2 * x)) := by
    have hrx : 0 < r + x := by positivity
    have hrxx : 0 < r + 2 * x := by positivity
    have heq : r / (r + x) - r / (r + 2 * x) = r * x / ((r + x) * (r + 2 * x)) := by
      field_simp
      ring
    rw [heq, ← mul_div_assoc]
    rcases le_total x r with h | h
    · have h' : (chiRatio x r)⁻¹ ≤ x / r := by
        simpa only [inv_div] using
          (inv_le_inv₀ (layeredBox_chi_pos hx hr) (div_pos hr hx)).mpr
            (le_max_right (x / r) (r / x))
      refine h'.trans ?_
      apply (div_le_div_iff₀ hr (mul_pos hrx hrxx)).mpr
      have hprod := mul_le_mul (show r + x ≤ 2 * r by linarith)
        (show r + 2 * x ≤ 3 * r by linarith) hrxx.le (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hprod hx.le]
    · have h' : (chiRatio x r)⁻¹ ≤ r / x := by
        simpa only [inv_div] using
          (inv_le_inv₀ (layeredBox_chi_pos hx hr) (div_pos hx hr)).mpr
            (le_max_left (x / r) (r / x))
      refine h'.trans ?_
      apply (div_le_div_iff₀ hx (mul_pos hrx hrxx)).mpr
      have hprod := mul_le_mul (show r + x ≤ 2 * x by linarith)
        (show r + 2 * x ≤ 3 * x by linarith) hrxx.le (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hprod hr.le]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := hstep ((2 : ℝ) ^ K * s) (by positivity)
    rw [show (2 : ℝ) ^ K * 2 * s = 2 * (2 ^ K * s) by ring]
    linarith only [ih, h]

private theorem layeredBox_shell_weight {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (K : ℕ) :
    (∑ I ∈ shellIntervals K, (chiRatio (((I.2 : ℝ) - I.1) * L) r)⁻¹) ≤ 14 := by
  classical
  let w (I : ℤ × ℤ) := (chiRatio (((I.2 : ℝ) - I.1) * L) r)⁻¹
  let f (j : ℕ) : ℤ × ℤ := ((2 : ℤ) ^ j, (2 : ℤ) ^ (j + 1))
  let g (j : ℕ) : ℤ × ℤ := (-(2 : ℤ) ^ (j + 1), -(2 : ℤ) ^ j)
  let A : Finset (ℤ × ℤ) := {(0, 1), (-1, 0)}
  have hn (I : ℤ × ℤ) (hI : I.1 < I.2) : 0 ≤ w I :=
    inv_nonneg.mpr (layeredBox_chi_pos (mul_pos (sub_pos.mpr (by exact_mod_cast hI)) hL) hr).le
  have hc : (∑ I ∈ A, w I) ≤ 2 := by
    have h := inv_le_one_of_one_le₀ (layeredBox_chi_ge_one hL hr)
    have hh : (chiRatio L r)⁻¹ + (chiRatio L r)⁻¹ ≤ 2 := by linarith
    simpa [A, w] using hh
  have hdyadic (e : ℕ → ℤ × ℤ) (he : Function.Injective e)
      (hlen : ∀ j, ((e j).2 : ℝ) - (e j).1 = (2 : ℝ) ^ j) :
      (∑ I ∈ (Finset.range K).image e, w I) ≤ 6 := by
    rw [Finset.sum_image (fun _ _ _ _ h => he h)]
    simp only [w, hlen]
    refine (layeredBox_dyadic_weight hL hr K).trans ?_
    have h₁ : r / (r + L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h₂ : 0 ≤ r / (r + 2 ^ K * L) := by positivity
    linarith
  have h₁ := hdyadic f (fun i j h =>
    (pow_right_injective₀ (by decide : (0 : ℤ) < 2) (by decide)) (congrArg Prod.fst h))
    (fun j => by dsimp [f]; push_cast; rw [pow_succ]; ring)
  have h₂ := hdyadic g (fun i j h =>
    (pow_right_injective₀ (by decide : (0 : ℤ) < 2) (by decide))
      (neg_injective (congrArg Prod.snd h)))
    (fun j => by dsimp [g]; push_cast; rw [pow_succ]; ring)
  have hsum (A B : Finset (ℤ × ℤ)) (hA : ∀ I ∈ A, I.1 < I.2) :
      (∑ I ∈ A ∪ B, w I) ≤ (∑ I ∈ A, w I) + ∑ I ∈ B, w I := by
    have hh := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun I hI =>
      hn I (hA I (Finset.mem_of_mem_inter_left hI)))).trans_eq hh
  have hA (I : ℤ × ℤ) (hI : I ∈ A) : I.1 < I.2 := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> decide
  have hAf (I : ℤ × ℤ) (hI : I ∈ A ∪ (Finset.range K).image f) : I.1 < I.2 := by
    rcases Finset.mem_union.mp hI with hI | hI
    · exact hA I hI
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hI
      dsimp [f]
      rw [pow_succ]
      have hp : (0 : ℤ) < 2 ^ j := by positivity
      omega
  change (∑ I ∈ (A ∪ (Finset.range K).image f) ∪ (Finset.range K).image g, w I) ≤ _
  linarith only [hc, h₁, h₂, hsum A ((Finset.range K).image f) hA,
    hsum (A ∪ (Finset.range K).image f) ((Finset.range K).image g) hAf]

private theorem layeredBox_decay {C c p lam : ℝ} (hc : 0 < c) (hp : 0 < p) (hlam : 0 < lam) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ x : ℝ, 1 ≤ x →
      C * Real.exp (-c * (Z * x ^ lam) ^ p) ≤ (1 / 56) * x⁻¹ := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / (p * lam)) c hc).comp
    (tendsto_rpow_atTop hp)).const_mul C
  have ht' : Tendsto (fun s : ℝ => C * ((s ^ p) ^ (1 / (p * lam))) *
      Real.exp (-c * s ^ p)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, mul_assoc] using ht
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (ht'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 /
    56)))
  refine ⟨max 1 Z₀, le_max_left _ _, ?_⟩
  intro x hx
  let Z := max 1 Z₀
  have hx0 : 0 < x := by linarith
  have hZ : 1 ≤ Z := le_max_left _ _
  have hxl : 1 ≤ x ^ lam := Real.one_le_rpow hx hlam.le
  have hs : Z₀ ≤ Z * x ^ lam :=
    (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hxl)
  have hb : ((x ^ lam) ^ p) ^ (1 / (p * lam)) = x := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le,
      show lam * p * (1 / (p * lam)) = 1 by field_simp [ne_of_gt hp, ne_of_gt hlam],
      Real.rpow_one]
  have hlow : x ≤ ((Z * x ^ lam) ^ p) ^ (1 / (p * lam)) := by
    nth_rw 1 [← hb]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ hp.le
    exact le_mul_of_one_le_left (by positivity) hZ
  change C * Real.exp (-c * (Z * x ^ lam) ^ p) ≤ (1 / 56) * x⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hx0]
  have h := hZ₀ _ hs
  by_cases hC : 0 ≤ C
  · have hh := mul_le_mul_of_nonneg_left hlow
      (show 0 ≤ C * Real.exp (-c * (Z * x ^ lam) ^ p) by positivity)
    linarith only [hh, h]
  · have hh : C * Real.exp (-c * (Z * x ^ lam) ^ p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (Real.exp_nonneg _)
    exact (mul_nonpos_of_nonpos_of_nonneg hh hx0.le).trans (by norm_num)

/-- A single shell level has a bounded upper quantile, uniformly over positive radii.
The interval tail bound is used only on the shells of the centre cut. -/
theorem layeredBox_shell_tail (P : Measure (Config 1)) {C c p lam : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hlam : 0 < lam) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (N c₁ uStar ε Cε : ℝ)
      (i₀ : ℤ) (r : ℝ), 0 < L → (L : ℝ) ≤ N → 0 < r →
      (∀ a b : ℤ, a < b → ((b : ℝ) - a) * L ≤ N → ∀ s : ℝ, 0 ≤ s →
        P {ω | ENNReal.ofReal s < intervalZ μ t h L a b c₁ uStar ε Cε ω} ≤
          ENNReal.ofReal (C * Real.exp (-c * s ^ p))) →
      P {ω | ENNReal.ofReal Z < shellZ μ t h L N c₁ uStar ε Cε lam i₀ r ω} ≤
        ENNReal.ofReal (1 / 4) := by
  obtain ⟨Z, hZ, hd⟩ := layeredBox_decay (C := C) hc hp hlam
  refine ⟨Z, hZ, ?_⟩
  intro μ t h L N c₁ uStar ε Cε i₀ r hL hN hr htail
  let S := shellIntervals (shellCount L N)
  let x (I : ℤ × ℤ) := chiRatio (((I.2 : ℝ) - I.1) * L) r
  let E (I : ℤ × ℤ) : Set (Config 1) := {ω |
    ENNReal.ofReal (Z * x I ^ lam) < intervalZ μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε Cε ω}
  have hx (I : ℤ × ℤ) (hI : I ∈ S) : 1 ≤ x I := by
    have hlt := (freq_shellIntervals_length hN hI).1
    exact layeredBox_chi_ge_one (mul_pos (sub_pos.mpr (by exact_mod_cast hlt)) (by positivity)) hr
  have hsub : {ω | ENNReal.ofReal Z < shellZ μ t h L N c₁ uStar ε Cε lam i₀ r ω} ⊆
      ⋃ I ∈ S, E I := by
    intro ω hω
    by_contra hn
    change ENNReal.ofReal Z < shellZ μ t h L N c₁ uStar ε Cε lam i₀ r ω at hω
    apply (not_le_of_gt hω)
    apply Finset.sup_le
    intro I hI
    have hmiss : ω ∉ E I := fun he => hn (mem_iUnion₂.mpr ⟨I, hI, he⟩)
    have hbound : intervalZ μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε Cε ω ≤
        ENNReal.ofReal (Z * x I ^ lam) := not_lt.mp hmiss
    have hpos : 0 < x I := lt_of_lt_of_le zero_lt_one (hx I hI)
    have heq : Z * x I ^ lam * x I ^ (-lam) = Z := by
      rw [mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
    change intervalZ μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε Cε ω *
      ENNReal.ofReal (x I ^ (-lam)) ≤ _
    exact (mul_le_mul' hbound le_rfl).trans_eq (by
      rw [← ENNReal.ofReal_mul (by positivity), heq])
  have hweights := layeredBox_shell_weight (show 0 < (L : ℝ) by positivity) hr (shellCount L N)
  calc
    _ ≤ P (⋃ I ∈ S, E I) := measure_mono hsub
    _ ≤ ∑ I ∈ S, P (E I) := measure_biUnion_finset_le _ _
    _ ≤ ∑ I ∈ S, ENNReal.ofReal ((1 / 56) * (x I)⁻¹) := by
      apply Finset.sum_le_sum
      intro I hI
      obtain ⟨hlt, hlen⟩ := freq_shellIntervals_length hN hI
      have hlen' : (((i₀ + I.2 : ℤ) : ℝ) - ((i₀ + I.1 : ℤ) : ℝ)) * L ≤ N := by
        push_cast
        simpa only [add_sub_add_left_eq_sub] using hlen
      exact (htail _ _ (by omega) hlen' _ (by have := hx I hI; positivity)).trans
        (ENNReal.ofReal_le_ofReal (hd _ (hx I hI)))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun I hI => by have := hx I hI; positivity),
        ← Finset.mul_sum]
      apply ENNReal.ofReal_le_ofReal
      change ∑ I ∈ S, (x I)⁻¹ ≤ 14 at hweights
      linarith only [hweights]

end FPPCurvature
