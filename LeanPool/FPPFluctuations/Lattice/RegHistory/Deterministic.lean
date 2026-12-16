/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegHistory.Fields
import LeanPool.FPPFluctuations.Lattice.RegHistory.Ratios
import LeanPool.FPPFluctuations.Lattice.RegSoft.Coercive
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The simultaneous history bound

The terminal penalty of one step covers the initial penalty of the next.
Exchanging the two finite sums then charges each deficit at most ε times
(regularity.tex, lines 382–400).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem reg_history_swap_deficits (q Z : ℕ → ℝ) (k : ℕ) :
    (∑ l ∈ Finset.range k, ∑ j ∈ Finset.range l, (q j / q l) * Z j) =
      ∑ j ∈ Finset.range k, (∑ l ∈ Finset.Ico (j + 1) k, q j / q l) * Z j := by
  calc
    _ = ∑ l ∈ Finset.range k, ∑ j ∈ Finset.range k with j < l, (q j / q l) * Z j := by
      apply Finset.sum_congr rfl
      intro l hl
      have hlk := Finset.mem_range.mp hl
      congr 1
      ext j
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    _ = ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range k with j < l, (q j / q l) * Z j := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega

private theorem reg_history_prefix_bound (q w G Z D : ℕ → ℝ) (a₀ M : ℝ)
    (hq : ∀ j, 0 < q j) (hw : ∀ j, 0 ≤ w j) (hw₀ : w 0 = 0)
    (hM : 2 * a₀ ≤ M)
    (hstep : ∀ j, M * q j ≤ a₀ * q (j + 1)) (l : ℕ)
    (hinner : ∀ j < l, -q j * Z j + a₀ * w (j + 1) / q j - 2 * a₀ * w j / q j ≤ D j)
    (houter : q l * G l - M * w l / q l ≤ D l) :
    G l - (∑ j ∈ Finset.range l, (q j / q l) * Z j) ≤
      (∑ j ∈ Finset.range (l + 1), D j) / q l := by
  let A : ℕ → ℝ
    | 0 => 0
    | j + 1 => a₀ * w (j + 1) / q j
  have hA (j : ℕ) : M * w j / q j ≤ A j := by
    cases j with
    | zero => simp only [hw₀, mul_zero, zero_div, A, le_refl]
    | succ j =>
      apply (div_le_div_iff₀ (hq (j + 1)) (hq j)).mpr
      calc
        _ = (M * q j) * w (j + 1) := by ring
        _ ≤ (a₀ * q (j + 1)) * w (j + 1) := mul_le_mul_of_nonneg_right (hstep j) (hw _)
        _ = _ := by ring
  have hA' (j : ℕ) : 2 * a₀ * w j / q j ≤ A j :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM (hw j)) (hq j).le).trans (hA j)
  have hprefix (m : ℕ) (hm : m ≤ l) :
      -(∑ j ∈ Finset.range m, q j * Z j) + A m ≤ ∑ j ∈ Finset.range m, D j := by
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, neg_zero, zero_add, A, le_refl]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h := hinner m (Nat.lt_of_succ_le hm)
      change -q m * Z m + A (m + 1) - 2 * a₀ * w m / q m ≤ D m at h
      linarith only [ih (Nat.le_of_succ_le hm), h, hA' m]
  apply (le_div_iff₀ (hq l)).mpr
  rw [sub_mul, Finset.sum_mul, Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range l, q j / q l * Z j * q l) =
      ∑ j ∈ Finset.range l, q j * Z j := by
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hq l).ne']
  rw [hsum, mul_comm (G l)]
  linarith only [hprefix l le_rfl, houter, hA l]

private theorem reg_history_strip_bounds (μ : PtNorm 1) (t b M a₀ h q : ℝ)
    (hq : 0 < q) {a a' : ℤ} (ha : 2 ≤ |a' - a|) (ω : Config 1)
    (hG₀ : ⊥ < regSoft μ t b M h q hq a a' ω) (hG₁ : regSoft μ t b M h q hq a a' ω < ⊤)
    (hZ₁ : regDeficit μ t b a₀ h q hq a a' ω < ⊤) (x z : ℤ) :
    let G := (regSoft μ t b M h q hq a a' ω).toReal
    let Z := (regDeficit μ t b a₀ h q hq a a' ω).toReal
    let D := (regStripCost μ t b a a' x z ω).toReal
    q * G - M * |regOffset t h a x| / q ≤ D ∧
      -q * Z + a₀ * |regOffset t h a' z| / q - 2 * a₀ * |regOffset t h a x| / q ≤ D := by
  intro G Z D
  have hGfin : (G : EReal) = regSoft μ t b M h q hq a a' ω := EReal.coe_toReal hG₁.ne hG₀.ne'
  have hZ₀ := regDeficit_nonneg μ t b a₀ h q hq a a' ω
  have hZfin : (Z : EReal) = regDeficit μ t b a₀ h q hq a a' ω :=
    EReal.coe_toReal hZ₁.ne ((EReal.bot_lt_coe (0 : ℝ)).trans_le hZ₀).ne'
  have hZn : 0 ≤ Z := EReal.coe_le_coe_iff.mp (by rw [hZfin, EReal.coe_zero]; exact hZ₀)
  have hd : (D : EReal) = regStripCost μ t b a a' x z ω := regStripCost_real_coe μ t b ha x z ω
  have hg : G ≤ q⁻¹ * D + M * |regOffset t h a x| / q ^ 2 := by
    apply EReal.coe_le_coe_iff.mp
    rw [hGfin, EReal.coe_add, EReal.coe_mul, hd, regSoft]
    exact (iInf_le _ x).trans (iInf_le _ z)
  have hz := (regDeficit_le_iff μ t b a₀ h q hq ha ω hZn).1 hZfin.ge x z
  change _ - _ - Z ≤ q⁻¹ * D at hz
  have he (v : ℝ) : q * (v / q ^ 2) = v / q := by field_simp [hq.ne']
  have hi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  constructor
  · have hh := mul_le_mul_of_nonneg_left hg hq.le
    rw [mul_add, ← mul_assoc, hi, one_mul, he] at hh
    linarith only [hh]
  · have hh := mul_le_mul_of_nonneg_left hz hq.le
    rw [mul_sub, mul_sub, he, he, ← mul_assoc, hi, one_mul] at hh
    linarith only [hh]

theorem reg_history_le_sum_prefixes (μ : PtNorm 1) (t b M a₀ ε : ℝ)
    {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n) (i y : ℤ) (ω : Config 1)
    (ha₀ : 0 < a₀) (hM : 2 * a₀ ≤ M) (hε : 0 < ε) {ρ : ℝ}
    (hrε : 1 + ε ≤ ρ * ε) (hrM : M ≤ a₀ * ρ)
    (hratio : ∀ j, ρ * regLagScale μ t L n j ≤ regLagScale μ t L n (j + 1))
    (hgap : ∀ j, 2 ≤ regLag L n (j + 1) - regLag L n j)
    (hfin : ∀ j ∈ regHistoryIndices L n,
      let a := i - (regLag L n j : ℤ)
      let a' := i - (regLag L n (j + 1) : ℤ)
      let h := (y : ℝ) - t * i
      let q := regLagScale μ t L n j
      let hq := regLagScale_pos μ t hL hn j
      ⊥ < regSoft μ t b M h q hq a a' ω ∧ regSoft μ t b M h q hq a a' ω < ⊤ ∧
        regDeficit μ t b a₀ h q hq a a' ω < ⊤ ∧ 0 ≤ (regDeficit μ t b a₀ h q hq a a' ω).toReal)
    (hgt : ℕ → ℤ) (hy : hgt 0 = y) :
    regHistory μ t b M a₀ ε L n hL hn i y ω ≤ ∑ l ∈ regHistoryIndices L n,
      (∑ j ∈ Finset.range (l + 1),
        (regStripCost μ t b (i - (regLag L n j : ℤ)) (i - (regLag L n (j + 1) : ℤ))
          (hgt j) (hgt (j + 1)) ω).toReal) / regLagScale μ t L n l := by
  let k := (regHistoryIndices L n).card
  let a := fun j => i - (regLag L n j : ℤ)
  let h := (y : ℝ) - t * i
  let q := regLagScale μ t L n
  let hq := regLagScale_pos μ t hL hn
  let G := fun j => (regSoft μ t b M h (q j) (hq j) (a j) (a (j + 1)) ω).toReal
  let Z := fun j => (regDeficit μ t b a₀ h (q j) (hq j) (a j) (a (j + 1)) ω).toReal
  let w := fun j => |regOffset t h (a j) (hgt j)|
  let D := fun j => (regStripCost μ t b (a j) (a (j + 1)) (hgt j) (hgt (j + 1)) ω).toReal
  have hrange : regHistoryIndices L n = Finset.range k := regHistory_indices_eq_range hL hn
  rw [hrange] at hfin
  have h0 : w 0 = 0 := by simp [w, a, h, regLag, regOffset, hy]
  have hstep (j : ℕ) : M * q j ≤ a₀ * q (j + 1) :=
    (mul_le_mul_of_nonneg_right hrM (hq j).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hratio j) ha₀.le)
  have hlocal (j : ℕ) (hj : j < k) :
      q j * G j - M * w j / q j ≤ D j ∧
      -q j * Z j + a₀ * w (j + 1) / q j - 2 * a₀ * w j / q j ≤ D j := by
    obtain ⟨hG₀, hG₁, hZ₁, _⟩ := hfin j (Finset.mem_range.mpr hj)
    have hwidth : 2 ≤ |a (j + 1) - a j| := by
      change 2 ≤ |(i - (regLag L n (j + 1) : ℤ)) - (i - (regLag L n j : ℤ))|
      rw [regHistory_cut_abs_sub hL hn]
      exact_mod_cast hgap j
    exact reg_history_strip_bounds μ t b M a₀ h (q j) (hq j) hwidth ω hG₀ hG₁ hZ₁ _ _
  have hdef : (∑ l ∈ Finset.range k, ∑ j ∈ Finset.range l, q j / q l * Z j) ≤
      ∑ j ∈ Finset.range k, ε * Z j := by
    rw [reg_history_swap_deficits]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (reg_history_sum_scale_ratios q hq hε hrε hratio j k)
      (hfin j hj).2.2.2
  change (∑ j ∈ regHistoryIndices L n, (G j - ε * Z j)) ≤
    ∑ l ∈ regHistoryIndices L n, (∑ j ∈ Finset.range (l + 1), D j) / q l
  rw [hrange]
  calc
    _ ≤ ∑ l ∈ Finset.range k, (G l - ∑ j ∈ Finset.range l, q j / q l * Z j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      exact sub_le_sub_left hdef _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l hl
      have hlk := Finset.mem_range.mp hl
      exact reg_history_prefix_bound q w G Z D a₀ M hq (fun j => abs_nonneg _) h0 hM hstep l
        (fun j hj => (hlocal j (hj.trans hlk)).2) (hlocal l hlk).1

end FPPLattice
