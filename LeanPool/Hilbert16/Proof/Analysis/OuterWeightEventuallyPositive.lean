/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Order.Compact

/-! # Outer Weight Eventually Positive -/

@[expose] public section

namespace Hilbert16

open Set

/-- Eventual positivity of maps and their derivatives from the outer C² expansion.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 350–353;
node `C07_OuterWeightEventuallyPositive`. This is the positivity step required before
using the logarithmic identity there. In fact only the first two remainder bounds
are needed. Compactness bounds G and G′ uniformly over the finite family by M≥0.
The remainder bounds then give |C-id|,|C′-1|≤(A+M)/h for h≥max(h₀,1).
Choose h₁ with this quantity less than both a/2 and 1/2. Since z≥a>0, both
C and C′ are positive. Ambient derivatives are computed using ContDiffAt, so
this argument also applies at the endpoints. The finite sum bounding M works
for an empty family as well.
-/
theorem outer_weight_eventually_positive
    (k : ℕ) (a b : ℝ) (G : Fin k → ℝ → ℝ) (C : Fin k → ℕ → ℝ → ℝ)
    (ha : 0 < a) (hab : a < b)
    (hG : ∀ i, ∀ z ∈ Icc a b, ContDiffAt ℝ 2 (G i) z)
    (hC : ∀ i h, 1 ≤ h → ∀ z ∈ Icc a b, ContDiffAt ℝ 2 (C i h) z)
    (A : ℝ) (hA : 0 ≤ A) (h₀ : ℕ) (hh₀ : 1 ≤ h₀)
    (hR : ∀ h : ℕ, h₀ ≤ h → ∀ i : Fin k, ∀ j : ℕ, j ≤ 2 → ∀ z ∈ Icc a b,
      |iteratedDeriv j (fun x ↦ C i h x - x + G i x / (h : ℝ)) z| ≤
        A / (h : ℝ) ^ 2) :
    ∃ h₁ : ℕ, h₀ ≤ h₁ ∧ 1 ≤ h₁ ∧
      ∀ h : ℕ, h₁ ≤ h → ∀ i : Fin k, ∀ z ∈ Icc a b,
        0 < C i h z ∧ 0 < deriv (C i h) z := by
  classical
  have hcont (i : Fin k) : ContinuousOn
      (fun z ↦ |G i z| + |deriv (G i) z|) (Icc a b) := by
    intro z hz
    exact ((hG i z hz).continuousAt.abs.add
      ((hG i z hz).derivWithin (m := 1) (by norm_num)).continuousAt.abs).continuousWithinAt
  choose t ht htmax using fun i ↦ isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) (hcont i)
  let M : ℝ := ∑ i : Fin k, (|G i (t i)| + |deriv (G i) (t i)|)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbound (i : Fin k) (z : ℝ) (hz : z ∈ Icc a b) :
      |G i z| ≤ M ∧ |deriv (G i) z| ≤ M := by
    have hs : |G i z| + |deriv (G i) z| ≤ M :=
      (htmax i hz).trans (Finset.single_le_sum (f := fun j ↦ |G j (t j)| + |deriv (G j) (t j)|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
    constructor <;> linarith [abs_nonneg (G i z), abs_nonneg (deriv (G i) z)]
  obtain ⟨H, hH⟩ := exists_nat_gt (max (2 * (A + M) / a) (2 * (A + M)))
  refine ⟨max h₀ H, le_max_left _ _, hh₀.trans (le_max_left _ _), ?_⟩
  intro h hh i z hz
  have hh₀' : h₀ ≤ h := (le_max_left _ _).trans hh
  have hh1 : 1 ≤ h := hh₀.trans hh₀'
  have hh1R : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hhpos : (0 : ℝ) < h := by positivity
  have hHh : (H : ℝ) ≤ h := by exact_mod_cast (le_max_right h₀ H).trans hh
  have hsmallA : (A + M) / (h : ℝ) < a / 2 := by
    have ht := ((le_max_left _ _).trans_lt hH).trans_le hHh
    have ht' := (div_lt_iff₀ ha).mp ht
    apply (div_lt_iff₀ hhpos).mpr
    nlinarith
  have hsmall1 : (A + M) / (h : ℝ) < 1 / 2 := by
    have ht := ((le_max_right _ _).trans_lt hH).trans_le hHh
    apply (div_lt_iff₀ hhpos).mpr
    linarith
  have hrem0 : |C i h z - z + G i z / (h : ℝ)| ≤ A / (h : ℝ)^2 := by
    simpa only [iteratedDeriv_zero] using hR h hh₀' i 0 (by omega) z hz
  have hdR : HasDerivAt (fun x ↦ C i h x - x + G i x / (h : ℝ))
      (deriv (C i h) z - 1 + deriv (G i) z / (h : ℝ)) z :=
    (((hC i h hh1 z hz).differentiableAt (by norm_num)).hasDerivAt.sub
      (hasDerivAt_id z)).add
        (((hG i z hz).differentiableAt (by norm_num)).hasDerivAt.div_const _)
  have hrem1 : |deriv (C i h) z - 1 + deriv (G i) z / (h : ℝ)| ≤
      A / (h : ℝ)^2 := by
    rw [← hdR.deriv]
    simpa only [iteratedDeriv_one] using hR h hh₀' i 1 (by omega) z hz
  have hrem : A / (h : ℝ)^2 ≤ A / (h : ℝ) :=
    div_le_div_of_nonneg_left hA hhpos (by nlinarith)
  have herror (x y : ℝ) (hy : |y| ≤ M)
      (he : |x + y / (h : ℝ)| ≤ A / (h : ℝ)^2) : |x| ≤ (A + M) / (h : ℝ) := by
    calc
      |x| = |(x + y / (h : ℝ)) - y / (h : ℝ)| := by congr 1; ring
      _ ≤ |x + y / (h : ℝ)| + |y / (h : ℝ)| := abs_sub _ _
      _ ≤ A / (h : ℝ)^2 + M / (h : ℝ) := by
        rw [abs_div, abs_of_pos hhpos]
        exact add_le_add he (div_le_div_of_nonneg_right hy hhpos.le)
      _ ≤ (A + M) / (h : ℝ) := by rw [add_div]; exact add_le_add hrem le_rfl
  have hCerr := (abs_le.mp (herror (C i h z - z) (G i z) (hbound i z hz).1 hrem0)).1
  have hDerr := (abs_le.mp (herror (deriv (C i h) z - 1) (deriv (G i) z)
    (hbound i z hz).2 hrem1)).1
  constructor <;> linarith [hz.1]

end Hilbert16
