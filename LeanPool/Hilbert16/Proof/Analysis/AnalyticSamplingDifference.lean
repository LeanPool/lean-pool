/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.UniformC2TaylorRemainder
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scaled differences of analytic samples

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 315–319.
The Taylor estimate used in source transport, also applicable after taking logarithms.
-/

@[expose] public section

namespace Hilbert16
open Set

/-- The scaled sample difference converges in C¹ at rate `1/m`.

Source: §3.2, lines 315–319 of the source manuscript. Node:
`C03_AnalyticSamplingDifference`.
Apply the uniform C² Taylor remainder on the strip of radius r/2. Bound the finite
frequencies by their sum of absolute values and choose m beyond twice this bound/r.
For t=-a/m the difference from aV is exactly -m times the Taylor remainder.
The same identity holds for ambient spatial derivatives. Multiplication of the
quadratic Taylor bound by m gives A a²/m, uniformly in every frequency and point.
The proof permits an empty compact set and an empty frequency list.
-/
theorem analytic_sampling_difference (k : ℕ) (F : ℝ × ℝ → ℝ)
    (K U : Set ℝ) (r : ℝ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hr : 0 < r) (hF : AnalyticOnNhd ℝ F (Ioo (-r) r ×ˢ U)) (a : Fin k → ℝ) :
    let V := fun x ↦ deriv (fun t ↦ F (t, x)) 0
    let D := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦
      -(m : ℝ) * (F (-a i / (m : ℝ), x) - F (0, x))
    AnalyticOnNhd ℝ V U ∧
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ m : ℕ, m₀ ≤ m → ∀ i : Fin k,
          |-a i / (m : ℝ)| < r ∧ AnalyticOnNhd ℝ (D i m) U ∧
          ∀ x ∈ K, |D i m x - a i * V x| ≤ C / (m : ℝ) ∧
            |deriv (D i m) x - deriv (fun y ↦ a i * V y) x| ≤ C / (m : ℝ) := by
  classical
  dsimp only
  let V := fun x ↦ deriv (fun t ↦ F (t, x)) 0
  let D := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦
    -(m : ℝ) * (F (-a i / (m : ℝ), x) - F (0, x))
  have ht := uniform_c2_taylor_remainder (ι := Fin 1) (fun _ ↦ F) K U r
    hK hU hKU hr (fun _ ↦ hF)
  obtain ⟨hB, hV⟩ := ht.1 0
  obtain ⟨A, hA, hR⟩ := ht.2 (r / 2) (by positivity) (by linarith)
  let Q : ℝ := ∑ i : Fin k, |a i|
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have ha (i : Fin k) : |a i| ≤ Q :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Q / r)
  refine ⟨hV, max 1 n, le_max_left _ _, A * Q ^ 2, by positivity, ?_⟩
  intro m hm i
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast (le_max_right 1 n).trans hm
  have hsmall : |-a i / (m : ℝ)| ≤ r / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hmpos, div_le_iff₀ hmpos]
    have := (div_lt_iff₀ hr).mp (hn.trans_le hnm)
    nlinarith [ha i]
  have htr : |-a i / (m : ℝ)| < r := hsmall.trans_lt (by linarith)
  have hslice : AnalyticOnNhd ℝ (fun x ↦ F (-a i / (m : ℝ), x)) U := by
    intro x hx
    exact (hF _ ⟨abs_lt.mp htr, hx⟩).comp
      (analyticAt_const.prod analyticAt_id)
  have hD : AnalyticOnNhd ℝ (D i m) U :=
    fun x hx ↦ analyticAt_const.mul ((hslice x hx).sub (hB x hx))
  refine ⟨htr, hD, ?_⟩
  intro x hx
  let R := fun y ↦ F (-a i / (m : ℝ), y) - F (0, y) - (-a i / (m : ℝ)) * V y
  have heq : (fun y ↦ D i m y - a i * V y) = fun y ↦ -(m : ℝ) * R y := by
    funext y
    dsimp [D, R]
    field_simp
    ring
  have hdD : DifferentiableAt ℝ (D i m) x := (hD x (hKU hx)).differentiableAt
  have hdV : DifferentiableAt ℝ (fun y ↦ a i * V y) x :=
    ((hV x (hKU hx)).differentiableAt).const_mul _
  have hdeq : deriv (D i m) x - deriv (fun y ↦ a i * V y) x =
      -(m : ℝ) * deriv R x := by
    rw [← deriv_sub hdD hdV]
    change deriv (fun y ↦ D i m y - a i * V y) x = _
    rw [heq, deriv_const_mul_field]
  have hb (j : ℕ) (hj : j ≤ 2) :
      |-(m : ℝ) * iteratedDeriv j R x| ≤ A * Q ^ 2 / (m : ℝ) := by
    rw [abs_mul, abs_neg, abs_of_pos hmpos]
    calc
      (m : ℝ) * |iteratedDeriv j R x| ≤
          (m : ℝ) * (A * (-a i / (m : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hR 0 _ hsmall j hj x hx) hmpos.le
      _ = A * (a i) ^ 2 / (m : ℝ) := by field_simp
      _ ≤ A * Q ^ 2 / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hmpos.le
        apply mul_le_mul_of_nonneg_left _ hA
        nlinarith [ha i, abs_nonneg (a i), sq_abs (a i)]
  constructor
  · rw [congrFun heq x]
    simpa only [iteratedDeriv_zero] using hb 0 (by omega)
  · rw [hdeq]
    simpa only [iteratedDeriv_one] using hb 1 (by omega)

end Hilbert16
