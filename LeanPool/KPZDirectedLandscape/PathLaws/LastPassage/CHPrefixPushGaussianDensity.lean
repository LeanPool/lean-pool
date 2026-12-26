/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Order.Interval.Finset.Fin

/-! # CH prefix push gaussian density -/

@[expose] public section
open ProbabilityTheory
open scoped NNReal
namespace PathLaws.DL

/-- The Gaussian density comparison for the prefix lift in Corwin–Hammond,
Lemma 5.12, after equation (41). -/
theorem ch_gaussian_prefix_push_density {n : ℕ} (j : Fin n) (δ M : ℝ) (v : ℝ≥0)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hv : 0 < v)
    (a z : Fin (n + 1) → ℝ) (ha : ∀ i, |a i| ≤ M)
    (hz : StrictAnti z) (hzM : z 0 ≤ M)
    (hgap : z j.castSucc - z j.succ < δ) :
    let F (i : Fin (n+1)) :=
      if i ≤ j.castSucc then z i + (1 + (z j.castSucc - z j.succ) / δ) else z i
    Real.exp (-((j.val + 1 : ℕ) : ℝ) * (8*M + 4) / (2*(v : ℝ))) *
      (∏ i : Fin (n+1), gaussianPDFReal (a i) v (z i)) ≤
      ∏ i : Fin (n+1), gaussianPDFReal (a i) v (F i) := by
  classical
  let s := 1 + (z j.castSucc - z j.succ) / δ
  let c := Real.exp (-(8 * M + 4) / (2 * (v : ℝ)))
  -- The descending gap puts the lift between one and two.
  have hgap0 : 0 ≤ z j.castSucc - z j.succ := by
    have := hz (show j.castSucc < j.succ by simp [Fin.lt_def])
    linarith
  have hs1 : 1 ≤ s := by dsimp [s]; have := div_nonneg hgap0 (le_of_lt hδ); linarith
  have hs2 : s ≤ 2 := by
    dsimp [s]
    have := (div_lt_one hδ).2 hgap
    linarith
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  -- Every coordinate is at most the top one; the means are bounded below.
  have hcoord (i : Fin (n + 1)) : z i - a i ≤ 2 * M := by
    have hzi : z i ≤ z 0 := hz.antitone (Fin.zero_le i)
    have hai := (abs_le.mp (ha i)).1
    linarith
  -- Bound the increase in the squared displacement on shifted coordinates.
  have hsquare (i : Fin (n + 1)) :
      (z i + s - a i)^2 - (z i - a i)^2 ≤ 8 * M + 4 := by
    have hmul : 2 * s * (z i - a i) ≤ 8 * M := by
      have h := mul_nonneg (show 0 ≤ 2 * s by linarith) (show 0 ≤ 2 * M - (z i - a i) by
        linarith [hcoord i])
      have h' := mul_nonneg (show 0 ≤ 2 - s by linarith) hM
      nlinarith
    nlinarith [sq_nonneg (s - 2)]
  -- Compare each Gaussian factor; outside the prefix it is unchanged.
  have hfactor (i : Fin (n + 1)) :
      (if i ≤ j.castSucc then c else 1) * gaussianPDFReal (a i) v (z i) ≤
        gaussianPDFReal (a i) v (if i ≤ j.castSucc then z i + s else z i) := by
    split_ifs with hi
    · have hexp : -(8 * M + 4) / (2 * (v : ℝ)) +
          (-(z i - a i)^2 / (2 * (v : ℝ))) ≤
          -((z i + s - a i)^2) / (2 * (v : ℝ)) := by
        rw [← add_div]
        apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (v : ℝ))).2
        have := hsquare i
        linarith
      have he := Real.exp_le_exp.mpr hexp
      rw [Real.exp_add] at he
      simp only [gaussianPDFReal]
      dsimp [c]
      have hp : 0 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
      nlinarith [mul_nonneg hp (sub_nonneg.mpr he)]
    · simp
  -- Multiply the factor comparisons and count the shifted prefix.
  have hprod : (∏ i : Fin (n + 1), (if i ≤ j.castSucc then c else 1) * gaussianPDFReal (a i) v (z
    i)) ≤ (∏ i : Fin (n + 1), gaussianPDFReal (a i) v (if i ≤ j.castSucc then z i + s else z i))
    := Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) =>
    mul_nonneg (by split_ifs <;> positivity) (gaussianPDFReal_nonneg _ _ _))
    (fun i (_ : i ∈ Finset.univ) => hfactor i)
  rw [Finset.prod_mul_distrib] at hprod
  have hc : (∏ i : Fin (n + 1), if i ≤ j.castSucc then c else 1) =
      Real.exp (-((j.val + 1 : ℕ) : ℝ) * (8*M + 4) / (2*(v : ℝ))) := by
    have hpref : (∏ i : Fin (n + 1), if i ≤ j.castSucc then c else 1) =
        ∏ i ∈ Finset.Iic j.castSucc, c := by
      simpa only [Finset.mem_Iic] using (Fintype.prod_ite_mem (Finset.Iic j.castSucc) (fun _ => c))
    rw [hpref, Finset.prod_const, Fin.card_Iic]
    dsimp [c]
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hc] at hprod
  exact hprod

end PathLaws.DL
