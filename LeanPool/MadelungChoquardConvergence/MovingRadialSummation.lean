/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedProfileResidual
public import LeanPool.SchrodingerPoissonConvergence.SlowSpatialBudget

/-! # Summing moving-profile inverse-square tails on the infinite lattice -/

@[expose] public section

namespace C19Madelung

open Finset Complex LeanDirac C19SchrodingerPoisson Stage1Native.SharedAction
noncomputable section

private def cubeRoot (r : ℝ) := r ^ (3⁻¹ : ℝ)

private theorem cubeRoot_pos {r : ℝ} (hr : 0 < r) : 0 < cubeRoot r :=
  Real.rpow_pos_of_pos hr _

private theorem cubeRoot_cube {r : ℝ} (hr : 0 ≤ r) : cubeRoot r ^ 3 = r := by
  simpa [cubeRoot] using Real.rpow_inv_natCast_pow hr (by decide : (3 : ℕ) ≠ 0)

private def axisFourthEnvelope (m : ℝ) (j : ℤ) : ℝ :=
  1 / (cubeRoot (1 + m * (j.natAbs : ℝ))) ^ 4

private theorem axisFourth_nonneg (m : ℝ) (j : ℤ) : 0 ≤ axisFourthEnvelope m j := by
  unfold axisFourthEnvelope
  positivity

/-- An exact telescoping majorant for the one-dimensional fourth power
of the inverse cube root. -/
private theorem axisFourth_sum (m : ℝ) (hm : 0 < m) (hm₁ : m ≤ 1) :
    Summable (axisFourthEnvelope m) ∧ (∑' j : ℤ, axisFourthEnvelope m j) ≤ 28 / m := by
  let f (n : ℕ) := axisFourthEnvelope m n
  let g (n : ℕ) : ℝ := 14 / (m * cubeRoot (1 + m * (n : ℝ)))
  have hstep (n : ℕ) : f n ≤ g n - g (n + 1) := by
    let b := 1 + m * (n : ℝ)
    let x := cubeRoot b
    let y := cubeRoot (b + m)
    have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
    have hx : 0 < x := cubeRoot_pos (by linarith)
    have hy : 0 < y := cubeRoot_pos (by linarith)
    have hxc : x ^ 3 = b := cubeRoot_cube (by linarith)
    have hyc : y ^ 3 = b + m := cubeRoot_cube (by linarith)
    have hyx : y ≤ 2 * x := by
      have hp : y ^ 3 ≤ (2 * x) ^ 3 := by nlinarith only [hxc, hyc, hm₁, hb]
      exact (pow_le_pow_iff_left₀ hy.le (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp hp
    have hprod : x * y * (y ^ 2 + y * x + x ^ 2) ≤ 14 * x ^ 4 := by
      have h1 : y ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ hy.le hyx 2
      have h2 : y * x ≤ (2 * x) * x := mul_le_mul_of_nonneg_right hyx hx.le
      have h3 : y ^ 2 + y * x + x ^ 2 ≤ 7 * x ^ 2 := by nlinarith only [h1, h2]
      calc
        _ ≤ (2 * x ^ 2) * (7 * x ^ 2) := mul_le_mul (by nlinarith only [h2]) h3 (by positivity) (by
          positivity)
        _ = _ := by ring
    have hfactor : (y - x) * (y ^ 2 + y * x + x ^ 2) = m := by
      linear_combination hyc - hxc
    have hy' : cubeRoot (1 + m * ((n + 1 : ℕ) : ℝ)) = y := by
      congr 1
      dsimp only [b]
      push_cast
      ring
    change 1 / x ^ 4 ≤ 14 / (m * x) - 14 / (m * cubeRoot (1 + m * ((n + 1 : ℕ) : ℝ)))
    rw [hy', show 14 / (m * x) - 14 / (m * y) = 14 * ((y - x) / m) / (x * y) by
      field_simp [hm.ne', hx.ne', hy.ne']]
    have hd : 0 < y ^ 2 + y * x + x ^ 2 := by positivity
    have hd' : (y - x) / m = 1 / (y ^ 2 + y * x + x ^ 2) := by
      rw [div_eq_div_iff hm.ne' hd.ne']
      simpa only [one_mul] using hfactor
    rw [hd', show 14 * (1 / (y ^ 2 + y * x + x ^ 2)) / (x * y) = 14 / (x * y * (y ^ 2 + y * x + x
      ^ 2)) by
      field_simp [hx.ne', hy.ne', hd.ne']]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul] using hprod
  have hg₀ : g 0 = 14 / m := by simp [g, cubeRoot]
  have hfin (N : ℕ) : ∑ n ∈ range N, f n ≤ 14 / m := by
    refine (sum_le_sum fun n _ => hstep n).trans ?_
    rw [sum_range_sub', hg₀]
    exact sub_le_self _ (div_nonneg (by norm_num) (mul_nonneg hm.le (cubeRoot_pos (by
      positivity)).le))
  have hf₀ (n : ℕ) : 0 ≤ f n := axisFourth_nonneg m n
  have hf : Summable f := summable_of_sum_range_le hf₀ hfin
  have hneg (n : ℕ) : axisFourthEnvelope m (-(n + 1 : ℤ)) = f (n + 1) := by
    change axisFourthEnvelope m (-((n + 1 : ℕ) : ℤ)) = f (n + 1)
    simp only [axisFourthEnvelope, Int.natAbs_neg, f]
  have htail : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hf
  have hsymm : Summable (axisFourthEnvelope m) :=
    .of_nat_of_neg_add_one hf (by simpa only [hneg] using htail)
  refine ⟨hsymm, ?_⟩
  rw [← tsum_nat_add_neg_add_one hsymm]
  simp only [hneg]
  rw [hf.tsum_add htail]
  change (∑' n, f n) + (∑' n : ℕ, f (n + 1)) ≤ _
  have htot := Real.tsum_le_of_sum_range_le hf₀ hfin
  have hskip : (∑' n : ℕ, f (n + 1)) ≤ ∑' n : ℕ, f n := by
    rw [← hf.sum_add_tsum_nat_add 1]
    simpa only [sum_range_one] using le_add_of_nonneg_left (hf₀ 0)
  exact (add_le_add htot (hskip.trans htot)).trans_eq (by ring)

private theorem radial_fourth_product (m : ℝ) (hm : 0 < m) (i : CubicSite) :
    1 / (1 + m * latticeTaxicab i) ^ 4 ≤ ∏ j : Fin 3, axisFourthEnvelope m (i j) := by
  let b := 1 + m * latticeTaxicab i
  let y := cubeRoot b
  have hb : 0 < b := by
    have h := latticeTaxicab_nonneg i
    dsimp only [b]
    positivity
  have haxis (j : Fin 3) : 1 + m * ((i j).natAbs : ℝ) ≤ b := by
    have hcast : ((i j).natAbs : ℝ) = |(i j : ℝ)| := by simp
    rw [hcast]
    have hi : |(i j : ℝ)| ≤ latticeTaxicab i := by
      unfold latticeTaxicab
      simpa using (single_le_sum (s := (univ : Finset (Fin 3))) (fun k _ => abs_nonneg ((i k : ℤ)
        : ℝ))
        (mem_univ j))
    exact add_le_add_right (mul_le_mul_of_nonneg_left hi hm.le) 1
  have hJ (j : Fin 3) : 1 / y ^ 4 ≤ axisFourthEnvelope m (i j) := by
    apply one_div_le_one_div_of_le (by unfold cubeRoot; positivity)
    exact pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (haxis j) (by norm_num)) 4
  have hy := cubeRoot_cube hb.le
  have hp := prod_le_prod₀ (s := (univ : Finset (Fin 3)))
    (fun _ _ => show 0 ≤ 1 / y ^ 4 by positivity) (fun j _ => hJ j)
  simp only [prod_const, card_univ, Fintype.card_fin] at hp
  have hpow : (1 / y ^ 4) ^ 3 = 1 / b ^ 4 := by rw [div_pow, one_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 3 * 4 by
    decide, pow_mul, hy]
  rwa [hpow] at hp

theorem moving_radial_fourth_sum (m : ℝ) (hm : 0 < m) (hm₁ : m ≤ 1) (s : Finset CubicSite) :
    ∑ i ∈ s, 1 / (1 + m * latticeTaxicab i) ^ 4 ≤ (28 / m) ^ 3 := by
  classical
  let b (j : Fin 3) := s.image (fun i => i j)
  have hs : s ⊆ Fintype.piFinset b := by
    intro i hi
    exact Fintype.mem_piFinset.2 (fun j => mem_image_of_mem (fun k => k j) hi)
  obtain ⟨hSum, hCap⟩ := axisFourth_sum m hm hm₁
  calc
    _ ≤ ∑ i ∈ s, ∏ j, axisFourthEnvelope m (i j) :=
      sum_le_sum (fun i _ => radial_fourth_product m hm i)
    _ ≤ ∑ i ∈ Fintype.piFinset b, ∏ j, axisFourthEnvelope m (i j) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg (fun _ _ => axisFourth_nonneg _
        _))
    _ = ∏ j : Fin 3, ∑ a ∈ b j, axisFourthEnvelope m a := (prod_univ_sum _ _).symm
    _ ≤ ∏ _ : Fin 3, (28 / m) := prod_le_prod₀
      (fun j _ => sum_nonneg (fun a _ => axisFourth_nonneg m a))
      (fun j _ => (hSum.sum_le_tsum (b j) (fun a _ => axisFourth_nonneg m a)).trans hCap)
    _ = _ := by simp [div_pow]

/-- A quadratic radial envelope at each site is sufficient for the
moving defect's square sum at scale delta to the ninth. -/
theorem moving_defect_l2_of_radial (delta C : ℝ) (hd : 0 < delta) (hd₁ : delta ≤ 1) (hC : 0 ≤ C)
    (f : Profile CubicSite) (hf : ∀ i, ‖f i‖ ≤ C * delta ^ 12 / (1 + delta ^ 2 * latticeTaxicab i)
      ^ 2) :
    SpatialBound 2 f (150 * C * delta ^ 9) := by
  constructor
  · positivity
  · intro s
    have hmesh : delta ^ 2 ≤ 1 := pow_le_one₀ hd.le hd₁
    calc
      _ ≤ ∑ i ∈ s, (C * delta ^ 12 / (1 + delta ^ 2 * latticeTaxicab i) ^ 2) ^ 2 :=
        sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hf i) 2)
      _ = C ^ 2 * delta ^ 24 * (∑ i ∈ s, 1 / (1 + delta ^ 2 * latticeTaxicab i) ^ 4) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
        ring
      _ ≤ C ^ 2 * delta ^ 24 * (28 / delta ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_left (moving_radial_fourth_sum _ (sq_pos_of_pos hd) hmesh s) (by
          positivity)
      _ = 21952 * (C ^ 2 * delta ^ 18) := by field_simp [hd.ne']; ring
      _ ≤ (150 * C * delta ^ 9) ^ 2 := by
        have h : 0 ≤ C ^ 2 * delta ^ 18 := by positivity
        nlinarith only [h]

/-- The existing action-tail estimate also applies to the inverse-square
weights obtained for a moving profile. The cube-root substitution affects
only the estimate, with every force term still evaluated by the action. -/
theorem native_force_tails_inverse_square (e V M R : ℝ) (A K P : ℂ)
    (he : |e| ≤ 1) (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hV : |V| ≤ M / R) (hA : ‖A‖ ≤ M / R ^ 2) (hK : ‖K‖ ≤ M / R ^ 2) (hP : ‖P‖ ≤ M / R ^ 2) :
    ‖psiTail e V A K P‖ ≤ (M ^ 2 / 19 + (19 + M) * M / 361 + 2 * M ^ 3) / R ^ 2 ∧
    ‖chiTail e V A K P‖ ≤
      (M ^ 3 + 20 * M ^ 2 / 361 + 3 * ((38 + M) * M) ^ 5 * (19 + M) / 19 ^ 8) / R ^ 2 := by
  let q := cubeRoot R
  have hq : 0 < q := cubeRoot_pos (by linarith)
  have hq3 : q ^ 3 = R := cubeRoot_cube (by linarith)
  have hq1 : 1 ≤ q := by
    have h : (1 : ℝ) ^ 3 ≤ q ^ 3 := by rw [one_pow, hq3]; exact hR
    exact (pow_le_pow_iff_left₀ zero_le_one hq.le (by decide : (3 : ℕ) ≠ 0)).mp h
  let w := 1 / q ^ 2
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hw1 : w ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hq1)
  have hw3 : w ^ 3 = 1 / R ^ 2 := by
    dsimp only [w]
    rw [div_pow, one_pow, ← pow_mul, show (2 : ℕ) * 3 = 3 * 2 by decide, pow_mul, hq3]
  have hv : |V| ≤ M * w := by
    refine hV.trans ?_
    rw [← hq3, div_eq_mul_inv, show w = (q ^ 2)⁻¹ by simp [w]]
    apply mul_le_mul_of_nonneg_left _ hM
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ q 2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 (sq_nonneg q)
  obtain ⟨hp, hc⟩ := native_force_tails_of_weight e V M w A K P he hM hw hw1 hv
    (by rw [hw3, ← div_eq_mul_one_div]; exact hA)
    (by rw [hw3, ← div_eq_mul_one_div]; exact hK)
    (by rw [hw3, ← div_eq_mul_one_div]; exact hP)
  rw [hw3, ← div_eq_mul_one_div] at hp hc
  exact ⟨hp, hc⟩


end
end C19Madelung
