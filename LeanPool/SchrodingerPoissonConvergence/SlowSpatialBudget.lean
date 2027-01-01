/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.IncomingEnergy

/-! # Infinite-lattice summation at the macroscopic scale -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset Stage1Native.SharedAction
noncomputable section

/-- One-dimensional weight at the chosen slow spatial scale. -/
def axisEnvelope (eps : ℝ) (m : ℤ) : ℝ :=
  1 / ((1 + eps * (m.natAbs : ℝ)) * (1 + eps * ((m.natAbs : ℝ) + 1)))

/-- A separable squared envelope with volume of order `eps⁻³`. -/
def slowSquaredEnvelope (eps : ℝ) (i : CubicSite) : ℝ :=
  ∏ d : Fin 3, axisEnvelope eps (i d)

private theorem axisEnvelope_nonneg (eps : ℝ) (he : 0 ≤ eps) (m : ℤ) :
    0 ≤ axisEnvelope eps m := by
  unfold axisEnvelope
  positivity

theorem slow_squared_envelope_nonneg (eps : ℝ) (he : 0 ≤ eps) (i : CubicSite) :
    0 ≤ slowSquaredEnvelope eps i :=
  prod_nonneg (fun j _ => axisEnvelope_nonneg eps he (i j))

/-- A radial decay bound of sixth order is dominated by the product
    envelope used in the defect estimates. -/
theorem slow_squared_envelope_radial (eps R : ℝ) (he : 0 ≤ eps) (he₁ : eps ≤ 1)
    (hR : 0 ≤ R) (i : CubicSite) (hr : ∀ j, eps * ((i j).natAbs : ℝ) ≤ R) :
    1 / (1 + R) ^ 6 ≤ 64 * slowSquaredEnvelope eps i := by
  let b := 1 + R
  have hb : 0 < b := by dsimp only [b]; positivity
  have hl (j : Fin 3) : 1 / (2 * b) ^ 2 ≤ axisEnvelope eps (i j) := by
    unfold axisEnvelope
    let a : ℝ := (i j).natAbs
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have h₁ : 1 + eps * a ≤ 2 * b := by dsimp only [b]; linarith only [hr j, hR]
    have h₂ : 1 + eps * (a + 1) ≤ 2 * b := by dsimp only [b]; nlinarith only [hr j, he₁, hR]
    exact one_div_le_one_div_of_le (by positivity)
      (by rw [pow_two]; exact mul_le_mul h₁ h₂ (by positivity) (by positivity))
  have hprod := prod_le_prod₀ (s := (univ : Finset (Fin 3)))
    (fun _ _ => show 0 ≤ 1 / (2 * b) ^ 2 by positivity) (fun j _ => hl j)
  simp only [prod_const, card_univ, Fintype.card_fin] at hprod
  change (1 / (2 * b) ^ 2) ^ 3 ≤ slowSquaredEnvelope eps i at hprod
  have heq : 64 * (1 / (2 * b) ^ 2) ^ 3 = 1 / (1 + R) ^ 6 := by
    change 64 * (1 / (2 * b) ^ 2) ^ 3 = 1 / b ^ 6
    field_simp [hb.ne']
    ring
  rw [← heq]
  exact mul_le_mul_of_nonneg_left hprod (by norm_num)

private theorem axis_envelope_sum (eps : ℝ) (he : 0 < eps) :
    Summable (axisEnvelope eps) ∧ (∑' m : ℤ, axisEnvelope eps m) ≤ 2 / eps := by
  let f (n : ℕ) := axisEnvelope eps (n : ℤ)
  let g (n : ℕ) : ℝ := 1 / (eps * (1 + eps * (n : ℝ)))
  have hstep (n : ℕ) : f n = g n - g (n + 1) := by
    have hp : 0 < 1 + eps * (n : ℝ) := by positivity
    have hq : 0 < 1 + eps * ((n : ℝ) + 1) := by positivity
    simp only [f, g, axisEnvelope, Int.natAbs_natCast, Nat.cast_succ]
    field_simp [he.ne', hp.ne', hq.ne']
    ring
  have hrange (N : ℕ) : (∑ n ∈ range N, f n) ≤ 1 / eps := by
    simp_rw [hstep]
    rw [sum_range_sub']
    have h0 : g 0 = 1 / eps := by simp [g]
    have hg : 0 ≤ g N := by dsimp only [g]; positivity
    rw [h0]
    exact sub_le_self _ hg
  have hf₀ (n : ℕ) : 0 ≤ f n := axisEnvelope_nonneg eps he.le n
  have hf : Summable f := summable_of_sum_range_le hf₀ hrange
  have hs (n : ℕ) : axisEnvelope eps (-(n + 1 : ℤ)) = f (n + 1) := by
    change axisEnvelope eps (-((n + 1 : ℕ) : ℤ)) = f (n + 1)
    simp only [axisEnvelope, Int.natAbs_neg, f]
  have hf₁ : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hf
  have ha : Summable (axisEnvelope eps) := .of_nat_of_neg_add_one hf (by simpa only [hs] using hf₁)
  have hb := Real.tsum_le_of_sum_range_le hf₀ hrange
  have hc : (∑' n : ℕ, f (n + 1)) ≤ ∑' n : ℕ, f n := by
    rw [← hf.sum_add_tsum_nat_add 1]
    simpa only [sum_range_one] using le_add_of_nonneg_left (hf₀ 0)
  refine ⟨ha, ?_⟩
  rw [← tsum_nat_add_neg_add_one ha]
  simp only [hs]
  rw [hf.tsum_add hf₁]
  change (∑' n, f n) + (∑' n : ℕ, f (n + 1)) ≤ _
  calc
    _ ≤ 1 / eps + 1 / eps := add_le_add hb (hc.trans hb)
    _ = _ := by ring

theorem slow_squared_envelope_sum (eps : ℝ) (he : 0 < eps) (s : Finset CubicSite) :
    (∑ i ∈ s, slowSquaredEnvelope eps i) ≤ (2 / eps) ^ 3 := by
  classical
  let b (j : Fin 3) := s.image (fun i => i j)
  have hs : s ⊆ Fintype.piFinset b := by
    intro i hi
    exact Fintype.mem_piFinset.2 (fun j => mem_image_of_mem (fun k => k j) hi)
  have h0 (i : CubicSite) : 0 ≤ slowSquaredEnvelope eps i :=
    prod_nonneg (fun j _ => axisEnvelope_nonneg eps he.le (i j))
  obtain ⟨hsum, hnum⟩ := axis_envelope_sum eps he
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => h0 i)).trans ?_
  simp only [slowSquaredEnvelope, ← prod_univ_sum]
  calc
    _ ≤ ∏ _j : Fin 3, (2 / eps) := prod_le_prod₀
      (fun j _ => sum_nonneg (fun m _ => axisEnvelope_nonneg eps he.le m))
      (fun j _ => (hsum.sum_le_tsum (b j) (fun m _ => axisEnvelope_nonneg eps he.le m)).trans hnum)
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin]

/-- Pointwise sixth-order decay becomes a `delta⁹` square-sum norm when
    the macroscopic spacing is `eps = delta²`. This accounts for all sites,
    including the sampled tails, and the bound uses no finite-box cutoff. -/
theorem normalized_defect_l2_of_decay (delta C : ℝ) (hd : 0 < delta) (hC : 0 ≤ C)
    (f : Profile CubicSite) (hf : ∀ i, ‖f i‖ ^ 2 ≤ C ^ 2 * delta ^ 24 * slowSquaredEnvelope (delta
      ^ 2) i) :
    SpatialBound 2 f (3 * C * delta ^ 9) := by
  refine ⟨by positivity, fun s => ?_⟩
  calc
    _ ≤ ∑ i ∈ s, C ^ 2 * delta ^ 24 * slowSquaredEnvelope (delta ^ 2) i := sum_le_sum (fun i _ =>
      hf i)
    _ = C ^ 2 * delta ^ 24 * (∑ i ∈ s, slowSquaredEnvelope (delta ^ 2) i) := by rw [mul_sum]
    _ ≤ C ^ 2 * delta ^ 24 * (2 / delta ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left (slow_squared_envelope_sum (delta ^ 2) (sq_pos_of_pos hd) s) (by
        positivity)
    _ = 8 * C ^ 2 * delta ^ 18 := by field_simp [hd.ne']; ring
    _ ≤ (3 * C * delta ^ 9) ^ 2 := by
      have h := mul_nonneg (sq_nonneg C) (pow_nonneg hd.le 18)
      nlinarith only [h]

end
end C19SchrodingerPoisson
