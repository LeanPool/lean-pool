/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
import LeanPool.FPPFluctuations.Lattice.IntCoordinates
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Deterministic bounds on the reduced norm and the entrance penalty
in the physical coordinates of the domain comparison. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

theorem int_nomeet_reduced_norm_lower (μ : PtNorm 1) (n : ℕ+) (N : ℕ) (hN : 0 < N)
    (t γ : ℝ) (hγ : |γ| ≤ 1) (z : ℝ) :
    let q := scaleR μ (n : ℕ) t
    (-(2 * q * ((N : ℝ) / (n : ℕ)))) ≤
      μ.val (pt2 N z) - ((N : ℝ) * slopeCost μ t + intNomeetTilt μ n t γ * (z - t * N)) := by
  let s : ℝ := (n : ℕ)
  let q := scaleR μ s t
  let r : ℝ := N / s
  let x := (z - t * N) / q ^ 2
  have hs : 0 < s := by
    change (0 : ℝ) < (n : ℕ)
    exact_mod_cast n.pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hq, hqeq⟩ : 0 < q ∧ s * secondDiff μ t (q ^ 2 / s) = q := scaleR_spec μ hs t
  have hr : 0 < r := div_pos hN' hs
  have hwidth : 0 < q ^ 2 := pow_pos hq 2
  have hdiff : 0 < secondDiff μ t (q ^ 2 / s) := by
    exact pos_of_mul_pos_right (hqeq.symm ▸ hq) hs.le
  have hsr : s * r = N := by dsimp [r]; field_simp
  have hx : q ^ 2 * x = z - t * N := by dsimp only [x]; field_simp [hq.ne']
  have hpt : t * (s * r) + q ^ 2 * x = z := by rw [hsr, hx]; ring
  have ha := int_reduced_norm μ hs hq hwidth hr t x hqeq
  rw [hpt, hsr, hx] at ha
  have hl := (reducedSlopeCost_bounds μ (div_pos hwidth hs) hdiff).2.2.2.2.2 (x / r)
  have he := mul_le_mul_of_nonneg_left hl hr.le
  rw [abs_div, abs_of_pos hr, mul_sub, show r * (|x| / r) = |x| by field_simp] at he
  have hqmul := mul_le_mul_of_nonneg_left he hq.le
  have hshape := (div_eq_iff hq.ne').mp ha
  have htilt : γ / q * (z - t * N) ≤ q * |x| := by
    rw [← hx]
    have hmul : γ * x ≤ |x| := (le_abs_self (γ * x)).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg x) hγ)
    calc
      _ = q * (γ * x) := by field_simp [hq.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul hq.le
  change -(2 * q * r) ≤ μ.val (pt2 N z) -
    ((N : ℝ) * slopeCost μ t + (symmSecant μ t (q ^ 2 / s) + γ / q) * (z - t * N))
  linarith only [hshape, hqmul, htilt]

theorem int_nomeet_rounded_norm_upper (μ : PtNorm 1) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    μ.val (pt2 N (round (t * N) : ℤ)) ≤
      (N : ℝ) * slopeCost μ t + μ.val (pt2 0 1) / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let j : ℤ := round (t * N)
  have hr : |(j : ℝ) - t * N| ≤ 1 / 2 :=
    (abs_sub_comm _ _).trans_le (abs_sub_round _)
  rw [powTree_norm_pt2_of_pos μ (X := (N : ℝ)) hN']
  apply (le_add_of_sub_left_le ?_)
  have hl := abs_slopeCost_sub_le μ ((j : ℝ) / N) t
  have hh : |(j : ℝ) / N - t| = |(j : ℝ) - t * N| / N := by
    rw [← abs_of_pos hN', ← abs_div, abs_of_pos hN']
    congr 1
    field_simp
  rw [hh] at hl
  have hu := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl) hN'.le
  rw [show (N : ℝ) * (μ.val (pt2 0 1) * (|(j : ℝ) - t * N| / N)) =
    μ.val (pt2 0 1) * |(j : ℝ) - t * N| by field_simp] at hu
  change (N : ℝ) * slopeCost μ ((j : ℝ) / N) - (N : ℝ) * slopeCost μ t ≤ _
  have hv := mul_le_mul_of_nonneg_left hr (apply_nonneg μ.val (pt2 0 1))
  linarith only [hu, hv]

theorem int_nomeet_infDist_lower {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    |x| - max |a| |b| ≤ Metric.infDist x (Icc a b) := by
  apply (Metric.le_infDist (nonempty_Icc.mpr hab)).mpr
  intro y hy
  rw [Real.dist_eq]
  have hy' : |y| ≤ max |a| |b| := by
    apply abs_le.mpr
    constructor
    · linarith only [hy.1, neg_le_abs a, le_max_left |a| |b|]
    · exact hy.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
  linarith only [hy', abs_sub_abs_le_abs_sub x y]

theorem int_nomeet_penalty_bounds {q M a b x : ℝ} (hq : 0 < q) (hM : 0 ≤ M) (hab : a ≤ b) :
    M * |x| / q - q * M * max |a| |b| ≤ q * M * Metric.infDist (x / q ^ 2) (Icc a b) ∧
    q * M * Metric.infDist (x / q ^ 2) (Icc a b) ≤ M * |x| / q + q * M * |a| := by
  have hmul : q * M * |x / q ^ 2| = M * |x| / q := by
    rw [abs_div, abs_of_pos (pow_pos hq 2)]
    field_simp
  constructor
  · have hh := mul_le_mul_of_nonneg_left (int_nomeet_infDist_lower hab (x / q ^ 2))
      (mul_nonneg hq.le hM)
    rwa [mul_sub, hmul] at hh
  · have hd := Metric.infDist_le_dist_of_mem (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
      (x := x / q ^ 2)
    rw [Real.dist_eq] at hd
    have hh := mul_le_mul_of_nonneg_left (hd.trans (abs_sub_le (x / q ^ 2) 0 a)) (mul_nonneg hq.le
      hM)
    simpa only [sub_zero, zero_sub, abs_neg, mul_add, hmul] using hh

theorem int_nomeet_scale_inv_le (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (scaleR μ s t)⁻¹ ≤ μ.val (pt2 0 1) := by
  obtain ⟨hq, hqeq⟩ := scaleR_spec μ hs t
  let u := scaleR μ s t ^ 2 / s
  have hu : 0 ≤ u := by positivity
  have hd := secondDiff_le_mul_abs μ t u
  rw [abs_of_nonneg hu] at hd
  have hh := mul_le_mul_of_nonneg_left hd hs.le
  change s * secondDiff μ t (scaleR μ s t ^ 2 / s) ≤ _ at hh
  rw [hqeq] at hh
  have he : s * (μ.val (pt2 0 1) * u) = μ.val (pt2 0 1) * scaleR μ s t ^ 2 := by
    dsimp [u]
    field_simp
  rw [he] at hh
  apply (inv_le_iff_one_le_mul₀ hq).2
  exact (le_of_mul_le_mul_right (by simpa only [one_mul, pow_two, mul_assoc] using hh) hq)

theorem int_nomeet_domain_cast_tendsto : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

theorem int_nomeet_domain_eventually_length (h : ℝ) (hh : 0 < h) :
    ∀ᶠ n : ℕ+ in atTop, h / 2 * (n : ℕ) ≤ (intNomeetLength n h : ℝ) ∧
      (intNomeetLength n h : ℝ) ≤ h * (n : ℕ) := by
  filter_upwards [int_nomeet_domain_cast_tendsto.eventually_ge_atTop (2 / h)] with n hn
  have hn₀ : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
  have hcut := Nat.lt_floor_add_one (a := h * (n : ℕ))
  have hN := Nat.floor_le (mul_nonneg hh.le hn₀)
  have he := (div_le_iff₀ hh).mp hn
  change h / 2 * (n : ℕ) ≤ (⌊h * ((n : ℕ) : ℝ)⌋₊ : ℝ) ∧ _
  exact ⟨by linarith only [hcut, he], hN⟩

theorem int_nomeet_domain_cutoff_le (n : ℕ+) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    intNomeetCutoff n ξ ≤ (n : ℕ) := by
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  exact Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le hn (by linarith only [hξ] : 1 - ξ / 2 ≤ 1))

theorem int_nomeet_domain_eventually_penalty (μ : PtNorm 1) {C ξ : ℝ}
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 6)
    (hupper : ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
      scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
    (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ+ in atTop, ∀ t : ℝ, |t| ≤ 1 →
      D * ((n : ℕ) : ℝ) ^ (1 / 2 + ξ / 4) ≤
        (intNomeetCutoff n ξ : ℝ) / scaleR μ (n : ℕ) t := by
  have hpow := (tendsto_rpow_atTop (show 0 < ξ / 4 by positivity)).comp
    int_nomeet_domain_cast_tendsto
  filter_upwards [hpow.eventually_ge_atTop (D * C + 1)] with n hn t ht
  let s : ℝ := (n : ℕ)
  let q := scaleR μ s t
  have hs : 1 ≤ s := by change (1 : ℝ) ≤ (n : ℕ); exact_mod_cast n.pos
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hq : 0 < q := (scaleR_spec μ hs' t).1
  let a := 1 - 3 * ξ / 4
  have ha : 0 ≤ a := by dsimp [a]; linarith only [hξ']
  have hsa : 1 ≤ s ^ a := Real.one_le_rpow hs ha
  have hlarge : D * C + 1 ≤ s ^ (ξ / 4) := hn
  have hcut : s ^ (1 - ξ / 2) < (intNomeetCutoff n ξ : ℝ) + 1 := Nat.lt_floor_add_one _
  apply (le_div_iff₀ hq).2
  calc
    _ ≤ D * s ^ (1 / 2 + ξ / 4) * (C * s ^ (1 / 2 - ξ)) :=
      mul_le_mul_of_nonneg_left (hupper n t ht) (by positivity)
    _ = D * C * s ^ a := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hs']
      congr 2
      dsimp [a]
      ring
    _ ≤ s ^ (1 - ξ / 2) - 1 := by
      rw [show 1 - ξ / 2 = a + ξ / 4 by dsimp [a]; ring, Real.rpow_add hs']
      have hm := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hs'.le a)
      linarith only [hm, hsa]
    _ ≤ _ := by linarith only [hcut]

end FPPLattice
