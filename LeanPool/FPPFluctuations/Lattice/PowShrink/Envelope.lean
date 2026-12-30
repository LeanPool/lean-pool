/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.PowShrink.Secant
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.PowWidth.Comparison
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Scale envelope bounds at the endpoints of a nearly stationary derivative window. -/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem pow_shrink_endpoint_secondDiff (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (hm : Monotone (deriv (slopeCost μ)))
    (t : Icc (-1 : ℝ) 1) {j l v : ℝ} (hjl : j + 2 ≤ l)
    (hleft : ∀ i ∈ ({j, l} : Set ℝ), deriv (slopeCost μ) (sInf (powDerivativeWindow μ t i)) =
      deriv (slopeCost μ) t - Real.exp (-i))
    (hright : ∀ i ∈ ({j, l} : Set ℝ), deriv (slopeCost μ) (sSup (powDerivativeWindow μ t i)) =
      deriv (slopeCost μ) t + Real.exp (-i))
    (hv : 0 ≤ v) (hw : powWidth μ t j - powWidth μ t l ≤ v / 2)
    (s : ℝ) (hs : s = sInf (powDerivativeWindow μ t l) ∨ s = sSup (powDerivativeWindow μ t l)) :
    Real.exp (-j) / 8 * v ≤ secondDiff μ s v := by
  have hle : j ≤ l := by linarith only [hjl]
  have h := pow_derivativeWindow_extrema_sub_le_width_sub μ t hle
  have he : Real.exp (-l) ≤ Real.exp (-j) / 2 := by
    calc
      Real.exp (-l) ≤ Real.exp (-j - 2) := Real.exp_le_exp.mpr (by linarith only [hjl])
      _ = Real.exp (-j) * Real.exp (-2) := by rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ Real.exp (-j) / 2 := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
        have hh := Real.add_one_le_exp (2 : ℝ)
        linarith only [hh]
  have hh : Real.exp (-j) / 2 * v / 4 = Real.exp (-j) / 8 * v := by ring
  rw [← hh]
  apply pow_shrink_secondDiff_ge_of_deriv_gap μ hd s v _ hv
  rcases hs with rfl | rfl
  · right
    have hm' := hm (show sInf (powDerivativeWindow μ t l) - v / 2 ≤
        sInf (powDerivativeWindow μ t j) by linarith only [h.1, hw])
    rw [hleft j (by simp)] at hm'
    rw [hleft l (by simp), sub_eq_add_neg]
    linarith only [hm', he]
  · left
    have hm' := hm (show sSup (powDerivativeWindow μ t j) ≤
        sSup (powDerivativeWindow μ t l) + v / 2 by linarith only [h.2, hw])
    rw [hright j (by simp)] at hm'
    rw [hright l (by simp)]
    linarith only [hm', he]

private theorem pow_shrink_scaled_identity {n r R : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hR : 0 < R) :
    (n / r) ^ (1 / 10 : ℝ) * R =
      (n * (R ^ 2 / r)) ^ (1 / 10 : ℝ) * R ^ (4 / 5 : ℝ) := by
  rw [show n * (R ^ 2 / r) = n / r * R ^ 2 by ring,
    Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast_mul hR.le]
  norm_num
  rw [mul_assoc, ← Real.rpow_add hR]
  norm_num

private theorem pow_shrink_move_bound {n r R u η : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hrn : r ≤ n) (hR : 0 < R)
    (hv : R ^ 2 / r ≤ 2 * η * u) :
    (n / r) ^ (1 / 10 : ℝ) * R ≤ Real.sqrt (2 * η * (n * u)) := by
  have hs : Real.sqrt (n / r) * R = Real.sqrt (n / r * R ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
  calc
    _ ≤ Real.sqrt (n / r) * R := by
      rw [Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by rwa [le_div_iff₀ hr, one_mul]) (by norm_num)) hR.le
    _ = Real.sqrt (n * (R ^ 2 / r)) := by rw [hs]; congr 1; ring
    _ ≤ _ := Real.sqrt_le_sqrt (by
      convert mul_le_mul_of_nonneg_left hv hn.le using 1
      ring)

/-- At both endpoints of a failed shrink bound, the envelope splits into a short
displacement term and a term controlled by earlier derivative windows. -/
theorem pow_shrink_envelope_bound (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {l₀ c : ℝ} (hc : 0 < c)
    (hend : ∀ i : ℝ, l₀ ≤ i → ∀ t : Icc (-1 : ℝ) 1,
      let a := sInf (powDerivativeWindow μ t i)
      let b := sSup (powDerivativeWindow μ t i)
      |a| ≤ 3 / 2 ∧ |b| ≤ 3 / 2 ∧
        deriv (slopeCost μ) a = deriv (slopeCost μ) t - Real.exp (-i) ∧
        deriv (slopeCost μ) b = deriv (slopeCost μ) t + Real.exp (-i) ∧
        c * Real.exp (-4 * i) ≤ powWidth μ t i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : Icc (-1 : ℝ) 1) (l k n η : ℝ), l₀ ≤ k → k + 2 ≤ l →
      1 ≤ n →
      powWidth μ t k - powWidth μ t l ≤ η * powWidth μ t l →
      (∀ j : ℝ, l₀ ≤ j → j ≤ k → powWidth μ t j ≤ 2 * Real.exp (k - j) * powWidth μ t l) →
      ∀ s : ℝ, (s = sInf (powDerivativeWindow μ t l) ∨ s = sSup (powDerivativeWindow μ t l)) →
      envelopeB μ (1 / 10) 1 n s ≤ Real.sqrt (2 * η * (n * powWidth μ t l)) +
        C * (n * powWidth μ t l) ^ (1 / 10 : ℝ) * Real.exp (k * (4 / 5)) := by
  obtain ⟨hd, _⟩ := pow_slopeCost_deriv_holder μ hC1
  have hm := (pow_slopeCost_deriv_strictMono μ hS hd).monotone
  obtain ⟨_, D, _, hD, hrough⟩ := scaleRA_rough μ
  let B := max 4 ((2 * D) ^ 2 / (c * Real.exp (-4 * l₀)) * 2)
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left ..)
  refine ⟨B ^ (1 / 10 : ℝ) * (8 : ℝ) ^ (4 / 5 : ℝ), by positivity,
    fun t l k n η hk hkl hn hsmall hearly s hs => ?_⟩
  let u := powWidth μ t l
  have hl : l₀ ≤ l := by linarith only [hk, hkl]
  have hu : 0 < u := (mul_pos hc (Real.exp_pos _)).trans_le (hend l hl t).2.2.2.2
  have hs₀ : |s| ≤ 4 := by
    rcases hs with rfl | rfl
    · exact (hend l hl t).1.trans (by norm_num)
    · exact (hend l hl t).2.1.trans (by norm_num)
  apply envelopeB_le_of_forall μ hn s
  intro r hr hrn
  rw [scaleRA_one]
  let R := scaleR μ r s
  let v := R ^ 2 / r
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hRspec := scaleRA_spec μ (A := 1) zero_lt_one hr₀ s
  rw [scaleRA_one, one_pow, one_mul] at hRspec
  change 0 < R ∧ r * secondDiff μ s v = R at hRspec
  obtain ⟨hR, heq⟩ := hRspec
  change (n / r) ^ (1 / 10 : ℝ) * R ≤ _
  by_cases hvsmall : v ≤ 2 * η * u
  · exact (pow_shrink_move_bound hn₀ hr₀ hrn hR hvsmall).trans
      (le_add_of_nonneg_right (by positivity))
  have hv : 0 < v := by dsimp [v]; positivity
  have hstep (j : ℝ) (hj : l₀ ≤ j) (hjk : j ≤ k)
      (hjv : powWidth μ t j - u ≤ v / 2) : R ≤ 8 * Real.exp j := by
    have hbound := pow_shrink_endpoint_secondDiff μ hd hm t
      (show j + 2 ≤ l by linarith only [hjk, hkl])
      (fun i hi => (hend i (hi.elim (· ▸ hj) (· ▸ hl)) t).2.2.1)
      (fun i hi => (hend i (hi.elim (· ▸ hj) (· ▸ hl)) t).2.2.2.1)
      hv.le hjv s hs
    have hb := mul_le_mul_of_nonneg_left hbound hr₀.le
    rw [heq, show r * (Real.exp (-j) / 8 * v) = (Real.exp (-j) * R / 8) * R by
      dsimp [v]; field_simp] at hb
    have h : Real.exp (-j) * R / 8 ≤ 1 :=
      (mul_le_mul_iff_of_pos_right hR).mp (hb.trans_eq (one_mul R).symm)
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (by norm_num : (0 : ℝ) < 8),
      div_le_iff₀ (Real.exp_pos j)] at h
    linarith only [h]
  suffices hh : ∃ j : ℝ, l₀ ≤ j ∧ j ≤ k ∧ v ≤ B * Real.exp (k - j) * u ∧ R ≤ 8 * Real.exp j by
    obtain ⟨j, _, hjk, hvj, hRj⟩ := hh
    rw [pow_shrink_scaled_identity hn₀ hr₀ hR]
    refine le_trans ?_ (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    change (n * v) ^ (1 / 10 : ℝ) * R ^ (4 / 5 : ℝ) ≤ _
    calc
      _ ≤ (n * (B * Real.exp (k - j) * u)) ^ (1 / 10 : ℝ) *
          (8 * Real.exp j) ^ (4 / 5 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hvj hn₀.le) (by norm_num))
          (Real.rpow_le_rpow hR.le hRj (by norm_num)) (by positivity) (by positivity)
      _ = B ^ (1 / 10 : ℝ) * (8 : ℝ) ^ (4 / 5 : ℝ) *
          (n * u) ^ (1 / 10 : ℝ) * Real.exp ((k - j) / 10 + j * (4 / 5)) := by
        rw [show n * (B * Real.exp (k - j) * u) = B * (n * u) * Real.exp (k - j) by ring,
          Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          Real.mul_rpow hB.le (by positivity),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (Real.exp_pos _).le,
          ← Real.exp_mul, ← Real.exp_mul, Real.exp_add,
          show (k - j) * (1 / 10) = (k - j) / 10 by ring]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hjk])) (by
      positivity)
  by_cases hvk : v ≤ 4 * u
  · refine ⟨k, hk, le_rfl, ?_, hstep k hk le_rfl (by linarith only [hsmall, hvsmall])⟩
    rw [sub_self, Real.exp_zero, mul_one]
    exact hvk.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hu.le)
  let j := k - Real.log (v / (4 * u))
  have hjk : j ≤ k := sub_le_self _ (Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr
    (by simpa only [one_mul] using le_of_not_ge hvk)))
  by_cases hj : l₀ ≤ j
  · have hje : Real.exp (k - j) = v / (4 * u) := by
      rw [show k - j = Real.log (v / (4 * u)) by dsimp [j]; ring,
        Real.exp_log (by positivity)]
    have hve : 4 * Real.exp (k - j) * u = v := by rw [hje]; field_simp
    refine ⟨j, hj, hjk, ?_, hstep j hj hjk (by linarith only [hearly j hj hjk, hve, hu])⟩
    exact hve.ge.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le) hu.le)
  · have hje : Real.exp (k - l₀) ≤ v / (4 * u) := by
      rw [← Real.exp_log (show 0 < v / (4 * u) by positivity)]
      exact Real.exp_le_exp.mpr (by dsimp [j] at hj; linarith only [le_of_not_ge hj])
    have hvlo : 4 * Real.exp (k - l₀) * u ≤ v := by
      have hh := (le_div_iff₀ (show 0 < 4 * u by positivity)).mp hje
      linarith only [hh]
    have hRrough := (hrough s hs₀ 1 r le_rfl hr₀).2
    rw [scaleRA_one, one_pow, one_mul] at hRrough
    have hsqrt : 1 ≤ Real.sqrt r := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr
    have hRup : R ≤ 2 * D * Real.sqrt r := by
      have hd' := mul_le_mul_of_nonneg_left hsqrt hD.le
      linarith only [hRrough, hd']
    have hvup : v ≤ (2 * D) ^ 2 := by
      dsimp [v]
      rw [div_le_iff₀ hr₀]
      refine (pow_le_pow_left₀ hR.le hRup 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hr₀.le]
    have hlower : c * Real.exp (-4 * l₀) ≤ 2 * Real.exp (k - l₀) * u :=
      ((hend l₀ le_rfl t).2.2.2.2).trans (hearly l₀ le_rfl hk)
    refine ⟨l₀, le_rfl, hk, hvup.trans ?_,
      hstep l₀ le_rfl hk (by linarith only [hearly l₀ le_rfl hk, hvlo, hu])⟩
    have hmul := mul_le_mul_of_nonneg_left hlower
      (show 0 ≤ (2 * D) ^ 2 / (c * Real.exp (-4 * l₀)) by positivity)
    have hpos : 0 < c * Real.exp (-4 * l₀) := by positivity
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    exact hmul.trans (by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le) hu.le)

end FPPLattice
