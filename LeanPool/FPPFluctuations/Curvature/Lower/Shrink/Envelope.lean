/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.PowShrink.Secant
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Scale envelope bounds at the endpoints of a nearly stationary derivative window. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

private theorem shrink_endpoint_secondDiff (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (hm : Monotone (deriv (slopeCost μ)))
    (q : ℝ) {j l v : ℝ} (hjl : j + 2 ≤ l)
    (hne : (derivWindow μ q l).Nonempty)
    (ha : BddAbove (derivWindow μ q j)) (hb : BddBelow (derivWindow μ q j))
    (hleft : ∀ i ∈ ({j, l} : Set ℝ), deriv (slopeCost μ) (sInf (derivWindow μ q i)) =
      q - Real.exp (-i))
    (hright : ∀ i ∈ ({j, l} : Set ℝ), deriv (slopeCost μ) (sSup (derivWindow μ q i)) =
      q + Real.exp (-i))
    (hv : 0 ≤ v) (hw : windowWidth μ q j - windowWidth μ q l ≤ v / 2)
    (s : ℝ) (hs : s = sInf (derivWindow μ q l) ∨ s = sSup (derivWindow μ q l)) :
    Real.exp (-j) / 8 * v ≤ secondDiff μ s v := by
  have hle : j ≤ l := by linarith only [hjl]
  have hsub : derivWindow μ q l ⊆ derivWindow μ q j :=
    fun _ hs => (show |_ - q| ≤ Real.exp (-l) from hs).trans
      (Real.exp_le_exp.mpr (neg_le_neg hle))
  have hi := csInf_le_csInf hb hne hsub
  have hsup := csSup_le_csSup ha hne hsub
  have h : sInf (derivWindow μ q l) - sInf (derivWindow μ q j) ≤
        windowWidth μ q j - windowWidth μ q l ∧
      sSup (derivWindow μ q j) - sSup (derivWindow μ q l) ≤
        windowWidth μ q j - windowWidth μ q l := by
    unfold windowWidth
    constructor
    · linarith only [hsup]
    · linarith only [hi]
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
    have hm' := hm (show sInf (derivWindow μ q l) - v / 2 ≤
        sInf (derivWindow μ q j) by linarith only [h.1, hw])
    rw [hleft j (by simp)] at hm'
    rw [hleft l (by simp), sub_eq_add_neg]
    linarith only [hm', he]
  · left
    have hm' := hm (show sSup (derivWindow μ q j) ≤
        sSup (derivWindow μ q l) + v / 2 by linarith only [h.2, hw])
    rw [hright j (by simp)] at hm'
    rw [hright l (by simp)]
    linarith only [hm', he]

private theorem shrink_scaled_identity {n r R : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hR : 0 < R) :
    (n / r) ^ (1 / 10 : ℝ) * R =
      (n * (R ^ 2 / r)) ^ (1 / 10 : ℝ) * R ^ (4 / 5 : ℝ) := by
  rw [show n * (R ^ 2 / r) = n / r * R ^ 2 by ring,
    Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast_mul hR.le]
  norm_num
  rw [mul_assoc, ← Real.rpow_add hR]
  norm_num

private theorem shrink_move_bound {n r R u η : ℝ} (hn : 0 < n) (hr : 0 < r)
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
theorem shrink_endpoint_envelope_bound (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (hm : Monotone (deriv (slopeCost μ)))
    {l₀ c T : ℝ} (hc : 0 < c)
    (hend : ∀ q : ℝ, (∃ s₀ : ℝ, |s₀| ≤ 1 ∧ q = deriv (slopeCost μ) s₀) →
      ∀ i : ℝ, l₀ ≤ i →
      let a := sInf (derivWindow μ q i)
      let b := sSup (derivWindow μ q i)
      (derivWindow μ q i).Nonempty ∧ BddAbove (derivWindow μ q i) ∧
        BddBelow (derivWindow μ q i) ∧ |a| ≤ T ∧ |b| ≤ T ∧
        deriv (slopeCost μ) a = q - Real.exp (-i) ∧
        deriv (slopeCost μ) b = q + Real.exp (-i) ∧
        c * Real.exp (-4 * i) ≤ windowWidth μ q i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q l k n η : ℝ),
      (∃ s₀ : ℝ, |s₀| ≤ 1 ∧ q = deriv (slopeCost μ) s₀) →
      l₀ ≤ k → k + 2 ≤ l → 1 ≤ n →
      windowWidth μ q k - windowWidth μ q l ≤ η * windowWidth μ q l →
      (∀ j : ℝ, l₀ ≤ j → j ≤ k → windowWidth μ q j ≤ 2 * Real.exp (k - j) * windowWidth μ q l) →
      ∀ s : ℝ, (s = sInf (derivWindow μ q l) ∨ s = sSup (derivWindow μ q l)) →
      envelopeB μ (1 / 10) 1 n s ≤ Real.sqrt (2 * η * (n * windowWidth μ q l)) +
        C * (n * windowWidth μ q l) ^ (1 / 10 : ℝ) * Real.exp (k * (4 / 5)) := by
  obtain ⟨_, D, _, hD, hrough⟩ := scaleRA_rough_of_abs_le μ T
  let B := max 4 ((2 * D) ^ 2 / (c * Real.exp (-4 * l₀)) * 2)
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left ..)
  refine ⟨B ^ (1 / 10 : ℝ) * (8 : ℝ) ^ (4 / 5 : ℝ), by positivity,
    fun q l k n η hq hk hkl hn hsmall hearly s hs => ?_⟩
  let u := windowWidth μ q l
  have hl : l₀ ≤ l := by linarith only [hk, hkl]
  have hu : 0 < u := (mul_pos hc (Real.exp_pos _)).trans_le (hend q hq l hl).2.2.2.2.2.2.2
  have hs₀ : |s| ≤ T := by
    rcases hs with rfl | rfl
    · exact (hend q hq l hl).2.2.2.1
    · exact (hend q hq l hl).2.2.2.2.1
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
  · exact (shrink_move_bound hn₀ hr₀ hrn hR hvsmall).trans
      (le_add_of_nonneg_right (by positivity))
  have hv : 0 < v := by dsimp [v]; positivity
  have hstep (j : ℝ) (hj : l₀ ≤ j) (hjk : j ≤ k)
      (hjv : windowWidth μ q j - u ≤ v / 2) : R ≤ 8 * Real.exp j := by
    have hjdata := hend q hq j hj
    have hldata := hend q hq l hl
    have hbound := shrink_endpoint_secondDiff μ hd hm q
      (show j + 2 ≤ l by linarith only [hjk, hkl]) hldata.1 hjdata.2.1 hjdata.2.2.1
      (fun i hi => by
        rcases hi with (rfl | hi)
        · exact hjdata.2.2.2.2.2.1
        · rw [mem_singleton_iff.mp hi]
          exact hldata.2.2.2.2.2.1)
      (fun i hi => by
        rcases hi with (rfl | hi)
        · exact hjdata.2.2.2.2.2.2.1
        · rw [mem_singleton_iff.mp hi]
          exact hldata.2.2.2.2.2.2.1)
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
    rw [shrink_scaled_identity hn₀ hr₀ hR]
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
      ((hend q hq l₀ le_rfl).2.2.2.2.2.2.2).trans (hearly l₀ le_rfl hk)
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

end FPPCurvature
