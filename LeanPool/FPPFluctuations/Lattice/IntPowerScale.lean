/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.IntPowerScale.Comparison
import LeanPool.FPPFluctuations.Lattice.IntPowerScale.PowerAlgebra
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Power bounds and the deterministic inverse for the lattice scale

These bounds use the defining equation in `intrinsic.tex`, lines 101–106.
The power comparison and its inverse are the deterministic parts of the
power corollary (lines 127–133 and 636–637). The inverse uses the same
substitution as the argument at lines 629–631.
-/

public section

namespace FPPLattice

open CurvatureVariance

private theorem int_powerRadius_scaled_eq {p s b : ℝ} (hp : 1 < p) (hs : 0 < s) (hb : 0 < b) :
    let k := b⁻¹ ^ (2 * p - 1)⁻¹
    let R := k * s ^ ((p - 1) / (2 * p - 1))
    s * (b * (R ^ 2 / s) ^ p) = R := by
  dsimp only
  rw [mul_left_comm s, int_powerRadius_model hp hs (Real.rpow_pos_of_pos (inv_pos.mpr hb) _),
    ← mul_assoc, int_powerRadius_coefficient hp hb, one_mul]

theorem int_scaleR_rpow_bounds (μ : PtNorm 1) {p a b u₀ : ℝ}
    (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) (hu₀ : 0 < u₀) :
    ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ s₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
      (∀ u : ℝ, 0 < u → u ≤ u₀ → a * u ^ p ≤ secondDiff μ t u ∧
        secondDiff μ t u ≤ b * u ^ p) →
      ∀ s : ℝ, s₀ ≤ s →
        c * s ^ ((p - 1) / (2 * p - 1)) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ C * s ^ ((p - 1) / (2 * p - 1)) := by
  let c := b⁻¹ ^ (2 * p - 1)⁻¹
  let C := a⁻¹ ^ (2 * p - 1)⁻¹
  let s₀ := max 1 (max ((c ^ 2 / u₀) ^ (2 * p - 1)) ((C ^ 2 / u₀) ^ (2 * p - 1)))
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hb) _
  have hC : 0 < C := Real.rpow_pos_of_pos (inv_pos.mpr ha) _
  have hs₀ : 1 ≤ s₀ := le_max_left ..
  refine ⟨c, C, s₀, hc, hC, hs₀, ?_⟩
  intro t _ht h s hlarge
  have hs : 0 < s := zero_lt_one.trans_le (hs₀.trans hlarge)
  let r := c * s ^ ((p - 1) / (2 * p - 1))
  let R := C * s ^ ((p - 1) / (2 * p - 1))
  have hr : 0 < r := mul_pos hc (Real.rpow_pos_of_pos hs _)
  have hR : 0 < R := mul_pos hC (Real.rpow_pos_of_pos hs _)
  have hsmallr : r ^ 2 / s ≤ u₀ := int_powerRadius_displacement_le hp hu₀ hs
    ((le_max_left ..).trans ((le_max_right ..).trans hlarge))
  have hsmallR : R ^ 2 / s ≤ u₀ := int_powerRadius_displacement_le hp hu₀ hs
    ((le_max_right ..).trans ((le_max_right ..).trans hlarge))
  have hlow := (h _ (div_pos (pow_pos hr _) hs) hsmallr).2
  have hupp := (h _ (div_pos (pow_pos hR _) hs) hsmallR).1
  refine ⟨int_le_scaleR_of_mul_secondDiff_le μ hs t hr ?_,
    int_scaleR_le_of_le_mul_secondDiff μ hs t hR ?_⟩
  · exact (mul_le_mul_of_nonneg_left hlow hs.le).trans_eq (int_powerRadius_scaled_eq hp hs hb)
  · exact (int_powerRadius_scaled_eq hp hs ha).symm.le.trans (mul_le_mul_of_nonneg_left hupp hs.le)

private theorem int_secondDiff_pos_of_scaleR_le (μ : PtNorm 1) {C s₀ t u : ℝ}
    (hC : 0 < C) (hu : 0 < u)
    (hscale : ∀ s : ℝ, s₀ ≤ s → scaleR μ s t ≤ C * s ^ (1 / 3 : ℝ)) :
    0 < secondDiff μ t u := by
  by_contra! hnonpos
  let k := C + 1
  have hk : 0 < k := add_pos hC zero_lt_one
  let s := max (max 1 s₀) ((k ^ 2 / u) ^ (2 * (2 : ℝ) - 1))
  have hs₀ : s₀ ≤ s := (le_max_right 1 s₀).trans (le_max_left ..)
  have hs : 0 < s := zero_lt_one.trans_le ((le_max_left 1 s₀).trans (le_max_left ..))
  let R := k * s ^ (1 / 3 : ℝ)
  have hR : 0 < R := mul_pos hk (Real.rpow_pos_of_pos hs _)
  have hsmall : R ^ 2 / s ≤ u := by
    have h := int_powerRadius_displacement_le (p := 2) (by norm_num) hu hs (le_max_right ..)
    norm_num at h
    exact h
  have hdle := secondDiff_monotoneOn μ t (div_nonneg (sq_nonneg R) hs.le) hu.le hsmall
  have htest : s * secondDiff μ t (R ^ 2 / s) ≤ R :=
    (mul_nonpos_of_nonneg_of_nonpos hs.le (hdle.trans hnonpos)).trans hR.le
  have hstrict : C * s ^ (1 / 3 : ℝ) < R :=
    mul_lt_mul_of_pos_right (lt_add_of_pos_right C zero_lt_one) (Real.rpow_pos_of_pos hs _)
  exact hstrict.not_ge ((int_le_scaleR_of_mul_secondDiff_le μ hs t hR htest).trans (hscale s hs₀))

theorem int_secondDiff_quadratic_of_scaleR_le (μ : PtNorm 1) {C s₀ : ℝ} (hC : 0 < C) :
    ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
      (∀ s : ℝ, s₀ ≤ s → scaleR μ s t ≤ C * s ^ (1 / 3 : ℝ)) →
      ∀ u : ℝ, 0 < u → u ≤ u₀ → c * u ^ 2 ≤ secondDiff μ t u := by
  let L : ℝ := μ.val (pt2 0 1) + 1
  let M := max 1 s₀
  have hL : 0 < L := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have hD : 0 < M * L ^ 2 := mul_pos hM (pow_pos hL _)
  refine ⟨(C ^ 3)⁻¹, (M * L ^ 2)⁻¹, inv_pos.mpr (pow_pos hC _), inv_pos.mpr hD, ?_⟩
  intro t _ht hscale u hu hsmall
  have hd := int_secondDiff_pos_of_scaleR_le μ hC hu hscale
  let d := secondDiff μ t u
  change 0 < d at hd
  have hLip : d ≤ L * u := by
    have h := secondDiff_le_mul_abs μ t u
    rw [abs_of_pos hu] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu.le)
  have hMu : M * L ^ 2 * u ≤ 1 := by
    rw [← one_div] at hsmall
    rw [mul_comm _ u]
    exact (le_div_iff₀ hD).1 hsmall
  have hlarge : s₀ ≤ u / d ^ 2 := by
    refine (le_max_right 1 s₀).trans ((le_div_iff₀ (pow_pos hd 2)).2 ?_)
    calc
      M * d ^ 2 ≤ M * (L * u) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hLip 2) hM.le
      _ = (M * L ^ 2 * u) * u := by ring
      _ ≤ u := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hMu hu.le
  let s := u / d ^ 2
  have hs : 0 < s := div_pos hu (pow_pos hd _)
  have hroot : u / d = scaleR μ s t :=
    Provider.scaleR_unique μ hs t _ (div_pos hu hd) (mul_secondDiff_sq_div_eq μ t hu hd)
  have h := (hroot.le.trans (hscale s hlarge))
  have hcube := pow_le_pow_left₀ (div_nonneg hu.le hd.le) h 3
  have hpow : (s ^ (1 / 3 : ℝ)) ^ 3 = s := by
    rw [← Real.rpow_mul_natCast hs.le]
    norm_num only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.rpow_one]
  rw [mul_pow, hpow] at hcube
  have hscaled := mul_le_mul_of_nonneg_right hcube (div_nonneg (sq_nonneg d) hu.le)
  have hleft : (u / d) ^ 3 * (d ^ 2 / u) = u ^ 2 / d := by
    field_simp [hu.ne', hd.ne']
  have hright : C ^ 3 * s * (d ^ 2 / u) = C ^ 3 := by
    dsimp only [s]
    field_simp [hu.ne', hd.ne']
  rw [hleft, hright] at hscaled
  have hbound := (div_le_iff₀ hd).1 hscaled
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (pow_pos hC 3)).2 (hbound.trans_eq (mul_comm _ _))

theorem int_scaleR_displacement_small (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, s₀ ≤ s →
      0 < scaleR μ s t ^ 2 / s ∧ scaleR μ s t ^ 2 / s ≤ u₀ := by
  obtain ⟨m, hm, hmin⟩ := exists_le_secondDiff_of_strictConvex μ hS 1 u₀ hu₀
  refine ⟨max 1 (u₀ / m ^ 2), le_max_left .., ?_⟩
  intro t ht s hlarge
  have hs : 0 < s := zero_lt_one.trans_le ((le_max_left ..).trans hlarge)
  have hroot := (Provider.scaleR_spec μ hs t).1
  refine ⟨div_pos (pow_pos hroot _) hs, ?_⟩
  have htest : 0 < Real.sqrt (s * u₀) := Real.sqrt_pos.2 (mul_pos hs hu₀)
  have hsq : Real.sqrt (s * u₀) ^ 2 = s * u₀ := Real.sq_sqrt (mul_nonneg hs.le hu₀.le)
  have hdisp : Real.sqrt (s * u₀) ^ 2 / s = u₀ := by
    rw [hsq, mul_div_cancel_left₀ _ hs.ne']
  have hd := hmin t ht
  have hlu : u₀ ≤ s * m ^ 2 := (div_le_iff₀ (pow_pos hm _)).1 ((le_max_right ..).trans hlarge)
  have hcompare : s * u₀ ≤ (s * secondDiff μ t u₀) ^ 2 := by
    calc
      s * u₀ ≤ s * (s * m ^ 2) := mul_le_mul_of_nonneg_left hlu hs.le
      _ = (s * m) ^ 2 := by ring
      _ ≤ (s * secondDiff μ t u₀) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hs.le hm.le) (mul_le_mul_of_nonneg_left hd hs.le) 2
  have htestle : Real.sqrt (s * u₀) ≤ s * secondDiff μ t u₀ := by
    exact (Real.sqrt_le_sqrt hcompare).trans_eq
      (Real.sqrt_sq (mul_nonneg hs.le (hm.le.trans hd)))
  have hR := int_scaleR_le_of_le_mul_secondDiff μ hs t htest (by rwa [hdisp])
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hroot.le hR 2) hs.le).trans_eq hdisp

theorem int_scaleR_growth_ge_of_secondDiff_le (μ : PtNorm 1) {p b u₀ : ℝ}
    (hp : 1 < p) (hb : 0 < b) (hu₀ : 0 < u₀)
    (h : ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ u₀ → secondDiff μ t u ≤ b * u ^ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      c * s ^ ((p - 1) / (2 * p - 1)) ≤ scaleR μ s t := by
  let k := b⁻¹ ^ (2 * p - 1)⁻¹
  let c := min (Real.sqrt u₀) k
  have hc : 0 < c := lt_min (Real.sqrt_pos.2 hu₀) (Real.rpow_pos_of_pos (inv_pos.mpr hb) _)
  refine ⟨c, hc, ?_⟩
  intro t ht s hs₁
  have hs := zero_lt_one.trans_le hs₁
  have hq : 0 ≤ 2 * p - 1 := by linarith only [hp]
  let R := c * s ^ ((p - 1) / (2 * p - 1))
  have hR : 0 < R := mul_pos hc (Real.rpow_pos_of_pos hs _)
  have hbase : c ^ 2 / u₀ ≤ 1 := (div_le_one hu₀).2
    ((pow_le_pow_left₀ hc.le (min_le_left ..) 2).trans_eq (Real.sq_sqrt hu₀.le))
  have hlarge : (c ^ 2 / u₀) ^ (2 * p - 1) ≤ s :=
    (Real.rpow_le_rpow (div_nonneg (sq_nonneg c) hu₀.le) hbase hq).trans
      ((Real.one_rpow _).le.trans hs₁)
  have hsmall : R ^ 2 / s ≤ u₀ := int_powerRadius_displacement_le hp hu₀ hs hlarge
  have hcoef : b * c ^ (2 * p - 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc.le (min_le_right ..) hq) hb.le).trans_eq
      (int_powerRadius_coefficient hp hb)
  apply int_le_scaleR_of_mul_secondDiff_le μ hs t hR
  calc
    s * secondDiff μ t (R ^ 2 / s) ≤ s * (b * (R ^ 2 / s) ^ p) :=
      mul_le_mul_of_nonneg_left (h t ht _ (div_pos (pow_pos hR _) hs) hsmall) hs.le
    _ = (b * c ^ (2 * p - 1)) * R := by
      rw [mul_left_comm s, int_powerRadius_model hp hs hc, ← mul_assoc]
    _ ≤ R := mul_le_of_le_one_left hR.le hcoef

end FPPLattice

end
