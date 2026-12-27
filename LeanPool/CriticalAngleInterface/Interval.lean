/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalAngleInterface.Basic
import LeanPool.ColdFrontMeasured.Attenuation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Critical angle interface: interval feasibility

A readout at nonnegative width lies in the positive algebraic range up to the
sharp sine. An algebraic interval readout gives sharp width bounds, with zero
as the lower width when the interval reaches the sharp sine.

A physical transmitted sine must also be at most one. For each band, intersect
its upper endpoint with both the sharp sine and one before inverting. Two bands
have a common physical width precisely when both clipped bands are nonempty
and the resulting width intervals overlap.

Candidate model only. Claims only what Lean proves.
No added numbers: declared inputs only.
Greg D. Partin's C19 foundation is credited
distinctly; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout.
-/

namespace LeanPool.CriticalAngleInterface

public section

theorem recoveredWidth_anti_readout {r H s t1 t2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hsin : 0 < s)
    (h1 : 0 < t1) (h : t1 < t2) :
    recoveredWidth r H s t2 < recoveredWidth r H s t1 := by
  simp only [recoveredWidth]
  have hnum : 0 < r * s := Rat.mul_pos hr hsin
  have hdiv : r * s / t2 < r * s / t1 := by
    rw [div_lt_div_iff₀ (by grind) h1]
    have h2 := Rat.mul_lt_mul_of_pos_left h hnum
    grind
  have h3 := Rat.mul_lt_mul_of_pos_left
    (show r * s / t2 - 1 < r * s / t1 - 1 by grind) hH
  grind

theorem recoveredWidth_anti_readout_le {r H s t1 t2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hsin : 0 < s)
    (h1 : 0 < t1) (h : t1 ≤ t2) :
    recoveredWidth r H s t2 ≤ recoveredWidth r H s t1 := by
  by_cases he : t1 = t2
  · rw [he]
  · have hlt : t1 < t2 := by grind
    have := recoveredWidth_anti_readout hr hH hsin h1 hlt
    grind

theorem recoveredWidth_nonneg_of_le_sharp
    {r H s t : Rat} (hH : 0 < H) (ht : 0 < t)
    (h : t ≤ r * s) : 0 ≤ recoveredWidth r H s t := by
  simp only [recoveredWidth]
  have hdiv : (1 : Rat) ≤ r * s / t := by
    rw [le_div_iff₀ ht]
    grind
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (show (0 : Rat) ≤ r * s / t - 1 by grind)
    (by grind : (0 : Rat) ≤ H)
  grind

theorem recoveredWidth_nonpos_of_sharp_le
    {r H s t : Rat} (hH : 0 < H) (ht : 0 < t)
    (h : r * s ≤ t) : recoveredWidth r H s t ≤ 0 := by
  simp only [recoveredWidth]
  have hdiv : r * s / t ≤ 1 := by
    rw [div_le_iff₀ ht]
    grind
  have h2 := mul_nonpos_of_nonneg_of_nonpos
    (by grind : (0 : Rat) ≤ H)
    (show r * s / t - 1 ≤ 0 by grind)
  grind

theorem recoveredWidth_at_sharp {r H s : Rat}
    (hr : 0 < r) (hsin : 0 < s) :
    recoveredWidth r H s (r * s) = 0 := by
  simp only [recoveredWidth]
  have hne : r * s ≠ 0 := by
    have hpos := Rat.mul_pos hr hsin
    grind
  grind

theorem interval_readout_bounds {r H sigma s lo hi : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) (hlo : 0 < lo)
    (h1 : lo ≤ transSine r H sigma s)
    (h2 : transSine r H sigma s ≤ hi) :
    max 0 (recoveredWidth r H s hi) ≤ sigma
      ∧ sigma ≤ recoveredWidth r H s lo
      ∧ 0 ≤ recoveredWidth r H s lo
      ∧ (hi ≤ r * s
          → recoveredWidth r H s lo
              - max 0 (recoveredWidth r H s hi)
            = H * (r * s / lo - r * s / hi))
      ∧ (r * s ≤ hi
          → max 0 (recoveredWidth r H s hi) = 0)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ t ≤ r * s
          ∧ recoveredWidth r H s t
            = max 0 (recoveredWidth r H s hi))
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ t ≤ r * s
          ∧ recoveredWidth r H s t
            = recoveredWidth r H s lo)
      ∧ (∀ x : Rat,
          max 0 (recoveredWidth r H s hi) ≤ x
          → x ≤ recoveredWidth r H s lo
          → ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ t ≤ r * s
            ∧ recoveredWidth r H s t = x) := by
  have hrec := recoveredWidth_at hr hH hs hsin
  have htpos : 0 < transSine r H sigma s :=
    transSine_pos hr hH hs hsin
  have hhi : 0 < hi := by grind
  have hsharp : transSine r H sigma s ≤ r * s :=
    transSine_le_sharp hr hH hs hsin.le
  have hlo_sharp : lo ≤ r * s := by grind
  have hupper : sigma ≤ recoveredWidth r H s lo := by
    have h := recoveredWidth_anti_readout_le hr hH hsin
      hlo h1
    rw [hrec] at h
    exact h
  have hlower_raw : recoveredWidth r H s hi ≤ sigma := by
    have h := recoveredWidth_anti_readout_le hr hH hsin
      htpos h2
    rw [hrec] at h
    exact h
  have hlower : max 0 (recoveredWidth r H s hi) ≤ sigma := by
    grind
  have hrec_lo_nonneg : 0 ≤ recoveredWidth r H s lo :=
    recoveredWidth_nonneg_of_le_sharp hH hlo hlo_sharp
  refine ⟨hlower, hupper, hrec_lo_nonneg, ?_, ?_, ?_,
    ⟨lo, by grind, by grind, hlo_sharp, rfl⟩, ?_⟩
  · intro hhi_sharp
    have hnonneg : 0 ≤ recoveredWidth r H s hi :=
      recoveredWidth_nonneg_of_le_sharp hH hhi hhi_sharp
    have hmax : max 0 (recoveredWidth r H s hi)
        = recoveredWidth r H s hi := by grind
    rw [hmax]
    simp only [recoveredWidth]
    grind
  · intro hsharp_hi
    have hnonpos : recoveredWidth r H s hi ≤ 0 :=
      recoveredWidth_nonpos_of_sharp_le hH hhi hsharp_hi
    grind
  · refine ⟨min hi (r * s), ?_, by grind, by grind, ?_⟩
    · exact le_min (h1.trans h2) hlo_sharp
    · by_cases hcase : hi ≤ r * s
      · have hmin : min hi (r * s) = hi := by grind
        have hnonneg : 0 ≤ recoveredWidth r H s hi :=
          recoveredWidth_nonneg_of_le_sharp hH hhi hcase
        rw [hmin]
        grind
      · have hmin : min hi (r * s) = r * s := by grind
        have hnonpos : recoveredWidth r H s hi ≤ 0 :=
          recoveredWidth_nonpos_of_sharp_le hH hhi
            (by grind)
        rw [hmin, recoveredWidth_at_sharp hr hsin]
        grind
  · intro x hx1 hx2
    have hx_nonneg : 0 ≤ x := by grind
    refine ⟨transSine r H x s, ?_, ?_,
      transSine_le_sharp hr hH hx_nonneg hsin.le,
      recoveredWidth_at hr hH hx_nonneg hsin⟩
    · exact Rat.not_lt.mp fun below =>
        (not_lt_of_ge hx2) ((transSine_lt_iff_width hH hx_nonneg hlo).mp below)
    · by_cases hle : transSine r H x s ≤ hi
      · exact hle
      · have hanti := recoveredWidth_anti_readout
          hr hH hsin hhi
          (by grind : hi < transSine r H x s)
        rw [recoveredWidth_at hr hH hx_nonneg hsin]
          at hanti
        grind

private theorem readout_at_scaled_bounce {r H s lo x : Rat}
    (hH : 0 < H) (hlo : 0 ≤ lo) (hx : lo ≤ x) :
    transSine r H x s = 2 * transSine r H lo s *
      ColdFrontMeasured.rEff 3 ((x - lo) / (H + lo)) := by
  have half : ColdFrontMeasured.bounceOf (3 : Rat) = 1 / 2 := by
    norm_num [ColdFrontMeasured.bounceOf]
  rw [transSine_shifted_load hH hlo hx]
  unfold ColdFrontMeasured.rEff ColdFrontMeasured.atten
  rw [half]
  ring

/-- The readout interval is a rescaled coherent-bounce image at fixed impedance ratio. -/
theorem interval_width_bounds {r H s lo hi x : Rat}
    (hr : 0 < r) (hH : 0 < H) (hsin : 0 < s)
    (hlo : 0 ≤ lo) (hhi : lo ≤ hi)
    (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    transSine r H hi s ≤ transSine r H x s
      ∧ transSine r H x s ≤ transSine r H lo s
      ∧ transSine r H lo s - transSine r H hi s
          = r * H * s / (H + lo) - r * H * s / (H + hi)
      ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
          ∧ transSine r H y s = transSine r H lo s)
      ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
          ∧ transSine r H y s = transSine r H hi s) := by
  let load := (x - lo) / (H + lo)
  let upperLoad := (hi - lo) / (H + lo)
  have den := add_pos_of_pos_of_nonneg hH hlo
  have hload : 0 ≤ load := div_nonneg (sub_nonneg.mpr hx1) den.le
  have hupper : load ≤ upperLoad :=
    div_le_div_of_nonneg_right (sub_le_sub_right hx2 lo) den.le
  have image := (ColdFrontMeasured.rEff_image_exact (zlo := 3) (zhi := 3)
    (T := upperLoad) (y := ColdFrontMeasured.rEff 3 load)
    (by decide) le_rfl (hload.trans hupper)).2 ⟨3, load, le_rfl, le_rfl, hload, hupper, rfl⟩
  have atUpper : ColdFrontMeasured.rEff 3 upperLoad =
      ColdFrontMeasured.bounceOf 3 / (1 + upperLoad) := by
    simp [ColdFrontMeasured.rEff, ColdFrontMeasured.atten, div_eq_mul_inv]
  have atZero : ColdFrontMeasured.rEff 3 ((lo - lo) / (H + lo)) =
      ColdFrontMeasured.bounceOf 3 := by
    simp [ColdFrontMeasured.rEff, ColdFrontMeasured.atten]
  have readoutPos : 0 ≤ 2 * transSine r H lo s :=
    mul_nonneg (by decide) (transSine_pos hr hH hlo hsin).le
  refine ⟨?_, ?_, by rw [transSine_eq, transSine_eq],
    ⟨lo, le_rfl, hhi, rfl⟩, ⟨hi, hhi, le_rfl, rfl⟩⟩
  · rw [readout_at_scaled_bounce hH hlo hhi, readout_at_scaled_bounce hH hlo hx1]
    exact mul_le_mul_of_nonneg_left (atUpper.le.trans image.1) readoutPos
  · rw [readout_at_scaled_bounce (x := lo) hH hlo le_rfl,
      readout_at_scaled_bounce (x := x) hH hlo hx1]
    exact mul_le_mul_of_nonneg_left (image.2.trans atZero.ge) readoutPos

theorem interval_common_width
    {r H sigma s1 s2 lo1 hi1 lo2 hi2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin1 : 0 < s1) (hsin2 : 0 < s2)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (ha1 : lo1 ≤ transSine r H sigma s1)
    (ha2 : transSine r H sigma s1 ≤ hi1)
    (hb1 : lo2 ≤ transSine r H sigma s2)
    (hb2 : transSine r H sigma s2 ≤ hi2) :
    max 0 (recoveredWidth r H s1 hi1) ≤ sigma
      ∧ sigma ≤ recoveredWidth r H s1 lo1
      ∧ max 0 (recoveredWidth r H s2 hi2) ≤ sigma
      ∧ sigma ≤ recoveredWidth r H s2 lo2
      ∧ ¬ (recoveredWidth r H s1 lo1
            < max 0 (recoveredWidth r H s2 hi2))
      ∧ ¬ (recoveredWidth r H s2 lo2
            < max 0 (recoveredWidth r H s1 hi1)) := by
  have hA := interval_readout_bounds hr hH hs hsin1 hlo1 ha1 ha2
  have hB := interval_readout_bounds hr hH hs hsin2 hlo2 hb1 hb2
  refine ⟨hA.1, hA.2.1, hB.1, hB.2.1, by grind, by grind⟩

/-- Upper endpoint of the readout band after imposing the sharp-sine and unit bounds. -/
@[expose] def physicalReadoutUpper (r s hi : Rat) : Rat :=
  min hi (min (r * s) 1)

/-- A nonnegative width fits a physical readout band exactly when it lies between
the inverses of the clipped upper endpoint and the band's positive lower endpoint. -/
theorem physical_readout_width_interval {r H s lo hi sigma : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 < s) (hlo : 0 < lo) (hw : 0 ≤ sigma) :
    (lo ≤ transSine r H sigma s ∧ transSine r H sigma s ≤ hi ∧
      transSine r H sigma s ≤ 1) ↔
    (lo ≤ physicalReadoutUpper r s hi ∧
      recoveredWidth r H s (physicalReadoutUpper r s hi) ≤ sigma ∧
      sigma ≤ recoveredWidth r H s lo) := by
  have sharp : transSine r H sigma s ≤ r * s := transSine_le_sharp hr hH hw hs.le
  have lowerCheck : transSine r H sigma s < lo ↔ recoveredWidth r H s lo < sigma :=
    transSine_lt_iff_width hH hw hlo
  have upperChecks (positive : 0 < physicalReadoutUpper r s hi) :
      transSine r H sigma s ≤ physicalReadoutUpper r s hi ↔
        recoveredWidth r H s (physicalReadoutUpper r s hi) ≤ sigma := by
    have strict : transSine r H sigma s < physicalReadoutUpper r s hi ↔
        recoveredWidth r H s (physicalReadoutUpper r s hi) < sigma :=
      transSine_lt_iff_width hH hw positive
    have equal : transSine r H sigma s = physicalReadoutUpper r s hi ↔
        sigma = recoveredWidth r H s (physicalReadoutUpper r s hi) :=
      transSine_eq_iff_width hr hH hw hs positive
    grind
  constructor
  · rintro ⟨lower, upper, unit⟩
    have bounded : transSine r H sigma s ≤ physicalReadoutUpper r s hi :=
      le_min upper (le_min sharp unit)
    have nonempty : lo ≤ physicalReadoutUpper r s hi := by grind
    exact ⟨nonempty, (upperChecks (by grind)).mp bounded, by grind⟩
  · rintro ⟨nonempty, lower, upper⟩
    have bounded := (upperChecks (by grind)).mpr lower
    unfold physicalReadoutUpper at bounded
    exact ⟨by grind, by grind, by grind⟩

/-- Two physical readout bands share a width exactly when both clipped bands are
nonempty and their closed inverse-width intervals overlap. -/
theorem interval_common_physical_width {r H s1 s2 lo1 hi1 lo2 hi2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2) :
    (∃ sigma : Rat, 0 ≤ sigma ∧
      (lo1 ≤ transSine r H sigma s1 ∧ transSine r H sigma s1 ≤ hi1 ∧
        transSine r H sigma s1 ≤ 1) ∧
      (lo2 ≤ transSine r H sigma s2 ∧ transSine r H sigma s2 ≤ hi2 ∧
        transSine r H sigma s2 ≤ 1)) ↔
    (lo1 ≤ physicalReadoutUpper r s1 hi1 ∧ lo2 ≤ physicalReadoutUpper r s2 hi2 ∧
      max (recoveredWidth r H s1 (physicalReadoutUpper r s1 hi1))
          (recoveredWidth r H s2 (physicalReadoutUpper r s2 hi2)) ≤
        min (recoveredWidth r H s1 lo1) (recoveredWidth r H s2 lo2)) := by
  constructor
  · rintro ⟨sigma, nonnegative, firstBand, secondBand⟩
    obtain ⟨nonempty1, lower1, upper1⟩ :=
      (physical_readout_width_interval hr hH hs1 hlo1 nonnegative).mp firstBand
    obtain ⟨nonempty2, lower2, upper2⟩ :=
      (physical_readout_width_interval hr hH hs2 hlo2 nonnegative).mp secondBand
    exact ⟨nonempty1, nonempty2, by grind⟩
  · rintro ⟨nonempty1, nonempty2, overlap⟩
    let lower1 := recoveredWidth r H s1 (physicalReadoutUpper r s1 hi1)
    let lower2 := recoveredWidth r H s2 (physicalReadoutUpper r s2 hi2)
    have nonnegative1 : 0 ≤ lower1 :=
      recoveredWidth_nonneg_of_le_sharp hH (by grind) (by
        unfold physicalReadoutUpper
        grind)
    have nonnegative : 0 ≤ max lower1 lower2 := by grind
    change max lower1 lower2 ≤ min (recoveredWidth r H s1 lo1)
      (recoveredWidth r H s2 lo2) at overlap
    refine ⟨max lower1 lower2, nonnegative, ?_, ?_⟩
    · exact (physical_readout_width_interval hr hH hs1 hlo1 nonnegative).mpr
        ⟨nonempty1, by grind, by grind⟩
    · exact (physical_readout_width_interval hr hH hs2 hlo2 nonnegative).mpr
        ⟨nonempty2, by grind, by grind⟩

end

end LeanPool.CriticalAngleInterface
