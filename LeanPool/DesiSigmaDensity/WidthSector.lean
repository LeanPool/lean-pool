/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiSigmaDensity.PhaseBeat

/-!
# Candidate sigma width and density sector under the specified evolution

Sigma is a candidate, not derived. Two distinct scaled sigma
values are declared, `4798/1000` and `1557/1000`, a factor over
three apart, and the width target scale `719/1000` is declared
with them. The specified width dynamics are proved for an
arbitrary positive target, and `sigma_not_derived_fence`
instantiates the same fixed-point, contraction, invariant, and
non-attainment properties at both sigma values: the dynamics
alone cannot select sigma, and no theorem here presents either
value as derived from the evolution, from DESI timing, or from a
C19 action.

The density sector is normalized by critical density `1`:
subcritical below, critical at, supercritical above. Under the
specified density relaxation the sector side is preserved for all
finite steps and critical density is attained only from itself,
so sector crossing in finite time is impossible in this
evolution; any observed crossing falsifies the specified
dynamics or the declared critical value. The width target rises
with density through the declared tangent ratio, with bounds
over the density box attained at the box endpoints. Sector
shares are declared inputs; no C19 result (Greg D. Partin, MIT)
is copied or restated.
-/

namespace LeanPool

namespace DesiSigmaDensity

public section


/-- Density sector relative to critical density `1`. -/
inductive Sector where
  | sub
  | crit
  | super
deriving DecidableEq

/-- Sector classification of a normalized density. -/
@[expose] def sectorOf (d : Rat) : Sector := if d < criticalDensity then Sector.sub else if d = criticalDensity then Sector.crit else Sector.super

/-- Subcritical classification. -/
theorem sectorOf_sub {d : Rat} (h : d < 1) : sectorOf d = Sector.sub := by
  unfold sectorOf criticalDensity; grind

/-- Critical classification. -/
theorem sectorOf_crit  : sectorOf 1 = Sector.crit := by
  unfold sectorOf criticalDensity; grind

/-- Supercritical classification. -/
theorem sectorOf_super {d : Rat} (h : 1 < d) : sectorOf d = Sector.super := by
  unfold sectorOf criticalDensity; grind

/-- Subcritical iff below critical. -/
theorem sectorOf_eq_sub_iff {d : Rat} : sectorOf d = Sector.sub ↔ d < 1 := by
  unfold sectorOf criticalDensity
  by_cases h : d < 1 <;> simp [h] <;> grind

/-- Critical iff at critical density. -/
theorem sectorOf_eq_crit_iff {d : Rat} : sectorOf d = Sector.crit ↔ d = 1 := by
  unfold sectorOf criticalDensity
  by_cases h1 : d < 1
  · simp [h1]; grind
  · by_cases h2 : d = 1 <;> simp [h1, h2] <;> grind

/-- Supercritical iff above critical. -/
theorem sectorOf_eq_super_iff {d : Rat} : sectorOf d = Sector.super ↔ 1 < d := by
  unfold sectorOf criticalDensity
  by_cases h1 : d < 1
  · simp [h1]; grind
  · by_cases h2 : d = 1 <;> simp [h1, h2] <;> grind

/-- MAIN: sector preserved forever, critical never attained in finite time. -/
theorem density_sector_no_finite_attainment {d : Rat} (h : d ≠ 1) (n : Nat) :
    sectorOf (iterRat (densityStep criticalDensity) n d) = sectorOf d ∧
    iterRat (densityStep criticalDensity) n d ≠ criticalDensity := by
  have e := density_iterate_error_closed_form criticalDensity d n
  have hp := powRat_seven_eighths_pos n
  have e1 : iterRat (densityStep criticalDensity) n d - 1
      = powRat (7 / 8) n * (d - 1) := e
  constructor
  · by_cases hlt : d < 1
    · have hprod := Rat.mul_pos hp (show (0:Rat) < 1 - d by grind)
      rw [sectorOf_sub (by grind : iterRat (densityStep criticalDensity) n d < 1),
        sectorOf_sub hlt]
    · have hgt : 1 < d := by grind
      have hprod := Rat.mul_pos hp (show (0:Rat) < d - 1 by grind)
      rw [sectorOf_super (by grind : 1 < iterRat (densityStep criticalDensity) n d),
        sectorOf_super hgt]
  · intro hc
    rw [hc] at e
    have hz : powRat (7 / 8) n * (d - criticalDensity) = 0 :=
      e.symm.trans Rat.sub_self
    cases Rat.mul_eq_zero.mp hz with
    | inl h1 => exact powRat_seven_eighths_ne n h1
    | inr h1 => unfold criticalDensity at h1; grind

/-- MAIN: target bounds over the sector box, endpoints attained. -/
theorem targetWidth_sector_bounds_attained {d : Rat} (h0 : 0 ≤ d) (h2 : d ≤ 2) :
    targetWidth 0 ≤ targetWidth d ∧ targetWidth d ≤ targetWidth 2 ∧
    targetWidth 0 = 719 / 1000 ∧
    targetWidth 2 = 719 / 1000 * (385 / 361) ∧
    targetWidth d ≤ 1 := by
  refine ⟨targetWidth_mono h0, targetWidth_mono h2, ?_, ?_,
    targetWidth_le_one h0 h2⟩ <;>
    unfold targetWidth widthCand tangentRatio <;> grind

/-- Width target at critical density. -/
theorem targetWidth_critical_value  : targetWidth 1 = 719 / 1000 * (373 / 361) := by
  unfold targetWidth widthCand tangentRatio; grind

/-- Target swing across the whole density box. -/
theorem targetWidth_gap  : targetWidth 2 - targetWidth 0 = 719 / 1000 * (24 / 361) := by
  unfold targetWidth widthCand tangentRatio; grind

/-- Exact target slope in density. -/
theorem targetWidth_slope (d e : Rat) : targetWidth e - targetWidth d =
    widthCand * tangentRatio * (e - d) := by
  unfold targetWidth; grind

/-- Next width rises with density through the target. -/
theorem widthStep_target_mono_density {d e w : Rat} (h : d ≤ e) :
    widthStep (targetWidth d) w ≤ widthStep (targetWidth e) w := by
  exact widthStep_mono_t (targetWidth_mono h)

/-- MAIN: sector share bounds, endpoints attained. -/
theorem sector_share_bounds_attained {x : Rat} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    0 ≤ sectorShareA x ∧ sectorShareA x ≤ 511 / 500 ∧
    sectorShareA 2 = 511 / 500 ∧ sectorShareA 0 = 0 ∧
    1 / 10000000 ≤ sectorShareB x ∧
    sectorShareB x ≤ 11 / 100000000 ∧
    sectorShareB 2 = 11 / 100000000 := by
  unfold sectorShareA sectorShareB
  refine ⟨?_, ?_, by grind, by grind, ?_, ?_, by grind⟩ <;> grind

/-- Sector shares at critical density. -/
theorem sector_share_sum_critical  : sectorShareA 1 + sectorShareB 1 =
    511 / 1000 + 21 / 200000000 := by
  unfold sectorShareA sectorShareB; grind

/-- Second sector is under a thousandth of the first at and above critical. -/
theorem sector_share_ratio {x : Rat} (h : 1 ≤ x) :
    1000 * sectorShareB x < sectorShareA x := by
  unfold sectorShareA sectorShareB; grind

/-- First share monotone in density. -/
theorem sectorShareA_mono {x y : Rat} (h : x ≤ y) : sectorShareA x ≤ sectorShareA y := by
  unfold sectorShareA; grind

/-- Second share monotone in density. -/
theorem sectorShareB_mono {x y : Rat} (h : x ≤ y) : sectorShareB x ≤ sectorShareB y := by
  unfold sectorShareB; grind

/-- MAIN: dynamics hold for any positive sigma; sigma is not derived. -/
theorem sigma_not_derived_fence : sigmaTangentScaled ≠ sigmaCandScaled ∧
    (∀ σ : Rat, 0 < σ → widthStep σ σ = σ ∧
      (∀ w : Rat, absRat (widthStep σ w - σ) = (3 / 4) * absRat (w - σ)) ∧
      (∀ w : Rat, w ≠ σ → ∀ n : Nat, iterRat (widthStep σ) n w ≠ σ)) ∧
    widthStep sigmaCandScaled sigmaCandScaled = sigmaCandScaled ∧
    widthStep sigmaTangentScaled sigmaTangentScaled = sigmaTangentScaled := by
  refine ⟨by unfold sigmaTangentScaled sigmaCandScaled; grind, ?_,
    widthStep_fixed _, widthStep_fixed _⟩
  intro σ _hσ
  refine ⟨widthStep_fixed σ, ?_, ?_⟩
  · intro w
    have e : widthStep σ w - σ = (3 / 4) * (w - σ) := widthStep_error σ w
    rw [e, absRat_mul, absRat_of_nonneg (by grind)]
  · intro w hw n
    exact (width_no_finite_attainment hw n).1

/-- Sigma candidates differ by over three scaled units. -/
theorem sigma_candidates_distinct  : sigmaCandScaled - sigmaTangentScaled = 3241 / 1000 := by
  unfold sigmaCandScaled sigmaTangentScaled; grind

/-- Target at zero density is the declared candidate width itself. -/
theorem width_target_sigma_scale  : targetWidth 0 = widthCand := by
  unfold targetWidth; grind

/-- One coupled step preserves the sector. -/
theorem evolve_sector_preserved {s : State} (h : s.density ≠ 1) :
    sectorOf (evolve s).density = sectorOf s.density := by
  rw [evolve_density]
  have key := density_sector_no_finite_attainment h 1
  rw [iterRat_succ, iterRat_zero] at key
  exact key.1

/-- Coupled evolution preserves the sector at every step. -/
theorem iterState_sector_preserved {s : State} (h : s.density ≠ 1) (n : Nat) :
    sectorOf (iterState n s).density = sectorOf s.density := by
  induction n with
  | zero => rw [iterState_zero]
  | succ n ih =>
    rw [iterState_succ]
    have hne : (iterState n s).density ≠ 1 := by
      intro hc
      have e := iterState_density_error s n
      rw [hc] at e
      have hz : powRat (7 / 8) n * (s.density - criticalDensity) = 0 := by
        unfold criticalDensity at e ⊢; grind
      cases Rat.mul_eq_zero.mp hz with
      | inl h1 => exact powRat_seven_eighths_ne n h1
      | inr h1 => unfold criticalDensity at h1; grind
    rw [evolve_sector_preserved hne, ih]

/-- Subcritical stays subcritical. -/
theorem density_error_sign_preserved {d : Rat} (h : d < 1) (n : Nat) :
    iterRat (densityStep criticalDensity) n d < 1 := by
  have key := density_sector_no_finite_attainment (by grind : d ≠ 1) n
  rw [sectorOf_sub h] at key
  exact sectorOf_eq_sub_iff.mp key.1

/-- Supercritical stays supercritical. -/
theorem density_error_sign_preserved_super {d : Rat} (h : 1 < d) (n : Nat) :
    1 < iterRat (densityStep criticalDensity) n d := by
  have key := density_sector_no_finite_attainment (by grind : d ≠ 1) n
  rw [sectorOf_super h] at key
  exact sectorOf_eq_super_iff.mp key.1


/-! ## Sector and sigma comparisons -/

/-- Zero density is subcritical. -/
theorem sectorOf_zero  : sectorOf 0 = Sector.sub := by
  unfold sectorOf criticalDensity; grind

/-- Double critical density is supercritical. -/
theorem sectorOf_two  : sectorOf 2 = Sector.super := by
  unfold sectorOf criticalDensity; grind

/-- Half critical is subcritical. -/
theorem sectorOf_half  : sectorOf (1 / 2) = Sector.sub := by
  unfold sectorOf criticalDensity; grind

/-- Target at half critical density. -/
theorem targetWidth_half  : targetWidth (1 / 2) = 719 / 1000 * (367 / 361) := by
  unfold targetWidth widthCand tangentRatio; grind

/-- Target at one and a half critical. -/
theorem targetWidth_three_half  : targetWidth (3 / 2) = 719 / 1000 * (379 / 361) := by
  unfold targetWidth widthCand tangentRatio; grind

/-- Scaled sigma candidate exceeds candidate width numerically; units differ, recorded only. -/
theorem sigma_cand_gt_width  : widthCand < sigmaCandScaled := by
  unfold widthCand sigmaCandScaled; grind

/-- First share at double critical. -/
theorem sectorShareA_two  : sectorShareA 2 = 511 / 500 := by
  unfold sectorShareA; grind

/-- Second share at zero density. -/
theorem sectorShareB_zero  : sectorShareB 0 = 1 / 10000000 := by
  unfold sectorShareB; grind

/-- First share at half critical. -/
theorem sectorShareA_half  : sectorShareA (1 / 2) = 511 / 2000 := by
  unfold sectorShareA; grind

/-- Tangent ratio under four percent. -/
theorem tangent_small  : tangentRatio < 1 / 25 := by
  unfold tangentRatio; grind

/-- Width target strictly increases with density. -/
theorem targetWidth_strict_mono {d e : Rat} (h : d < e) : targetWidth d < targetWidth e := by
  unfold targetWidth widthCand tangentRatio
  have h1 : (12 / 361 : Rat) * d < (12 / 361) * e :=
      Rat.mul_lt_mul_of_pos_left h (by grind)
  have h2 := Rat.mul_lt_mul_of_pos_left
      (show (1:Rat) + 12 / 361 * d < 1 + 12 / 361 * e by grind)
      (show (0:Rat) < 719 / 1000 by grind)
  grind

/-- A narrow sigma band cannot contain both candidates. -/
theorem sigma_band_excludes_narrow {lo hi : Rat} (h : hi - lo < 3241 / 1000) :
    ¬ (InInterval lo hi sigmaCandScaled ∧ InInterval lo hi sigmaTangentScaled) := by
  intro hc
  have hb := band_width_ge hc.1 hc.2
  unfold sigmaCandScaled sigmaTangentScaled at hb
  rw [absRat_of_nonneg (by grind)] at hb
  grind


end

end DesiSigmaDensity

end LeanPool
