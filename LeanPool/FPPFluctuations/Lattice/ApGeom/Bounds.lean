/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Slope-chart consequences of aperture.tex (G). -/

public section

namespace FPPLattice

open Set Filter CurvatureVariance
open scoped Topology

/-- (G) gives the derivative at `t₀` (aperture.tex l.98, "by differentiability"). -/
theorem hasDerivAt_slopeCost_of_bounds (μ : PtNorm 1) (t₀ d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀)
    (_hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (_hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    HasDerivAt (slopeCost μ) b₀ t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hp : 0 < δ := by linarith only [hδ]
  have hc : Continuous fun v : ℝ => D₀ * |v| ^ δ :=
    continuous_const.mul ((Real.continuous_rpow_const hp.le).comp continuous_abs)
  have he : ∀ᶠ v : ℝ in 𝓝 0, D₀ * |v| ^ δ < ε :=
    hc.continuousAt.eventually_lt continuousAt_const (by
      simpa only [abs_zero, Real.zero_rpow hp.ne', mul_zero] using hε)
  have hv : ∀ᶠ v : ℝ in 𝓝 0, |v| < r :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa only [abs_zero] using hr)
  filter_upwards [he, hv] with v he hv
  obtain ⟨hl, hh⟩ := hG v hv.le
  rw [smul_eq_mul, mul_comm v b₀, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ((mul_nonneg hd₀.le (sq_nonneg v)).trans hl)]
  rw [Real.rpow_add_of_nonneg (abs_nonneg v) zero_le_one hp.le, Real.rpow_one] at hh
  exact hh.trans (by
    rw [show D₀ * (|v| * |v| ^ δ) = (D₀ * |v| ^ δ) * |v| by ring]
    exact mul_le_mul_of_nonneg_right he.le (abs_nonneg v))

/-- aperture.tex eq. `dual` (l.129), first part: `|b₀| < μ(e₂)`. -/
theorem abs_lt_norm_e2_of_bounds (μ : PtNorm 1) (t₀ d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀)
    (_hD₀ : 0 < D₀) (_hδ : 1 / 2 < δ) (_hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    |b₀| < μ.val (pt2 0 1) := by
  have hside (v : ℝ) (hv : |v| = r) :
      b₀ * v < μ.val (pt2 0 1) * r := by
    have hg := (hG v hv.le).1
    have hl := (le_abs_self _).trans (abs_slopeCost_sub_le μ (t₀ + v) t₀)
    rw [add_sub_cancel_left, hv] at hl
    have hp : 0 < d₀ * v ^ 2 := mul_pos hd₀ (sq_pos_of_ne_zero (by
      intro h
      rw [h, abs_zero] at hv
      exact hr.ne' hv.symm))
    linarith only [hg, hl, hp]
  have hu := hside r (abs_of_pos hr)
  have hl := hside (-r) (by rw [abs_neg, abs_of_pos hr])
  rw [mul_neg, ← neg_mul] at hl
  exact abs_lt.mpr ⟨neg_lt_of_neg_lt (lt_of_mul_lt_mul_right hl hr.le),
    lt_of_mul_lt_mul_right hu hr.le⟩

private theorem apGeom_rpow_bound (D R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    D * (2 * R) ^ (1 + δ) = (D * 2 ^ (1 + δ) * R ^ δ) * R := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR,
    Real.rpow_add_of_nonneg hR zero_le_one hδ, Real.rpow_one]
  ring

/-- aperture.tex eq. `dual` (l.129), second part: `|p − b₀| ≤ C|v|^δ` for every subgradient `p`
of `g` at `t₀ + v`, `|v|` small. -/
theorem exists_abs_subgradient_sub_le_of_bounds (μ : PtNorm 1) (t₀ d₀ D₀ b₀ δ r : ℝ)
    (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C r₁ : ℝ, 0 < C ∧ 0 < r₁ ∧ ∀ v : ℝ, |v| ≤ r₁ → ∀ p : ℝ,
      (∀ s : ℝ, slopeCost μ (t₀ + v) + p * (s - (t₀ + v)) ≤ slopeCost μ s) →
        |p - b₀| ≤ C * |v| ^ δ := by
  let C := D₀ * 2 ^ (1 + δ)
  refine ⟨C, r / 2, mul_pos hD₀ (Real.rpow_pos_of_pos (by norm_num) _), half_pos hr, ?_⟩
  intro v hv p hs
  have hpδ : 0 < δ := by linarith only [hδ]
  by_cases hzero : v = 0
  · subst v
    rw [add_zero] at hs
    have hmin : IsLocalMin (fun x => slopeCost μ x - p * x) t₀ :=
      Eventually.of_forall fun x => by
        dsimp
        linarith only [hs x]
    have hd := hasDerivAt_slopeCost_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
    have he := hmin.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id t₀).const_mul p))
    simp only [mul_one] at he
    rw [show p = b₀ by linarith only [he], sub_self, abs_zero, Real.zero_rpow hpδ.ne', mul_zero]
  let R := |v|
  have hR : 0 < R := abs_pos.mpr hzero
  have hbase := (hG v (by linarith only [hv, hr])).1
  have hside (w : ℝ) (hw : |w| = R) :
      (p - b₀) * w ≤ (C * R ^ δ) * R := by
    have habs : |v + w| ≤ 2 * R := by
      refine (abs_add_le v w).trans ?_
      rw [hw]
      change R + R ≤ 2 * R
      linarith
    have hupper := (hG (v + w) (habs.trans (by linarith only [hv]))).2
    have hpow := Real.rpow_le_rpow (abs_nonneg (v + w)) habs (by linarith only [hpδ] : 0 ≤ 1 + δ)
    have hscaled := mul_le_mul_of_nonneg_left hpow hD₀.le
    rw [apGeom_rpow_bound D₀ R δ hR.le hpδ.le] at hscaled
    have hs' := hs (t₀ + (v + w))
    rw [show t₀ + (v + w) - (t₀ + v) = w by ring] at hs'
    linarith only [hs', hupper, hscaled, hbase, mul_nonneg hd₀.le (sq_nonneg v)]
  have hu := hside R (abs_of_pos hR)
  have hl := hside (-R) (by rw [abs_neg, abs_of_pos hR])
  rw [mul_neg, ← neg_mul] at hl
  exact abs_le.mpr ⟨neg_le_of_neg_le (le_of_mul_le_mul_right hl hR),
    le_of_mul_le_mul_right hu hR⟩

/-- lattice.tex eq. `vcoerc` under (G): subgradients near `t₀` have `|p| ≤ μ(e₂) − κ`. -/
theorem exists_abs_subgradient_le_norm_e2_sub_of_bounds (μ : PtNorm 1) (t₀ d₀ D₀ b₀ δ r : ℝ)
    (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ κ r₁ : ℝ, 0 < κ ∧ 0 < r₁ ∧ ∀ t : ℝ, |t - t₀| ≤ r₁ → ∀ p : ℝ,
      (∀ s : ℝ, slopeCost μ t + p * (s - t) ≤ slopeCost μ s) →
        |p| ≤ μ.val (pt2 0 1) - κ := by
  have hstrict := abs_lt_norm_e2_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨C, R, hC, hR, hsub⟩ :=
    exists_abs_subgradient_sub_le_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  let κ := (μ.val (pt2 0 1) - |b₀|) / 2
  have hκ : 0 < κ := half_pos (sub_pos.mpr hstrict)
  have hpδ : 0 < δ := by linarith only [hδ]
  let ρ := (κ / C) ^ (1 / δ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (div_pos hκ hC) _
  refine ⟨κ, min R ρ, hκ, lt_min hR hρ, ?_⟩
  intro t ht p hs
  have hb := hsub (t - t₀) (ht.trans (min_le_left _ _)) p (by
    simpa only [add_sub_cancel] using hs)
  have hpow := Real.rpow_le_rpow (abs_nonneg (t - t₀)) (ht.trans (min_le_right _ _)) hpδ.le
  have hρpow : ρ ^ δ = κ / C := by
    dsimp [ρ]
    rw [← Real.rpow_mul (div_nonneg hκ.le hC.le), one_div, inv_mul_cancel₀ hpδ.ne', Real.rpow_one]
  rw [hρpow] at hpow
  have hp := hb.trans (mul_le_mul_of_nonneg_left hpow hC.le)
  rw [mul_comm C, div_mul_cancel₀ _ hC.ne'] at hp
  have habs := abs_add_le (p - b₀) b₀
  rw [sub_add_cancel] at habs
  dsimp [κ] at hp ⊢
  linarith only [hp, habs]

/-- aperture.tex eq. `width` (l.366–370), upper bound `w ≤ CW`, in the form
`c u² ≤ d_t(u)` for `5|t − t₀| ≤ u ≤ r₀` (proof l.370). -/
theorem exists_mul_sq_le_secondDiff_of_bounds (μ : PtNorm 1) (t₀ d₀ D₀ b₀ δ r : ℝ)
    (hd₀ : 0 < d₀) (_hD₀ : 0 < D₀) (_hδ : 1 / 2 < δ) (_hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ t u : ℝ, 5 * |t - t₀| ≤ u → u ≤ r₀ →
      c * u ^ 2 ≤ secondDiff μ t u := by
  refine ⟨d₀ / 3, r, div_pos hd₀ (by norm_num), hr, ?_⟩
  intro t u hu hur
  let v := u - |t - t₀|
  have hd := abs_nonneg (t - t₀)
  have hv : 0 ≤ v := by dsimp [v]; linarith only [hd, hu]
  have hvr : |v| ≤ r := by rw [abs_of_nonneg hv]; dsimp [v]; linarith only [hur, hd]
  have hp := (hG v hvr).1
  have hm := (hG (-v) ((abs_neg v).trans_le hvr)).1
  rw [neg_sq, ← sub_eq_add_neg, mul_neg] at hm
  have hh : d₀ * v ^ 2 ≤ secondDiff μ t₀ v := by
    unfold secondDiff
    linarith only [hp, hm]
  have hsmall : (3 / 4 : ℝ) * u ≤ v := by dsimp [v]; linarith only [hu, hd]
  have hsmall₀ : 0 ≤ (3 / 4 : ℝ) * u := by linarith only [hu, hd]
  have hsq := pow_le_pow_left₀ hsmall₀ hsmall 2
  have hscaled := mul_le_mul_of_nonneg_left hsq hd₀.le
  have hpos := mul_nonneg hd₀.le (sq_nonneg u)
  have hshift := two_thirds_mul_secondDiff_le μ hu
  change 2 / 3 * secondDiff μ t₀ v ≤ secondDiff μ t u at hshift
  nlinarith only [hscaled, hh, hpos, hshift]

private theorem apGeom_exists_support (μ : PtNorm 1) (t : ℝ) :
    ∃ b : ℝ, ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s := by
  have hc := slopeCost_convexOn μ
  have ht : t ∈ interior (univ : Set ℝ) := by rw [interior_univ]; exact mem_univ t
  refine ⟨derivWithin (slopeCost μ) (Ioi t) t, fun s => ?_⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hs := (hc.slope_le_leftDeriv_of_mem_interior (mem_univ _) ht hst).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hs
    linarith only [hs]
  · simp only [sub_self, mul_zero, add_zero, le_refl]
  · have hs := hc.rightDeriv_le_slope_of_mem_interior ht (mem_univ _) hts
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hs
    linarith only [hs]

/-- aperture.tex eq. `width`, second part: `|p − b₀| + Q/w ≤ C(D + u)^δ` with
`p = symmSecant μ t u`, `Q/w = d_t(u)/u`, `D = |t − t₀|`. -/
theorem exists_abs_symmSecant_sub_add_le_of_bounds (μ : PtNorm 1) (t₀ d₀ D₀ b₀ δ r : ℝ)
    (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ t u : ℝ, |t - t₀| ≤ r₀ → 0 < u → u ≤ r₀ →
      |symmSecant μ t u - b₀| + secondDiff μ t u / u ≤ C * (|t - t₀| + u) ^ δ := by
  obtain ⟨C, r₁, hC, hr₁, hsub⟩ :=
    exists_abs_subgradient_sub_le_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  refine ⟨C, r₁ / 2, hC, half_pos hr₁, ?_⟩
  intro t u ht hu hur
  let R := |t - t₀| + u
  let E := C * R ^ δ
  have hR : R ≤ r₁ := by dsimp [R]; linarith only [ht, hur]
  have hs (x : ℝ) (hx : |x - t₀| ≤ R) :
      ∃ b : ℝ, |b - b₀| ≤ E ∧
        ∀ s : ℝ, slopeCost μ x + b * (s - x) ≤ slopeCost μ s := by
    obtain ⟨b, hb⟩ := apGeom_exists_support μ x
    have h := hsub (x - t₀) (hx.trans hR) b (by simpa only [add_sub_cancel] using hb)
    have hpow := Real.rpow_le_rpow (abs_nonneg (x - t₀)) hx (by linarith only [hδ] : 0 ≤ δ)
    exact ⟨b, h.trans (mul_le_mul_of_nonneg_left hpow hC.le), hb⟩
  have hsec (x y : ℝ) (hxy : y - x = u) (hx : |x - t₀| ≤ R) (hy : |y - t₀| ≤ R) :
      |(slopeCost μ y - slopeCost μ x) / u - b₀| ≤ E := by
    obtain ⟨p, hp, hpx⟩ := hs x hx
    obtain ⟨q, hq, hqy⟩ := hs y hy
    have hl := hpx y
    have hh := hqy x
    rw [hxy] at hl
    rw [show x - y = -u by linarith only [hxy], mul_neg] at hh
    have hpl := (le_div_iff₀ hu).2 (show p * u ≤ slopeCost μ y - slopeCost μ x by linarith only
    [hl])
    have hqu := (div_le_iff₀ hu).2 (show slopeCost μ y - slopeCost μ x ≤ q * u by linarith only
    [hh])
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp).1, hpl], by linarith only [(abs_le.mp hq).2,
    hqu]⟩
  have hl : |t - u - t₀| ≤ R := by
    rw [show t - u - t₀ = (t - t₀) + (-u) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_pos hu])
  have hm : |t - t₀| ≤ R := le_add_of_nonneg_right hu.le
  have hh : |t + u - t₀| ≤ R := by
    rw [show t + u - t₀ = (t - t₀) + u by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos hu])
  have hleft := (abs_le.mp (hsec (t - u) t (by ring) hl hm)).1
  have hright := (abs_le.mp (hsec t (t + u) (by ring) hm hh)).2
  have hsum : symmSecant μ t u + secondDiff μ t u / u =
      (slopeCost μ (t + u) - slopeCost μ t) / u := by
    unfold symmSecant secondDiff
    field_simp [hu.ne']
    ring
  have hdiff : symmSecant μ t u - secondDiff μ t u / u =
      (slopeCost μ t - slopeCost μ (t - u)) / u := by
    unfold symmSecant secondDiff
    field_simp [hu.ne']
    ring
  change _ ≤ E
  rcases le_total b₀ (symmSecant μ t u) with hp | hp
  · rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    linarith only [hsum, hright]
  · rw [abs_of_nonpos (sub_nonpos.mpr hp)]
    linarith only [hdiff, hleft]

end FPPLattice
