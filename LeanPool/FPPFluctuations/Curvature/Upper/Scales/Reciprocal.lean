/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScSwap.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale comparison at reciprocal slopes

A supporting line in one chart transports to the reciprocal chart at small
displacements. The second difference grows linearly at large displacements.
Together these estimates give the reciprocal comparison (pl:815–817, 828–830).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem scales_remainder_contract (μ : PtNorm 1) {t b : ℝ}
    (hb : ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s)
    (w : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    slopeCost μ (t + q * w) - slopeCost μ t - b * (q * w) ≤
      slopeCost μ (t + w) - slopeCost μ t - b * w := by
  have h := (slopeCost_convexOn μ).2 (mem_univ (t + w)) (mem_univ t)
    hq (sub_nonneg.mpr hq') (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show q * (t + w) + (1 - q) * t = t + q * w by ring] at h
  have hcontract : slopeCost μ (t + q * w) - slopeCost μ t - b * (q * w) ≤
      q * (slopeCost μ (t + w) - slopeCost μ t - b * w) := by
    linarith only [h]
  exact hcontract.trans (mul_le_of_le_one_left (tangentRemainder_bounds μ hb w).1 hq')

private theorem scales_reciprocal_displacement {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    v⁻¹ - t = -(t * (v - t⁻¹) / v) := by
  field_simp [ht.ne', hv.ne']
  ring

/-- Subtracting the transported support from `g(v)` on the positive half-line. -/
private theorem scales_reciprocal_remainder (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (b : ℝ) :
    slopeCost μ v - slopeCost μ t⁻¹ - (slopeCost μ t - b * t) * (v - t⁻¹) =
      v * (slopeCost μ (t + (v⁻¹ - t)) - slopeCost μ t - b * (v⁻¹ - t)) := by
  have hg (x : ℝ) (hx : 0 < x) : slopeCost μ x = x * slopeCost μ x⁻¹ := by
    simpa only [abs_of_pos hx] using slopeCost_eq_abs_mul_slopeCost_inv μ hswap hrefl hx.ne'
  rw [show t + (v⁻¹ - t) = v⁻¹ by ring, hg v hv, hg t⁻¹ (inv_pos.mpr ht), inv_inv]
  field_simp [ht.ne', hv.ne']
  ring

private theorem scales_inv_mem {K t : ℝ} (hK : 0 < K) (ht : t ∈ Icc (1 / K) K) :
    t⁻¹ ∈ Icc (1 / K) K := by
  have ht₀ := (one_div_pos.mpr hK).trans_le ht.1
  constructor
  · rw [← one_div]
    exact one_div_le_one_div_of_le ht₀ ht.2
  · rw [← one_div, div_le_iff₀ ht₀]
    calc
      1 = K * (1 / K) := by rw [mul_comm, one_div_mul_cancel hK.ne']
      _ ≤ K * t := mul_le_mul_of_nonneg_left ht.1 hK.le

private theorem scales_secondDiff_small (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {K t u : ℝ} (hK : 1 ≤ K) (ht : t ∈ Icc (1 / K) K) (hu : 0 < u)
    (hu' : u ≤ 1 / (2 * K)) :
    (1 / (2 * K)) * secondDiff μ t ((1 / (K * (K + 1))) * u) ≤ secondDiff μ t⁻¹ u := by
  have hK₀ := zero_lt_one.trans_le hK
  have ht₀ := (one_div_pos.mpr hK₀).trans_le ht.1
  obtain ⟨ha, ha'⟩ := scales_inv_mem hK₀ ht
  obtain ⟨b, hb⟩ := reg_exists_supporting_slope μ t
  let δ := 1 / (2 * K)
  let D := K * (K + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hK])
  have hδK : 2 * δ = 1 / K := by dsimp [δ]; field_simp
  have hD : 0 < D := by dsimp [D]; positivity
  let p := t⁻¹ + u
  let m := t⁻¹ - u
  have hp : δ ≤ p := by dsimp only [p]; linarith only [ha, hu, hδ, hδK]
  have hm : δ ≤ m := by dsimp only [m]; linarith only [ha, hu', hδK]
  have hp' : p ≤ K + 1 := by dsimp only [p]; linarith only [ha', hu', hδ₁]
  have hm' : m ≤ K + 1 := by dsimp only [m]; linarith only [ha', hu]
  have hp₀ := hδ.trans_le hp
  have hm₀ := hδ.trans_le hm
  have hden : 0 < D * t := mul_pos hD ht₀
  have hDinv : D * (1 / K) = K + 1 := by dsimp [D]; field_simp
  have hq (v : ℝ) (hv : 0 < v) (hv' : v ≤ K + 1) : 0 ≤ v / (D * t) ∧ v / (D * t) ≤ 1 :=
    ⟨div_nonneg hv.le hden.le, (div_le_one hden).2
      (hv'.trans (hDinv ▸ mul_le_mul_of_nonneg_left ht.1 hD.le))⟩
  have hpdisp : p / (D * t) * (p⁻¹ - t) = -((1 / D) * u) := by
    rw [scales_reciprocal_displacement ht₀ hp₀, show p - t⁻¹ = u by dsimp only [p]; ring]
    field_simp [hp₀.ne', ht₀.ne', hD.ne']
  have hmdisp : m / (D * t) * (m⁻¹ - t) = (1 / D) * u := by
    rw [scales_reciprocal_displacement ht₀ hm₀, show m - t⁻¹ = -u by dsimp only [m]; ring]
    field_simp [hm₀.ne', ht₀.ne', hD.ne']
  have hprod (v : ℝ) (hv : δ ≤ v) (hv' : v ≤ K + 1) (w : ℝ)
      (hw : v / (D * t) * (v⁻¹ - t) = w) :
      δ * (slopeCost μ (t + w) - slopeCost μ t - b * w) ≤
        slopeCost μ v - slopeCost μ t⁻¹ - (slopeCost μ t - b * t) * (v - t⁻¹) := by
    have hv₀ := hδ.trans_le hv
    obtain ⟨hq₀, hq₁⟩ := hq v hv₀ hv'
    have hc := scales_remainder_contract μ hb (v⁻¹ - t) hq₀ hq₁
    rw [hw] at hc
    rw [scales_reciprocal_remainder μ hswap hrefl ht₀ hv₀]
    exact (mul_le_mul_of_nonneg_left hc hδ.le).trans
      (mul_le_mul_of_nonneg_right hv (tangentRemainder_bounds μ hb _).1)
  have hplus := hprod p hp hp' _ hpdisp
  have hminus := hprod m hm hm' _ hmdisp
  dsimp only [p, m] at hplus hminus
  rw [← sub_eq_add_neg] at hplus
  change δ * secondDiff μ t ((1 / D) * u) ≤ secondDiff μ t⁻¹ u
  unfold secondDiff
  linarith only [hplus, hminus]

private theorem scales_secondDiff_inv (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ∈ Icc (1 / K) K, ∀ u : ℝ, 0 < u →
      c₂ * secondDiff μ t (c₁ * u) ≤ secondDiff μ t⁻¹ u := by
  have hK₀ := zero_lt_one.trans_le hK
  let M := μ.val (pt2 0 1)
  have hM : 0 < M := by
    refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
    intro h
    have hz := congrArg (fun p : Pt 1 => p.snd (0 : Fin 1)) (μ.property _ h)
    change (1 : ℝ) = 0 at hz
    exact one_ne_zero hz
  let G := slopeCost μ 0 + K * M
  let U := max 1 (4 * G / M)
  let δ := 1 / (2 * K)
  let a := 1 / (K * (K + 1))
  have hU₁ : 1 ≤ U := le_max_left _ _
  have hU : 0 < U := zero_lt_one.trans_le hU₁
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₂ : δ ≤ 1 / 2 := by
    dsimp only [δ]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hK] : (2 : ℝ) ≤ 2 * K)
  have hδU : δ / U ≤ 1 := (div_le_one hU).mpr
    (hδ₂.trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hU₁))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := (div_le_one (by positivity)).mpr
    (hK.trans (le_mul_of_one_le_right hK₀.le (by linarith only [hK])))
  have hc : 0 < a * (δ / U) := mul_pos ha (div_pos hδ hU)
  have hc₁ : a * (δ / U) ≤ 1 := (mul_le_of_le_one_right ha.le hδU).trans ha₁
  refine ⟨a * (δ / U), δ, hc, hδ, fun t ht u hu => ?_⟩
  -- Below the growth threshold, compare at a contracted radius in the reciprocal chart.
  by_cases huU : u ≤ U
  · let v := δ / U * u
    have hv := mul_pos (div_pos hδ hU) hu
    have hvδ : v ≤ δ := calc
      v ≤ δ / U * U := mul_le_mul_of_nonneg_left huU (div_pos hδ hU).le
      _ = δ := div_mul_cancel₀ _ hU.ne'
    have hvu : v ≤ u := mul_le_of_le_one_left hu.le hδU
    rw [mul_assoc]
    exact (scales_secondDiff_small μ hswap hrefl hK ht hv hvδ).trans
      (secondDiff_monotoneOn μ t⁻¹ hv.le hu.le hvu)
  · obtain ⟨htinv, htinv'⟩ := scales_inv_mem hK₀ ht
    have htinv₀ := (one_div_pos.mpr hK₀).trans_le htinv
    have hcost : slopeCost μ t⁻¹ ≤ G := by
      have h := (le_abs_self (slopeCost μ t⁻¹ - slopeCost μ 0)).trans
        (abs_slopeCost_sub_le μ t⁻¹ 0)
      rw [sub_zero, abs_of_pos htinv₀] at h
      have hKmul := mul_le_mul_of_nonneg_left htinv' hM.le
      change slopeCost μ t⁻¹ - slopeCost μ 0 ≤ M * t⁻¹ at h
      change slopeCost μ t⁻¹ ≤ slopeCost μ 0 + K * M
      linarith only [h, hKmul]
    have hGu := (div_le_iff₀ hM).mp
      ((le_max_right 1 (4 * G / M)).trans (le_of_not_ge huU))
    have hgrow := abs_mul_sub_le_secondDiff μ t⁻¹ u
    rw [abs_of_pos hu] at hgrow
    change u * M - 2 * slopeCost μ t⁻¹ ≤ secondDiff μ t⁻¹ u at hgrow
    have hL : M * u / 2 ≤ secondDiff μ t⁻¹ u := by linarith only [hcost, hGu, hgrow]
    have hupper := secondDiff_le_mul_abs μ t (a * (δ / U) * u)
    rw [abs_of_pos (mul_pos hc hu)] at hupper
    calc
      δ * secondDiff μ t (a * (δ / U) * u) ≤ δ * (M * u) :=
        mul_le_mul_of_nonneg_left
          (hupper.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hu.le hc₁) hM.le)) hδ.le
      _ ≤ (1 / 2) * (M * u) := mul_le_mul_of_nonneg_right hδ₂ (mul_pos hM hu).le
      _ = M * u / 2 := by ring
      _ ≤ _ := hL

private theorem scales_scaleRA_le (μ : PtNorm 1) {t t' A s c₁ c₂ C : ℝ}
    (hA : 0 < A) (hs : 0 < s) (hC : 1 ≤ C) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₁C : 1 ≤ c₁ * C) (hc₁c₂C : 1 ≤ c₁ * c₂ * C)
    (hcompare : ∀ u : ℝ, 0 < u → c₂ * secondDiff μ t (c₁ * u) ≤ secondDiff μ t' u) :
    scaleRA μ A s t' ≤ C * scaleRA μ A s t := by
  let R := scaleRA μ A s t
  obtain ⟨hR, hR_eq⟩ := scaleRA_spec μ hA hs t
  change 0 < R at hR
  change s * secondDiff μ t (R ^ 2 / (A ^ 2 * s)) = R at hR_eq
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hCR := mul_pos hC₀ hR
  let u := (C * R) ^ 2 / (A ^ 2 * s)
  have hu : 0 < u := div_pos (pow_pos hCR _) (mul_pos (pow_pos hA _) hs)
  let k := c₁ * C ^ 2
  have hk : 1 ≤ k := by
    change 1 ≤ c₁ * C ^ 2
    rw [sq, ← mul_assoc]
    exact hc₁C.trans (le_mul_of_one_le_right (zero_le_one.trans hc₁C) hC)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have harg : c₁ * u / k = R ^ 2 / (A ^ 2 * s) := by
    dsimp only [u, k]
    field_simp [hc₁.ne', hC₀.ne']
  have hgrow := secondDiff_div_le μ t (mul_pos hc₁ hu).le hk
  rw [harg] at hgrow
  have hscaled := mul_le_mul_of_nonneg_left ((le_div_iff₀ hk₀).mp hgrow) hs.le
  rw [← mul_assoc, hR_eq] at hscaled
  have hkC : C ≤ c₂ * k := by
    calc
      C = 1 * C := (one_mul C).symm
      _ ≤ (c₁ * c₂ * C) * C := mul_le_mul_of_nonneg_right hc₁c₂C hC₀.le
      _ = c₂ * k := by dsimp only [k]; ring
  apply scaleRA_le_of_le_mul_secondDiff μ hA hs t' hCR
  change C * R ≤ s * secondDiff μ t' u
  calc
    C * R ≤ (c₂ * k) * R := mul_le_mul_of_nonneg_right hkC hR.le
    _ = c₂ * (R * k) := by ring
    _ ≤ c₂ * (s * secondDiff μ t (c₁ * u)) := mul_le_mul_of_nonneg_left hscaled hc₂.le
    _ = s * (c₂ * secondDiff μ t (c₁ * u)) := by ring
    _ ≤ s * secondDiff μ t' u := mul_le_mul_of_nonneg_left (hcompare u hu) hs.le

private theorem scales_envelopeB_le (μ : PtNorm 1) {ρ A s t t' C : ℝ} (hρ : 0 < ρ)
    (hA : 0 < A) (hs : 1 ≤ s) (hC : 0 ≤ C)
    (hcompare : ∀ m : ℝ, 1 ≤ m → scaleRA μ A m t ≤ C * scaleRA μ A m t') :
    envelopeB μ ρ A s t ≤ C * envelopeB μ ρ A s t' := by
  apply envelopeB_le_of_forall μ hs t
  intro m hm hms
  have hw : 0 ≤ (s / m) ^ ρ :=
    Real.rpow_nonneg (div_nonneg (zero_le_one.trans hs) (zero_le_one.trans hm)) _
  calc
    (s / m) ^ ρ * scaleRA μ A m t ≤ (s / m) ^ ρ * (C * scaleRA μ A m t') :=
      mul_le_mul_of_nonneg_left (hcompare m hm) hw
    _ = C * ((s / m) ^ ρ * scaleRA μ A m t') := by ring
    _ ≤ C * envelopeB μ ρ A s t' :=
      mul_le_mul_of_nonneg_left (le_envelopeB μ hρ hA hm hms t') hC

/-- (u:change), second half (pl:815–817, 828–830): `R_A(s,t) ≍ R_A(s,1/t)` and the same for
`B_A`, for `1/K ≤ |t| ≤ K`. The symmetries are the planar ones (FOUND exports them). -/
theorem envelopeB_reciprocal (μ : PtNorm 1) (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) {ρ : ℝ} (hρ : 0 < ρ) (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 / K ≤ |t| → |t| ≤ K → ∀ A s : ℝ, 0 < A → 1 ≤ s →
      scaleRA μ A s t ≤ C * scaleRA μ A s (1 / t) ∧
      scaleRA μ A s (1 / t) ≤ C * scaleRA μ A s t ∧
      envelopeB μ ρ A s t ≤ C * envelopeB μ ρ A s (1 / t) ∧
      envelopeB μ ρ A s (1 / t) ≤ C * envelopeB μ ρ A s t := by
  let L := max 1 K
  have hL : 1 ≤ L := le_max_left _ _
  obtain ⟨c₁, c₂, hc₁, hc₂, hcompare⟩ := scales_secondDiff_inv μ hswap hrefl hL
  let C := max 1 (max c₁⁻¹ (c₁ * c₂)⁻¹)
  have hC : 1 ≤ C := le_max_left _ _
  have hfactor (x : ℝ) (hx : 0 < x) (h : x⁻¹ ≤ C) : 1 ≤ x * C := by
    calc
      1 = x * x⁻¹ := (mul_inv_cancel₀ hx.ne').symm
      _ ≤ x * C := mul_le_mul_of_nonneg_left h hx.le
  have hc₁C := hfactor c₁ hc₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hc₁c₂C := hfactor (c₁ * c₂) (mul_pos hc₁ hc₂)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, ?_⟩
  intro t ht ht' A s hA hs
  have hscales (m : ℝ) (hm : 1 ≤ m) :
      scaleRA μ A m t ≤ C * scaleRA μ A m (1 / t) ∧
      scaleRA μ A m (1 / t) ≤ C * scaleRA μ A m t := by
    have hm₀ := zero_lt_one.trans_le hm
    -- At zero, the reciprocal in the statement is also zero.
    by_cases hz : t = 0
    · subst t
      simp only [div_zero]
      have h := le_mul_of_one_le_left (scaleRA_spec μ hA hm₀ 0).1.le hC
      exact ⟨h, h⟩
    · have hK := (abs_pos.mpr hz).trans_le ht'
      have hmem : |t| ∈ Icc (1 / L) L :=
        ⟨(one_div_le_one_div_of_le hK (le_max_right _ _)).trans ht, ht'.trans (le_max_right _ _)⟩
      have hrec := scales_inv_mem (zero_lt_one.trans_le hL) hmem
      have habs (x : ℝ) : scaleRA μ A m x = scaleRA μ A m |x| := by
        by_cases hx : 0 ≤ x
        · rw [abs_of_nonneg hx]
        · rw [abs_of_neg (lt_of_not_ge hx), scSwap_scaleRA_neg μ hrefl]
      have hforward := hcompare _ hmem
      have hreverse := hcompare _ hrec
      simp only [inv_inv] at hreverse
      rw [one_div, habs t, habs t⁻¹, abs_inv]
      exact ⟨scales_scaleRA_le μ hA hm₀ hC hc₁ hc₂ hc₁C hc₁c₂C hreverse,
        scales_scaleRA_le μ hA hm₀ hC hc₁ hc₂ hc₁C hc₁c₂C hforward⟩
  exact ⟨(hscales s hs).1, (hscales s hs).2,
    scales_envelopeB_le μ hρ hA hs (zero_le_one.trans hC) (fun m hm => (hscales m hm).1),
    scales_envelopeB_le μ hρ hA hs (zero_le_one.trans hC) (fun m hm => (hscales m hm).2)⟩

end FPPCurvature
