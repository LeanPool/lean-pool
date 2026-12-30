/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Inputs.L1Norm
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.RegLow.Geometry
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough

/-! The ordinary lower tail when the loss parameter is at least a fixed fraction of the length
(regularity.tex, lines 313–317). -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

theorem regLow_rough_scale (μ : PtNorm 1) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
        r ≤ scaleR μ s t ∧ scaleR μ s t ≤ K * Real.sqrt s := by
  obtain ⟨r, K, hr, hK, hrough⟩ := scaleRA_rough μ
  refine ⟨r, 2 * K, hr, by positivity, fun t ht s hs => ?_⟩
  have hh := hrough t (ht.trans (by norm_num)) 1 s le_rfl (zero_lt_one.trans_le hs)
  rw [scaleRA_one, one_pow, one_mul, mul_one] at hh
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hsq : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs
  nlinarith only [mul_le_mul_of_nonneg_left hsq hK.le]

theorem regLow_measure_direct (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hd : Differentiable ℝ (slopeCost μ))
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (N : ℝ) (hN : 1 ≤ N) :
    ∃ c A δ K : ℝ, 0 < c ∧ 0 < A ∧ 0 < δ ∧ 0 < K ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ h v : ℝ, 1 ≤ v → (s : ℝ) ≤ N * v →
        P (regLowFailure μ t (deriv (slopeCost μ) t) s h (c / scaleR μ s t) (A * v)) ≤
          ENNReal.ofReal (K * Real.exp (-(δ * v))) := by
  obtain ⟨κ, hκ, hgap⟩ := exists_abs_subgradient_le_of_strictConvex μ hS 1
  obtain ⟨r, H, hr, hH, hscale⟩ := regLow_rough_scale μ
  let ε := κ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨B, K, δ, hB, hK, hδ, htail⟩ :=
    pow_measure_exists_lower_failure F hW P hP μ hμ ε hε
  let M := μ.val (pt2 1 0) + μ.val (pt2 0 1)
  have hM : 0 ≤ M := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  let A := (2 * M + 2 * ε) * N + 2 * B
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨r * ε, A, δ / 2, (H ^ 2 * N + 2) * K * (2 / δ),
    by positivity, hA, by positivity, by positivity, ?_⟩
  intro t ht s hs h v hv hsv
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0 : ℝ) ≤ s := by positivity
  obtain ⟨hq, hQ⟩ := hscale t ht s hsR
  let b := deriv (slopeCost μ) t
  have hb := hgap t ht b (reg_deriv_supporting_slope μ (hd t))
  have hg : slopeCost μ t ≤ M := by
    have hh := (le_abs_self (slopeCost μ t - slopeCost μ 0)).trans
      (abs_slopeCost_sub_le μ t 0)
    have hh' := mul_le_mul_of_nonneg_left ht (apply_nonneg μ.val (pt2 0 1))
    rw [sub_zero] at hh
    change slopeCost μ t - μ.val (pt2 1 0) ≤ μ.val (pt2 0 1) * |t| at hh
    dsimp [M]
    linarith only [hh, hh']
  let I := Finset.Icc ⌊h⌋ ⌊h + scaleR μ s t ^ 2⌋
  let E (x : ℤ) := {ω : Config 1 | ∃ z : ℤ × ℤ,
    (passageTime ω (vtx 0 x) (vtx z.1 (x + z.2)) : ℝ) <
      μ.val (pt2 (z.1 : ℝ) (z.2 : ℝ)) - ε * (|(z.1 : ℝ)| + |(z.2 : ℝ)|) - B * (1 + v)}
  have hsub : regLowFailure μ t b s h (r * ε / scaleR μ s t) (A * v) ⊆
      ⋃ x : I, E x := by
    rintro ω ⟨x, y, p, hx, hp⟩
    let z : ℝ := (y : ℝ) - x
    let u : ℝ := z - t * s
    have hu : regTransverse t (vtx 0 x) (vtx s y) = u := regLow_transverse_eq s t x y
    have hlin : regLinear μ t b (vtx 0 x) (vtx s y) = slopeCost μ t * s + b * u :=
      regLow_linear_eq μ s t b x y
    have hz : |u| ≤ |z| + s := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hs₀]
      exact add_le_add_right (mul_le_of_le_one_left hs₀ ht) _
    have hzu : |z| ≤ |u| + s := by
      rw [show z = u + t * s by dsimp [u]; ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg hs₀]
      exact add_le_add_right (mul_le_of_le_one_left hs₀ ht) _
    have hμz := pow_timeConstant_pt2_lower μ (s : ℝ) z
    rw [abs_of_nonneg hs₀] at hμz
    have hbu := le_abs_self (b * u)
    rw [abs_mul] at hbu
    have hγ : r * ε / scaleR μ s t ≤ ε := by
      apply (div_le_iff₀ (hr.trans_le hq)).mpr
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hq hε.le
    have hcost : (passageTime ω (vtx 0 x) (vtx s y) : ℝ) ≤ walkCost ω p :=
      NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω p)
    have hlarge : (2 * M + 2 * ε) * s + B * (1 + v) ≤ A * v := by
      dsimp [A]
      nlinarith only [mul_le_mul_of_nonneg_left hsv
        (show 0 ≤ 2 * M + 2 * ε by positivity), mul_le_mul_of_nonneg_left hv hB.le]
    have hbound : (passageTime ω (vtx 0 x) (vtx s y) : ℝ) <
        μ.val (pt2 s z) - ε * (s + |z|) - B * (1 + v) := by
      rw [hu, hlin] at hp
      have hκε : κ * |u| = 4 * ε * |u| := by dsimp [ε]; ring
      dsimp [M] at hg hlarge
      nlinarith only [hp, hcost, hμz, hbu, hlarge,
        mul_le_mul_of_nonneg_right hb (abs_nonneg u),
        mul_le_mul_of_nonneg_right hγ (abs_nonneg u),
        mul_le_mul_of_nonneg_right hg hs₀,
        mul_le_mul_of_nonneg_left hz (apply_nonneg μ.val (pt2 0 1)),
        mul_le_mul_of_nonneg_left hzu hε.le,
        mul_nonneg hε.le (abs_nonneg u), hκε]
    have hxI : x ∈ I := Finset.mem_Icc.mpr
      ⟨(Int.floor_mono hx.1).trans_eq (Int.floor_intCast x),
        Int.le_floor.mpr hx.2⟩
    refine mem_iUnion.mpr ⟨⟨x, hxI⟩, ⟨((s : ℤ), y - x), ?_⟩⟩
    simpa only [add_sub_cancel, Int.cast_natCast, Int.cast_sub, abs_of_nonneg hs₀, z] using hbound
  have hcard : (I.card : ℝ) ≤ (H ^ 2 * N + 2) * v := by
    have hsq := pow_le_pow_left₀ (hr.trans_le hq).le hQ 2
    rw [mul_pow, Real.sq_sqrt hs₀] at hsq
    refine (regLow_card_floor_interval h _ (sq_nonneg _)).trans ?_
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hsv (sq_nonneg H), hv]
  have hev : v * Real.exp (-(δ * v)) ≤ (2 / δ) * Real.exp (-(δ / 2 * v)) := by
    have h := Real.add_one_le_exp (δ / 2 * v)
    have h' : v ≤ (2 / δ) * Real.exp (δ / 2 * v) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hδ).2
      linarith only [h]
    calc
      _ ≤ ((2 / δ) * Real.exp (δ / 2 * v)) * Real.exp (-(δ * v)) :=
        mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le P (fun x : I => E x)).trans ?_)
  calc
    _ ≤ ∑ _x : I, ENNReal.ofReal (K * Real.exp (-(δ * v))) := by
      exact Finset.sum_le_sum fun x _ => htail x v (by linarith)
    _ = ENNReal.ofReal ((I.card : ℝ) * (K * Real.exp (-(δ * v)))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ((H ^ 2 * N + 2) * v) * (K * Real.exp (-(δ * v))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ((H ^ 2 * N + 2) * K) * (v * Real.exp (-(δ * v))) := by ring
        _ ≤ _ := by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hev (by positivity : 0 ≤ (H ^ 2 * N + 2) * K)

end FPPLattice
