/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegLocal.Geometry
import LeanPool.FPPFluctuations.Lattice.RegLocal.Point
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Symm
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Deterministic norm estimates for the anchor comparison -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regLocal_reducedNorm_eq (μ : PtNorm 1) (t b : ℝ) (x y : Vertex 1)
    (hn : 0 < (y.1 : ℝ) - (x.1 : ℝ)) :
    μ.val (point y - point x) - regLinear μ t b x y =
      ((y.1 : ℝ) - (x.1 : ℝ)) *
        regTangent μ t b (regTransverse t x y / ((y.1 : ℝ) - (x.1 : ℝ))) := by
  rw [regLocal_norm_eq_slope μ x y hn, regLocal_linear_eq]
  let n : ℝ := (y.1 : ℝ) - (x.1 : ℝ)
  let d : ℝ := (y.2 0 : ℝ) - (x.2 0 : ℝ)
  change n * slopeCost μ (d / n) - (slopeCost μ t * n + b * (d - t * n)) =
    n * regTangent μ t b ((d - t * n) / n)
  have hn' : n ≠ 0 := hn.ne'
  unfold regTangent
  rw [show t + (d - t * n) / n = d / n by field_simp [hn']; ring]
  field_simp [hn']
  ring

theorem regLocal_reducedNorm_bounds (μ : PtNorm 1) {m t c p U D : ℝ} (hm : 0 < m)
    (hc : 0 < c) (hp : 1 ≤ p) (hD : 16 ≤ D)
    (htangent : ∀ u : ℝ, 0 < u → u ≤ U →
      c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
      c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u))
    (hpower : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ U →
      c * (v / u) ^ p * secondDiff μ t u ≤ secondDiff μ t v)
    (x y : Vertex 1) :
    let n := (y.1 : ℝ) - (x.1 : ℝ)
    let q := scaleR μ m t
    let d := regTransverse t x y
    m / 2 ≤ n → n ≤ 4 * m → |d| / n ≤ U →
    let R := μ.val (point y - point x) - regLinear μ t (deriv (slopeCost μ) t) x y
    0 ≤ R ∧ (D / 2 * q ^ 2 ≤ |d| → c ^ 2 / 16 * D * q ≤ R) := by
  intro n q d hn₀ hn₁ hu R
  have hn : 0 < n := by linarith
  have hspec := Provider.scaleR_spec μ hm t
  have hq : 0 < q := hspec.1
  let k := d / n
  let u := q ^ 2 / m
  have hku : |k| ≤ U := by simpa [k, abs_div, abs_of_pos hn] using hu
  have hnorm : R = n * regTangent μ t (deriv (slopeCost μ) t) k :=
    regLocal_reducedNorm_eq μ t _ x y hn
  have ht : c * secondDiff μ t |k| ≤ regTangent μ t (deriv (slopeCost μ) t) k := by
    rcases lt_trichotomy k 0 with h | h | h
    · simpa only [abs_of_neg h, neg_neg] using (htangent (-k) (neg_pos.mpr h)
        (by rwa [abs_of_neg h] at hku)).2
    · simp [h, secondDiff_zero_right, regTangent]
    · simpa only [abs_of_pos h] using (htangent k h (by rwa [abs_of_pos h] at hku)).1
  refine ⟨?_, fun hfar => ?_⟩
  · rw [hnorm]
    exact mul_nonneg hn.le ((mul_nonneg hc.le (secondDiff_nonneg μ t _)).trans ht)
  · have hu₀ : 0 < u := by dsimp [u]; positivity
    have hku' : (D / 8) * u ≤ |k| := by
      rw [show |k| = |d| / n by simp [k, abs_div, abs_of_pos hn]]
      apply (le_div_iff₀ hn).2
      have hh := mul_le_mul_of_nonneg_left hn₁ (show 0 ≤ D / 8 * u by positivity)
      refine hh.trans (le_trans ?_ hfar)
      dsimp [u]
      field_simp
      ring_nf
      exact le_rfl
    have hratio : D / 8 ≤ |k| / u := (le_div_iff₀ hu₀).2 hku'
    have hratio₁ : 1 ≤ |k| / u := by linarith
    have huk : u ≤ |k| := by
      have := (le_div_iff₀ hu₀).1 hratio₁
      simpa using this
    have hpow : D / 8 ≤ (|k| / u) ^ p := hratio.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hratio₁ hp)
    have hdiff : m * secondDiff μ t u = q := hspec.2
    have hu₂ : 0 ≤ secondDiff μ t u := secondDiff_nonneg _ _ _
    rw [hnorm]
    calc c ^ 2 / 16 * D * q = (m / 2) * (c * (c * (D / 8) * secondDiff μ t u)) := by
          rw [← hdiff]; ring
      _ ≤ n * (c * (c * (|k| / u) ^ p * secondDiff μ t u)) := by gcongr
      _ ≤ n * (c * secondDiff μ t |k|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpower u |k| hu₀ huk hku) hc.le) hn.le
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hn.le

theorem regLocal_slope_lower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ G : ℝ, 0 < G ∧ ∀ t : ℝ, G ≤ slopeCost μ t := by
  refine ⟨slopeCost μ 0, ?_, fun t => ?_⟩
  · apply lt_of_le_of_ne (apply_nonneg _ _)
    intro he
    have hh := μ.property _ he.symm
    have hr := congrArg (fun p : Pt 1 => (WithLp.ofLp p).1) hh
    norm_num [pt2] at hr
  · have hmid := slopeCost_convexOn μ |>.2 (mem_univ t) (mem_univ (-t))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
    have hrefl : slopeCost μ t = slopeCost μ (-t) := timeConstant_refl F P hP μ hμ 1 t
    norm_num [smul_eq_mul, hrefl.symm, ← add_mul] at hmid ⊢
    exact hmid

theorem regLocal_deriv_bound (μ : PtNorm 1) (t : ℝ) :
    |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (apply_nonneg _ _)
  exact Filter.Eventually.of_forall fun s => by
    simpa only [Real.norm_eq_abs] using abs_slopeCost_sub_le μ s t

theorem regLocal_scale_eventually (μ : PtNorm 1) {c C ξ : ℝ} (hc : 0 < c)
    (hξ : 0 < ξ)
    (hscale : ∀ t : ℝ, |t| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      c * (m : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ m t ∧
      scaleR μ m t ≤ C * (m : ℝ) ^ (1 / 2 - ξ : ℝ))
    {ε B : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ t : ℝ, |t| ≤ 1 →
      let q := scaleR μ m t
      0 < q ∧ B ≤ q ^ 2 ∧ q ^ 2 ≤ ε * (m : ℝ) ∧ q ≤ ε * m := by
  have hsmall : Tendsto (fun m : ℕ => C ^ 2 * (m : ℝ) ^ (-2 * ξ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * ξ)).comp
      tendsto_natCast_atTop_atTop |>.const_mul (C ^ 2)
  have hbig : Tendsto (fun m : ℕ => c * (m : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop |>.const_mul_atTop hc
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hsmall.eventually_le_const hε).and (hbig.eventually_ge_atTop (max 1 (Real.sqrt B))))
  refine ⟨max 2 N, le_max_left _ _, fun m hm t ht => ?_⟩
  have hm₂ : 2 ≤ m := (le_max_left _ _).trans hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hlo, hhi⟩ := hscale t ht m (by omega)
  obtain ⟨hs, hb⟩ := hN m ((le_max_right _ _).trans hm)
  let q := scaleR μ m t
  have hq₁ : 1 ≤ q := (le_max_left _ _).trans (hb.trans hlo)
  have hB : B ≤ q ^ 2 := by
    by_cases h : 0 ≤ B
    · have hq := (le_max_right 1 (Real.sqrt B)).trans (hb.trans hlo)
      simpa only [Real.sq_sqrt h] using pow_le_pow_left₀ (Real.sqrt_nonneg B) hq 2
    · exact (le_of_not_ge h).trans (sq_nonneg _)
  have hq₂ : q ^ 2 ≤ ε * m := by
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ q) hhi 2
    have hep : ((1 / 2 - ξ : ℝ) * 2) = -2 * ξ + 1 := by ring
    have hp : ((m : ℝ) ^ (1 / 2 - ξ : ℝ)) ^ (2 : ℕ) =
        (m : ℝ) ^ ((1 / 2 - ξ : ℝ) * 2) := by
      rw [Real.rpow_mul hmR.le]
      exact (Real.rpow_natCast _ 2).symm
    rw [mul_pow, hp, hep,
      Real.rpow_add hmR, Real.rpow_one, ← mul_assoc] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right hs hmR.le)
  exact ⟨by linarith, hB, hq₂, (le_mul_of_one_le_right (by linarith : 0 ≤ q) hq₁).trans
    (by simpa only [pow_two] using hq₂)⟩

end FPPLattice
