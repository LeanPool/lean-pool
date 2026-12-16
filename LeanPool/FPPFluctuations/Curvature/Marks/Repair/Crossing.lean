/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Turning one-layer tests at logarithmic tolerance into replacement cost bounds. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At scale `k ^ 19`, a polylogarithmic multiple of the transverse unit fits in the
slopes of the upper interval test. -/
theorem repair_crossing_shape_eventually (μ : PtNorm 1) {C γ uStar A : ℝ} (hC : 0 < C)
    (hγ : 0 < γ) (hu : 0 < uStar)
    (hscale : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 →
      Real.log ((k : ℝ) ^ 20) ^ A * scaleW μ ((k : ℝ) ^ 19) t ≤ uStar * (k : ℝ) ^ 19 := by
  obtain ⟨k₁, hk₁⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_log_rpow_le A
      (show 0 < (19 / 20) * γ by positivity) (div_pos hu hC))
  refine ⟨max 1 k₁, fun k hk t ht => ?_⟩
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast ((le_max_left 1 k₁).trans hk)
  let n := (k : ℝ) ^ 20
  let L := (k : ℝ) ^ 19
  have hL : 1 ≤ L := one_le_pow₀ hkR
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hlog := hk₁ k ((le_max_right 1 k₁).trans hk)
  change Real.log n ^ A ≤ (uStar / C) * n ^ ((19 / 20) * γ) at hlog
  have hpow : n ^ ((19 / 20) * γ) = L ^ γ := by
    dsimp only [n, L]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ)),
      ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ))]
    congr 1
    ring
  rw [hpow] at hlog
  have hprod : Real.log n ^ A * scaleU μ L t ≤ uStar := calc
    _ ≤ ((uStar / C) * L ^ γ) * (C * L ^ (-γ)) :=
      mul_le_mul hlog (hscale t ht L hL) (scaleU_pos μ hLpos t).le (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm (uStar / C), ← Real.rpow_add hLpos, add_neg_cancel, Real.rpow_zero,
        mul_one, div_mul_cancel₀ _ hC.ne']
  change Real.log n ^ A * scaleW μ L t ≤ uStar * L
  rw [← show scaleU μ L t * L = scaleW μ L t from div_mul_cancel₀ _ hLpos.ne', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hprod hLpos.le

private theorem repair_test_majorant {A B Cε p C ℓ v Q K₀ : ℝ} (hA : 0 ≤ A)
    (hCε : 0 < Cε) (hp : 0 ≤ p) (hC : 0 < C) (hℓ : 1 ≤ ℓ)
    (hv : 0 ≤ v) (hratio : v ≤ ℓ ^ A) (hQ : 0 ≤ Q)
    (hK₀ : 0 ≤ K₀) (hK₁ : K₀ ≤ C * (1 + v) ^ p * Q) :
    let R := max (max A B * Cε) (A * p)
    let C₁ := Cε * (2 + Real.log 3 + 2) ^ Cε
    let C₂ := C * 2 ^ p
    let E := Cε * (ℓ ^ B + Real.log 3 + Real.log (2 + v)) ^ Cε * Q
    E ≤ (C₁ + (3 / 2) * C₂) * ℓ ^ R * Q ∧
      (3 / 2) * K₀ + E ≤ (C₁ + (3 / 2) * C₂) * ℓ ^ R * Q := by
  dsimp only
  let R := max (max A B * Cε) (A * p)
  let C₁ := Cε * (2 + Real.log 3 + 2) ^ Cε
  let C₂ := C * 2 ^ p
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hlpos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  let z := ℓ ^ B
  let J := ℓ ^ max A B
  have hJ : 1 ≤ J := Real.one_le_rpow hℓ (hA.trans (le_max_left _ _))
  have hz : z ≤ J := Real.rpow_le_rpow_of_exponent_le hℓ (le_max_right _ _)
  have hratioJ := hratio.trans (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_left A B))
  have hlog : Real.log (2 + v) ≤ 2 + v := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + v by positivity)
    linarith
  have hsum : z + Real.log 3 + Real.log (2 + v) ≤ (2 + Real.log 3 + 2) * J := by
    have hmul := mul_le_mul_of_nonneg_left hJ (show 0 ≤ Real.log 3 + 2 by positivity)
    nlinarith only [hz, hratioJ, hlog, hmul]
  have hbase : 0 ≤ z + Real.log 3 + Real.log (2 + v) := by
    have : 0 ≤ Real.log (2 + v) := Real.log_nonneg (by linarith)
    positivity
  let E := Cε * (z + Real.log 3 + Real.log (2 + v)) ^ Cε * Q
  have hE : E ≤ C₁ * ℓ ^ R * Q := calc
    E ≤ Cε * (((2 + Real.log 3 + 2) * J) ^ Cε) * Q := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase hsum hCε.le) hCε.le) hQ
    _ = C₁ * ℓ ^ (max A B * Cε) * Q := by
      rw [Real.mul_rpow (by positivity) (by positivity : 0 ≤ J)]
      dsimp only [C₁, J]
      rw [Real.rpow_mul hlpos.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_left _ _)) hC₁) hQ
  have hAp : 1 ≤ ℓ ^ A := Real.one_le_rpow hℓ hA
  have hK : K₀ ≤ C₂ * ℓ ^ R * Q := calc
    _ ≤ C * (2 * ℓ ^ A) ^ p * Q :=
      hK₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith only [hratio, hAp]) hp) hC.le) hQ)
    _ = C₂ * ℓ ^ (A * p) * Q := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul hlpos.le]
      dsimp only [C₂]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_right _ _)) hC₂) hQ
  have hsumEQ : (3 / 2 : ℝ) * K₀ + E ≤ (C₁ + (3 / 2) * C₂) * ℓ ^ R * Q := by
    linarith only [hE, hK]
  exact ⟨le_trans (by linarith only [hK₀]) hsumEQ, hsumEQ⟩

private theorem repair_test_bounds {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i y w : ℤ}
    {ω : Config 1} {c₁ uStar Cε z M : ℝ} (hL : (0 : ℝ) < L)
    (htests : IntervalTests μ t ((y : ℝ) - t * (i * L)) L i (i + 1) c₁ uStar (1 / 2) Cε z ω)
    (hshape : |(w : ℝ) - y - t * L| ≤ uStar * L)
    (hK : 0 ≤ profileK μ t L ((w : ℝ) - y - t * L))
    (hprice : kernelPrice μ t (vtx L (w - y)) =
      tangentLine μ t (deriv (slopeCost μ) t) (vtx L (w - y)))
    (hmajor : (3 / 2) * profileK μ t L ((w : ℝ) - y - t * L) +
      Cε * (z + Real.log 3 + Real.log
        (2 + |(w : ℝ) - y - t * L| / scaleW μ L t)) ^ Cε * scaleR μ L t ≤ M) :
    ((-M : ℝ) : EReal) ≤ layerKernel μ t L i ω y w ∧
      layerKernel μ t L i ω y w ≤ (M : EReal) := by
  obtain ⟨hl, hu⟩ := repair_crossing_bounds_of_tests hL (by norm_num) htests hshape hK hprice
  refine ⟨le_trans (EReal.coe_le_coe_iff.mpr ?_) hl, hu.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  · linarith only [hmajor, hK]
  · linarith only [hmajor]

/-- The interval tests imply a two-sided layer bound, with the exponent absorbing the
deterministic profile and the logarithmic test error. -/
theorem repair_crossing_polylog (μ : PtNorm 1) {A B Cε p C : ℝ}
    (hA : 0 ≤ A) (hCε : 0 < Cε) (hp : 0 ≤ p) (hC : 0 < C)
    (hprofile : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s → ∀ d : ℝ,
      0 ≤ profileK μ t s d ∧ profileK μ t s d ≤
        C * (1 + |d| / scaleW μ s t) ^ p * scaleR μ s t) :
    ∃ K : ℝ, 1 < K ∧ ∃ n₀ : ℝ, ∀ n ≥ n₀, ∀ L : ℕ, 1 ≤ L →
      ∀ t : ℝ, |t| ≤ 1 → ∀ (i y w : ℤ) (ω : Config 1) (c₁ uStar : ℝ),
        IntervalTests μ t ((y : ℝ) - t * (i * L)) L i (i + 1) c₁ uStar
          (1 / 2) Cε (Real.log n ^ B) ω →
        |(w : ℝ) - y - t * L| ≤ uStar * L →
        |(w : ℝ) - y - t * L| ≤ Real.log n ^ A * scaleW μ L t →
        kernelPrice μ t (vtx L (w - y)) =
          tangentLine μ t (deriv (slopeCost μ) t) (vtx L (w - y)) →
        ((-(Real.log n ^ K * scaleR μ L t) : ℝ) : EReal) ≤ layerKernel μ t L i ω y w ∧
        layerKernel μ t L i ω y w ≤ ((Real.log n ^ K * scaleR μ L t : ℝ) : EReal) := by
  let R := max (max A B * Cε) (A * p)
  let K := R + 2
  have hR : 0 ≤ R := le_max_of_le_left (mul_nonneg (hA.trans (le_max_left _ _)) hCε.le)
  let C₁ := Cε * (2 + Real.log 3 + 2) ^ Cε
  let C₂ := C * 2 ^ p
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((repair_eventually_mul_log_rpow_le (A := R) (B := K) (C := C₁ + (3 / 2) * C₂)
      (by dsimp only [K]; linarith)).and (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨K, by dsimp only [K]; linarith, n₀, ?_⟩
  intro n hn L hL t ht i y w ω c₁ uStar htests hshape hoff hprice
  let Q := scaleR μ L t
  let ℓ := Real.log n
  let Δ := (w : ℝ) - y - t * L
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hL₁
  have hQ : 0 ≤ Q := Real.sSup_nonneg fun _ hr => hr.1.le
  have hW : 0 < scaleW μ L t := scaleW_pos μ hLpos t
  obtain ⟨habsorb, hℓ⟩ := hn₀ n hn
  have hratio : |Δ| / scaleW μ L t ≤ ℓ ^ A := (div_le_iff₀ hW).mpr hoff
  obtain ⟨hK₀, hK₁⟩ := hprofile t ht L hL₁ Δ
  have ⟨_, hsumEQ⟩ := repair_test_majorant (B := B) hA hCε hp hC hℓ
    (div_nonneg (abs_nonneg Δ) hW.le) hratio hQ hK₀ hK₁
  exact repair_test_bounds hLpos htests hshape hK₀ hprice
    (hsumEQ.trans (mul_le_mul_of_nonneg_right habsorb hQ))

end FPPCurvature
