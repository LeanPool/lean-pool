/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegCancel.Prefix
public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.RegLow.Geometry
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Lower tests at the two endpoints and the joint first-hit tail. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCancel_vtx_add (a i x : ℤ) :
    vtx a 0 + vtx i x = vtx (a + i) x := by
  apply Prod.ext
  · rfl
  · funext j
    simp [vtx]

private theorem regCancel_round_charge (μ : PtNorm 1) (t : ℝ) (n : ℕ) :
    |regLinear μ t (deriv (slopeCost μ) t) 0 (regTarget n t) - n * slopeCost μ t|
      ≤ μ.val (pt2 0 1) / 2 := by
  rw [regTarget, show (0 : Vertex 1) = vtx 0 0 from rfl, regLow_linear_eq]
  simp only [Int.cast_zero, sub_zero, mul_comm t (n : ℝ)]
  rw [show slopeCost μ t * n +
      deriv (slopeCost μ) t * ((round ((n : ℝ) * t) : ℝ) - n * t) - n * slopeCost μ t =
      deriv (slopeCost μ) t * ((round ((n : ℝ) * t) : ℝ) - n * t) by ring, abs_mul]
  exact mul_le_mul (powTree_abs_deriv_le μ t)
    (by rw [abs_sub_comm]; simpa only [one_div] using abs_sub_round ((n : ℝ) * t)) (abs_nonneg _)
      (apply_nonneg _ _)

private theorem regCancel_suffix_lower (μ : PtNorm 1) (t b c d : ℝ) (a : ℤ)
    (s : ℕ) (x y : ℤ) (ω : Config 1)
    (hω : translate (vtx a 0) ω ∉ regLowTerminalFailure μ t b s y c d)
    (p : (latticeGraph 1).Walk (vtx a x) (vtx (a + s) y)) :
    c * |(y : ℝ) - x - t * s| - d ≤
      (walkCost ω p : ℝ) - regLinear μ t b (vtx a x) (vtx (a + s) y) := by
  by_contra! h
  have hc : (passageTime (translate (vtx a 0) ω) (vtx 0 x) (vtx s y) : ℝ) ≤
      (walkCost ω p : ℝ) := by
    rw [passageTime_translate, add_comm (vtx 0 x), add_comm (vtx s y),
      regCancel_vtx_add, regCancel_vtx_add, add_zero]
    exact_mod_cast passageTime_le_walkCost ω p
  apply hω
  have hl : regLinear μ t b (vtx a x) (vtx (a + s) y) =
      regLinear μ t b (vtx 0 x) (vtx s y) := by
    rw [regLinear_vtx, regLinear_vtx]
    push_cast
    ring
  obtain ⟨q, hq⟩ := (regLow_exists_walkCost_lt_iff _ _ _
    (regLinear μ t b (vtx 0 x) (vtx s y) + c * |(y : ℝ) - x - t * s| - d)).mpr
      (hc.trans_lt (by linarith only [h, hl]))
  refine ⟨x, y, q, ⟨le_rfl, le_add_of_nonneg_right (sq_nonneg _)⟩, ?_⟩
  rw [regLow_transverse_eq]
  linarith only [hq]

private theorem regCancel_prefix_lower (μ : PtNorm 1) (t b c d : ℝ) (s : ℕ)
    (x : ℤ) (ω : Config 1) (hω : ω ∉ regLowFailure μ t b s 0 c d)
    (p : (latticeGraph 1).Walk 0 (vtx s x)) :
    c * |(x : ℝ) - t * s| - d ≤
      (walkCost ω p : ℝ) - regLinear μ t b 0 (vtx s x) := by
  by_contra! hp
  apply hω
  refine ⟨0, x, p, ⟨by norm_num, by simpa only [Int.cast_zero, zero_add] using sq_nonneg (scaleR μ
    s t)⟩, ?_⟩
  rw [regLow_transverse_eq, Int.cast_zero, sub_zero]
  change (walkCost ω p : ℝ) - regLinear μ t b 0 (vtx s x) < _
  exact hp

/-- On the three good events, both the reduced prefix and the squared-scale
height deviation have a common bound in terms of the full passage-time budget. -/
theorem regCancel_firstHit_good_bound (μ : PtNorm 1) {t : ℝ}
    {n : ℕ} {i : ℤ} (hi : 0 < i) (hin : i < n) {c D v U ρ : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hv : 1 ≤ v) (hU : 0 ≤ U)
    (hρ : 0 < ρ) (hQ : ρ ≤ scaleR μ n t)
    (ω : Config 1) (w : (latticeGraph 1).Walk 0 (regTarget n t))
    (hw : walkCost ω w = passageTime ω 0 (regTarget n t))
    {y : ℤ} (hy : regFirstHit i w = some (vtx i y)) :
    let b := deriv (slopeCost μ) t
    let m := i.toNat
    let k := (n - i : ℤ).toNat
    let q := scaleR μ n t
    let Q₁ := scaleR μ m t
    let Q₂ := scaleR μ k t
    let z := round ((n : ℝ) * t)
    ω ∉ regLowFailure μ t b m 0 (c / Q₁) (D * v * Q₁) →
    translate (vtx i 0) ω ∉ regLowTerminalFailure μ t b k z (c / Q₂) (D * v * Q₂) →
    |(passageTime ω 0 (regTarget n t) : ℝ) - n * slopeCost μ t| ≤ U * q →
    let B := U + μ.val (pt2 0 1) / (2 * ρ) + 2 * D * v
    |regPrefixCost μ t b i ω w| ≤ B * q ∧
      (c * |(y : ℝ) - t * i|) ≤ B * q ^ 2 := by
  intro b m k q Q₁ Q₂ z hp hs hf B
  have hm : (m : ℤ) = i := Int.toNat_of_nonneg hi.le
  have hk : (k : ℤ) = (n : ℤ) - i := Int.toNat_of_nonneg (by omega)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmle : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hkle : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have h₁ : Q₁ ≤ q := scaleR_mono μ hm₀ hmle t
  have h₂ : Q₂ ≤ q := scaleR_mono μ hk₀ hkle t
  have h₁pos : 0 < Q₁ := (scaleR_spec μ hm₀ t).1
  have h₂pos : 0 < Q₂ := (scaleR_spec μ hk₀ t).1
  have hq : 0 < q := hρ.trans_le hQ
  obtain ⟨p, s, hps, hA⟩ := regCancel_exists_prefix μ t b i ω w hy
  let R := (walkCost ω s : ℝ) - regLinear μ t b (vtx i y) (regTarget n t)
  let A := regPrefixCost μ t b i ω w
  have hR : -(D * v * q) ≤ R := by
    have H : i + (k : ℤ) = n := by omega
    have := regCancel_suffix_lower μ t b (c / Q₂) (D * v * Q₂) i k y z ω hs
      (s.copy rfl (by rw [H]; rfl))
    rw [CurvatureVariance.Infra.Geodesics.walkCost_copy] at this
    change c / Q₂ * |(z : ℝ) - y - t * k| - D * v * Q₂ ≤ _ at this
    have he : regLinear μ t b (vtx i y) (vtx (i + k) z) =
        regLinear μ t b (vtx i y) (regTarget n t) := by rw [H]; rfl
    rw [he] at this
    have hnon : 0 ≤ c / Q₂ * |(z : ℝ) - y - t * k| := by positivity
    have hmul := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ D * v by positivity)
    linarith only [this, hnon, hmul]
  have hP : c / Q₁ * |(y : ℝ) - t * i| - D * v * Q₁ ≤ A := by
    have hmi : (m : ℝ) = i := by exact_mod_cast hm
    have := regCancel_prefix_lower μ t b (c / Q₁) (D * v * Q₁) m y ω hp
      (p.copy rfl (by rw [hm]))
    rw [CurvatureVariance.Infra.Geodesics.walkCost_copy, hm, hmi, ← hA] at this
    exact this
  have hAR : A + R = (passageTime ω 0 (regTarget n t) : ℝ) -
        regLinear μ t b 0 (regTarget n t) := by
    dsimp only [A, R]
    rw [hA, ← hw, ← hps, walkCost_append, NNReal.coe_add,
      ← regCancel_linear_add μ t b 0 (vtx i y) (regTarget n t)]
    ring
  have hrnd := regCancel_round_charge μ t n
  have hround : μ.val (pt2 0 1) / 2 ≤ μ.val (pt2 0 1) / (2 * ρ) * q := by
    have hnon : 0 ≤ μ.val (pt2 0 1) / (2 * ρ) := by positivity
    calc
      _ = μ.val (pt2 0 1) / (2 * ρ) * ρ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ hnon
  have hfinal : A + R ≤ (U + μ.val (pt2 0 1) / (2 * ρ)) * q := by
    rw [hAR, add_mul]
    linarith only [le_abs_self ((passageTime ω 0 (regTarget n t) : ℝ) - n * slopeCost μ t),
      neg_le_abs (regLinear μ t b 0 (regTarget n t) - n * slopeCost μ t), hf, hrnd, hround]
  have hD₁ : D * v * Q₁ ≤ D * v * q := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAt : A ≤ (U + μ.val (pt2 0 1) / (2 * ρ) + D * v) * q := by
    linarith only [hR, hfinal, show (U + μ.val (pt2 0 1) / (2 * ρ) + D * v) * q =
      (U + μ.val (pt2 0 1) / (2 * ρ)) * q + D * v * q by ring]
  change |A| ≤ B * q ∧ _
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · have hNon : 0 ≤ c / Q₁ * |(y : ℝ) - t * i| := by positivity
    dsimp [B]
    linarith only [hP, hNon, hD₁, mul_nonneg hU hq.le, show 0 ≤ D * v * q by positivity,
      show 0 ≤ μ.val (pt2 0 1) / (2 * ρ) * q by positivity]
  · dsimp [B]
    linarith only [hAt, show 0 ≤ D * v * q by positivity]
  · have hP' : c * |(y : ℝ) - t * i| / Q₁ ≤ B * q := by
      rw [mul_div_right_comm]
      dsimp [B]
      linarith only [hP, hAt, hD₁]
    calc
      _ ≤ (B * q) * Q₁ := (div_le_iff₀ h₁pos).mp hP'
      _ ≤ (B * q) * q := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hB hq.le)
      _ = _ := by ring


/-- Uniform tails at the reduced cost and height scales for an interior first hit. -/
theorem regCancel_firstHit_tail {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {ρ a c D U : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hc : 0 < c) (hD : 0 < D) (hU : 0 < U)
    (hlow : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ (h v : ℝ), 1 ≤ v →
      P (regLowFailure μ t (deriv (slopeCost μ) t) s h (c / scaleR μ s t)
        (D * v * scaleR μ s t)) ≤ ENNReal.ofReal (D * Real.exp (-(a * v))) ∧
      P (regLowTerminalFailure μ t (deriv (slopeCost μ) t) s h (c / scaleR μ s t)
        (D * v * scaleR μ s t)) ≤ ENNReal.ofReal (D * Real.exp (-(a * v))))
    (n₀ : ℕ)
    (hprior : ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n → ∀ x : ℝ, 1 ≤ x →
      P {ω | U * x ^ 2 * scaleR μ n t <
        |(passageTime ω 0 (regTarget n t) : ℝ) - n * slopeCost μ t|} ≤
        ENNReal.ofReal (Real.exp (-x))) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n → ρ ≤ scaleR μ n t →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ᵐ ω ∂P, walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
      ∀ i : ℤ, 0 < i → i < n → ∀ x : ℝ, 1 ≤ x →
      P {ω | B * x ^ 2 * scaleR μ n t <
          |regPrefixCost μ t (deriv (slopeCost μ) t) i ω (γ ω)| ∨
        ∃ y : ℤ, regFirstHit i (γ ω) = some (vtx i y) ∧
          B * x ^ 2 * scaleR μ n t ^ 2 < |(y : ℝ) - t * i|} ≤
        ENNReal.ofReal (K * Real.exp (-x)) := by
  let L : ℝ := U + μ.val (pt2 0 1) / (2 * ρ) + 2 * D * (1 + a⁻¹)
  have hL : 0 < L := by dsimp [L]; positivity
  let B := max L (L / c)
  refine ⟨B, 2 * D + 1, hL.trans_le (le_max_left _ _), by positivity, ?_⟩
  intro t ht n hn hQ γ hγ i hi hin x hx
  let v := (1 + a⁻¹) * x
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hv : 1 ≤ v := hx.trans (le_mul_of_one_le_left hx₀ (by linarith only [inv_pos.mpr ha]))
  have hav : x ≤ a * v := by
    dsimp [v]
    have he : a * (1 + a⁻¹) = a + 1 := by rw [mul_add, mul_one, mul_inv_cancel₀ ha.ne']
    rw [← mul_assoc, he, add_mul, one_mul]
    linarith only [mul_nonneg ha.le hx₀]
  let q := scaleR μ n t
  let b := deriv (slopeCost μ) t
  let m := i.toNat
  let k := (n - i : ℤ).toNat
  have hm : 1 ≤ m := by omega
  have hk : 1 ≤ k := by omega
  let E := regLowFailure μ t b m 0 (c / scaleR μ m t) (D * v * scaleR μ m t)
  let G := regLowTerminalFailure μ t b k (round ((n : ℝ) * t))
    (c / scaleR μ k t) (D * v * scaleR μ k t)
  let S := (translate (vtx i 0)) ⁻¹' G
  let T := {ω : Config 1 | U * x ^ 2 * q <
    |(passageTime ω 0 (regTarget n t) : ℝ) - n * slopeCost μ t|}
  have hex : D * Real.exp (-(a * v)) ≤ D * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hav)) hD.le
  have hE : P E ≤ ENNReal.ofReal (D * Real.exp (-x)) :=
    (hlow t ht m hm 0 v hv).1.trans (ENNReal.ofReal_le_ofReal hex)
  have hS : P S ≤ ENNReal.ofReal (D * Real.exp (-x)) :=
    ((IsIIDWeights.measurePreserving_translate hP (vtx i 0)).measure_preimage_le G).trans
      ((hlow t ht k hk _ v hv).2.trans (ENNReal.ofReal_le_ofReal hex))
  have hT : P T ≤ ENNReal.ofReal (Real.exp (-x)) := hprior t ht n hn x hx
  have hcoef : U * x ^ 2 + μ.val (pt2 0 1) / (2 * ρ) + 2 * D * v ≤ L * x ^ 2 := by
    have hxx : x ≤ x ^ 2 := by nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]
    have hxx' : 1 ≤ x ^ 2 := hx.trans hxx
    dsimp [L, v]
    nlinarith only [mul_le_mul_of_nonneg_left hxx' (show 0 ≤ μ.val (pt2 0 1) / (2 *
        ρ) by positivity),
      mul_le_mul_of_nonneg_left hxx (show 0 ≤ 2 * D * (1 + a⁻¹) by positivity)]
  calc
    _ ≤ P (E ∪ S ∪ T) := by
      apply measure_mono_ae
      filter_upwards [hγ] with ω hw hω
      by_contra hbad
      have hES : ω ∉ E ∧ ω ∉ S := by simpa only [mem_union, not_or] using
        (show ω ∉ E ∪ S from fun h => hbad (Or.inl h))
      have hTT : |(passageTime ω 0 (regTarget n t) : ℝ) - n * slopeCost μ t| ≤ U * x ^ 2 * q :=
        le_of_not_gt (fun h => hbad (Or.inr h))
      have bounds (y : ℤ) (hy : regFirstHit i (γ ω) = some (vtx i y)) :=
        regCancel_firstHit_good_bound μ hi hin hc hD hv (show 0 ≤ U * x ^ 2 by positivity)
          hρ hQ ω (γ ω) hw hy hES.1 hES.2 hTT
      rcases hω with hcost | ⟨y, hy, hheight⟩
      · obtain ⟨y, hy⟩ := regFirstHit_exists (γ ω) hi.le hin.le
        have hle := (bounds y hy).1.trans (mul_le_mul_of_nonneg_right hcoef (hρ.le.trans hQ))
        have h := mul_le_mul_of_nonneg_right (le_max_left L (L / c))
          (mul_nonneg (sq_nonneg x) (hρ.le.trans hQ))
        nlinarith only [hle, h, hcost]
      · have hle := (bounds y hy).2.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg q))
        have hB : L ≤ B * c := (div_le_iff₀ hc).mp (le_max_right _ _)
        have h := mul_le_mul_of_nonneg_right hB (show 0 ≤ x ^ 2 * q ^ 2 by positivity)
        nlinarith only [hle, h, mul_lt_mul_of_pos_left hheight hc]
    _ ≤ (P E + P S) + P T := (measure_union_le _ _).trans
      (add_le_add (measure_union_le E S) le_rfl)
    _ ≤ _ := by
      refine (add_le_add (add_le_add hE hS) hT).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end FPPLattice
