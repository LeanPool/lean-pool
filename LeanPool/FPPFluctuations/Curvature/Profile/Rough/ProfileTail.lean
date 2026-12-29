/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.HolderTail
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.IntegerTails
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Interpolation
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Window
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The root-increment and Hölder tails for the linearly interpolated tilted profile (pl:2561–2595).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance.Infra.FPP

/-- A tilted minimizer with a displaced visit to column `s`. -/
private def roughHitEvent (μ : PtNorm 1) (t : ℝ) (N s : ℕ) (v : ℝ) : Set (Config 1) :=
  {ω | ∃ (k : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N k)),
    IsStripWalk 0 N π ∧ reducedCost μ t (deriv (slopeCost μ) t) ω π =
      (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal ∧
    ∃ z ∈ π.support, z.1 = s ∧ v * scaleW μ s t < |lineOffset t 0 z|}

private theorem rough_window_measure_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw
  F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t κ : ℝ) (hκ : 0 < κ)
    (hb : |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (N s : ℕ) (hs : 2 ≤ s) (hsN : s ≤ N) (i j : ℤ) (hsW : |(i : ℝ) - j| ≤ scaleW μ s t)
    (Z : Config 1 → ℝ) (v u Cz Ck p₁ p : ℝ) (hCz : 0 < Cz) (hCk : 0 < Ck) (hp₁₀ : 0 ≤ p₁)
    (hpz : Cz ≤ p) (hpk : p₁ ≤ p) (hv : 1 ≤ v) (hZ₁ : ∀ ω, 1 ≤ Z ω)
    (hsm : 2 * (v + 1) * scaleU μ s t ≤ u) (hQs : 0 ≤ scaleR μ s t)
    (hK : ∀ y : ℝ, 0 ≤ profileK μ t s y ∧
      profileK μ t s y ≤ Ck * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t)
    (hZcost : ∀ᵐ ω ∂P, ∀ x y : Vertex 1, (0 : ℝ) ≤ x.1 → (y.1 : ℝ) ≤ 0 + 8 * s →
      (s : ℝ) ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * (s : ℝ) →
      (1 - 1 / 2) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
          Cz * (Z ω + Real.log (profileH μ t i s x y)) ^ Cz * scaleR μ s t ≤
        (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
      (|lineOffset t 0 (y - x)| ≤ u * ((y.1 - x.1 : ℤ) : ℝ) →
        (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
          (1 + 1 / 2) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
            Cz * (Z ω + Real.log (profileH μ t i s x y)) ^ Cz * scaleR μ s t ∧
        (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
          (1 + 1 / 2) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
            Cz * (Z ω + Real.log (profileH μ t i s x y)) ^ Cz * scaleR μ s t)) :
    P {ω | ((3 / 2) * (Ck * 5 ^ p₁) + 2 * (Cz * 7 ^ Cz)) * v ^ p * scaleR μ s t <
      |(regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal -
        (regFlat μ t (deriv (slopeCost μ) t) 0 N j ω).toReal|} ≤
      P (((translate (vtx 0 i)) ⁻¹' roughHitEvent μ t N s v ∪
        (translate (vtx 0 j)) ⁻¹' roughHitEvent μ t N s v) ∪ {ω | v < Z ω}) := by
  let b := deriv (slopeCost μ) t
  let Y (q : ℤ) (ω : Config 1) := (regFlat μ t b 0 N q ω).toReal
  let w := |(i : ℝ) - j|
  let Bq (q : ℤ) := (translate (vtx 0 q)) ⁻¹' roughHitEvent μ t N s v
  let Bz : Set (Config 1) := {ω | v < Z ω}
  let Az := Cz * 7 ^ Cz
  let Ak := Ck * 5 ^ p₁
  let Aw := (3 / 2) * Ak + 2 * Az
  have hAz : 0 ≤ Az := by dsimp [Az]; positivity
  have hAk : 0 ≤ Ak := by dsimp [Ak]; positivity
  have hw : 0 ≤ w := abs_nonneg _
  change P {ω | Aw * v ^ p * scaleR μ s t < |Y i ω - Y j ω|} ≤ P (Bq i ∪ Bq j ∪ Bz)
  apply measure_mono_ae
  have hA := rough_regFlat_ae_attained F hU P hP μ hμ t b κ hκ hb N (hs.trans hsN) 0
  have hAi := (IsIIDWeights.measurePreserving_translate hP (vtx 0 i)).quasiMeasurePreserving.ae hA
  have hAj := (IsIIDWeights.measurePreserving_translate hP (vtx 0 j)).quasiMeasurePreserving.ae hA
  filter_upwards [hAi, hAj, hZcost,
    ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hU.assumptionW.2 P hP]
    with ω hi hj hco hgeo hω
  by_contra hn
  have hZv : Z ω ≤ v := le_of_not_gt (fun h => hn (Or.inr h))
  have hloc (q k : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N k))
      (hπ : IsStripWalk 0 N π) (hπmin : reducedCost μ t b (translate (vtx 0 q) ω) π =
        Y 0 (translate (vtx 0 q) ω)) (hnq : ω ∉ Bq q) :
      ∃ (π' : (latticeGraph 1).Walk (vtx 0 q) (vtx N (k + q))),
        IsStripWalk 0 N π' ∧ reducedCost μ t b ω π' = Y q ω ∧
        ∀ z ∈ π'.support, z.1 = s → |lineOffset t q z| ≤ v * scaleW μ s t := by
    obtain ⟨π', hπ', hval, hsupport⟩ := rough_minimizer_translate μ t b N q k ω π hπ hπmin
    refine ⟨π', hπ', hval, fun z hz hzcol => ?_⟩
    rw [hsupport, List.mem_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    rw [rough_lineOffset_shift]
    have hzcol' : z'.1 = (s : ℤ) := (add_zero z'.1).symm.trans hzcol
    apply le_of_not_gt
    intro hb
    apply hnq
    exact ⟨k, π, hπ, hπmin, z', hz', hzcol', hb⟩
  have hi₀ := hi.1
  have hi₁ := hi.2.1
  have hj₀ := hj.1
  have hj₁ := hj.2.1
  rw [rough_regFlat_translate] at hi₀ hi₁ hj₀ hj₁
  obtain ⟨ki, πi, hπi, hmini⟩ := hi.2.2
  obtain ⟨kj, πj, hπj, hminj⟩ := hj.2.2
  obtain ⟨πi', hπi', hmini', hloc_i⟩ := hloc i ki πi hπi hmini (fun h => hn (Or.inl (Or.inl h)))
  obtain ⟨πj', hπj', hminj', hloc_j⟩ := hloc j kj πj hπj hminj (fun h => hn (Or.inl (Or.inr h)))
  have H := rough_window_controls μ t i s hs u Cz Ck p₁ (Z ω) v hCz hCk hp₁₀
    (hZ₁ ω) hZv hsm hQs hK ω hco
  have hW0 : 0 ≤ scaleW μ s t := sq_nonneg _
  have hx (q : ℤ) (hq : |(q : ℝ) - i| ≤ w) :
      |lineOffset t i (vtx 0 q)| ≤ (v + 1) * scaleW μ s t := by
    rw [rough_lineOffset_vtx]
    exact hq.trans (hsW.trans (le_mul_of_one_le_left hW0 (by linarith only [hv])))
  have hx_i : |lineOffset t i (vtx 0 i)| ≤ (v + 1) * scaleW μ s t :=
    hx i (by simp only [sub_self, abs_zero]; exact hw)
  have hx_j : |lineOffset t i (vtx 0 j)| ≤ (v + 1) * scaleW μ s t :=
    hx j (by dsimp [w]; rw [abs_sub_comm])
  have hz_i z hz hc : |lineOffset t i z| ≤ (v + 1) * scaleW μ s t :=
    (hloc_i z hz hc).trans (by linarith only [hW0])
  have hz_j (z : Vertex 1) (hz : z ∈ πj'.support) (hc : z.1 = s) : |lineOffset t i z| ≤
    (v + 1) * scaleW μ s t := by
    rw [show lineOffset t i z = lineOffset t j z + ((j : ℝ) - i) by unfold lineOffset; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (j : ℝ) i]
    linarith only [hloc_j z hz hc, hsW]
  let A := Az * v ^ Cz * scaleR μ s t
  let U := (3 / 2) * (Ak * v ^ p₁ * scaleR μ s t) + A
  have h₁ : Y i ω - Y j ω ≤ U + A :=
    rough_splice_of_window μ t N s hs hsN i j (kj + j) ω A U hi₀ hi₁ πj' hπj' hminj' hgeo
      (fun z hz hc => (H _ _ rfl hc hx_j (hz_j z hz hc)).1)
      (fun z hz hc => (H _ _ rfl hc hx_i (hz_j z hz hc)).2)
  have h₂ : Y j ω - Y i ω ≤ U + A :=
    rough_splice_of_window μ t N s hs hsN j i (ki + i) ω A U hj₀ hj₁ πi' hπi' hmini' hgeo
      (fun z hz hc => (H _ _ rfl hc hx_i (hz_i z hz hc)).1)
      (fun z hz hc => (H _ _ rfl hc hx_j (hz_i z hz hc)).2)
  have hku := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hv hpk) hAk) hQs
  have hzu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hv hpz) hAz) hQs
  have hmid : U + A ≤ Aw * v ^ p * scaleR μ s t := by
    dsimp [U, A, Aw]
    nlinarith only [hku, hzu]
  exact (not_lt_of_ge ((abs_sub_le_iff.mpr ⟨h₁, h₂⟩).trans hmid)) hω

/-- The statement assumed as `h_profile_hits_of_useful` in `rough_integer_increment_of_inputs`. -/
private abbrev ProfileHitsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ s : ℝ, 1 ≤ s → s ≤ N → ∀ B : ℝ, 1 ≤ B →
        P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
            ((IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx
              N j) =
                (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
              (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
                ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
              (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))) ∧
            ∃ z ∈ π.support, s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
              B * scaleW μ s t < |lineOffset t 0 z|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ)))

/-- The statement assumed as `h_profile_flat_of_useful` in `rough_integer_increment_of_inputs`. -/
private abbrev ProfileFlatOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ B : ℝ, 1 ≤ B →
        P {ω | B * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ)))

/-- The statement assumed as `h_profile_cost_window_of_useful` in
`rough_integer_increment_of_inputs`. -/
private abbrev ProfileCostWindowOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
        ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
          (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
          ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
            s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
            (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
              (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
            (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
              (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
              (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t)

/-- The statement assumed as `h_profileE_profileK_bounds_of_useful` in
`rough_integer_increment_of_inputs`. -/
private abbrev ProfileEProfileKBoundsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
          (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
            c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
            profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
          (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
            profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t)

/-- The statement assumed as `h_scaleR_growth` in `rough_integer_increment_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_scaleR_envelopeB_rough_of_useful` in
`rough_integer_increment_of_inputs`. -/
private abbrev ScaleREnvelopeBRoughOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T),
      ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
        c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
        envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ)

/-- The statement assumed as `h_exists_abs_deriv_slopeCost_le_of_useful` in
`rough_integer_increment_of_inputs`. -/
private abbrev ExistsAbsDerivSlopeCostLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ

/-- The proof of `rough_integer_increment_of_inputs`, stated with names for its long hypotheses.
-/
private theorem rough_integer_increment_of_inputs_core
    (h_profile_hits_of_useful : ProfileHitsOfUsefulInput)
    (h_profile_flat_of_useful : ProfileFlatOfUsefulInput)
    (h_profile_cost_window_of_useful : ProfileCostWindowOfUsefulInput)
    (h_profileE_profileK_bounds_of_useful : ProfileEProfileKBoundsOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput)
    (h_scaleR_envelopeB_rough_of_useful : ScaleREnvelopeBRoughOfUsefulInput)
    (h_exists_abs_deriv_slopeCost_le_of_useful : ExistsAbsDerivSlopeCostLeOfUsefulInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ K c C θ p : ℝ, 0 < K ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧ 0 < p ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N → ∀ i j : ℤ, i ≠ j →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | K * v ^ p * Real.sqrt |(i : ℝ) - j| <
          |(regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal -
            (regFlat μ t (deriv (slopeCost μ) t) 0 N j ω).toReal|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  obtain ⟨ch, Ch, θh, hch, hCh, hθh, hhits⟩ := h_profile_hits_of_useful F hU P hP μ hμ
  obtain ⟨cf, Cf, θf, hcf, hCf, hθf, hflat⟩ := h_profile_flat_of_useful F hU P hP μ hμ
  obtain ⟨u, hu, hcost⟩ := h_profile_cost_window_of_useful F hU P hP μ hμ
  obtain ⟨cz, Cz, θz, hcz, hCz, hθz, hcost⟩ := hcost (1 / 2) (by norm_num)
  obtain ⟨p₀, p₁, _, Ck, _, hp₀, hp₁, _, hCk, _, hpower⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  have hp₁₀ : 0 ≤ p₁ := by linarith only [hp₀, hp₁]
  obtain ⟨_, _, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨ξ, cr, Cr, hξ, _, hcr, hCr, hrough⟩ :=
    h_scaleR_envelopeB_rough_of_useful F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨κ, hκ, hκb⟩ := h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  obtain ⟨Dd, cd, Cd, hDd, hcd, hCd, hdetour⟩ := rough_detour_tail F hU P hP μ hμ
  let D := max 2 ((2 * Cr) ^ 2)
  have hD : 2 ≤ D := le_max_left _ _
  let M := max 1 Cr
  have hM : 1 ≤ M := le_max_left _ _
  let β := 1 / (2 * ξ)
  let p := max 1 (max β (max p₁ Cz))
  have hp : 1 ≤ p := le_max_left _ _
  have hpβ : β ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have hpk : p₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpz : Cz ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let Ad := Cr * (4 * Cr ^ 2 / u) ^ β
  let Az := Cz * 7 ^ Cz
  let Ak := Ck * 5 ^ p₁
  let Aw := (3 / 2) * Ak + 2 * Az
  have hAd : 0 ≤ Ad := by dsimp [Ad]; positivity
  have hAw : 0 ≤ Aw := by dsimp [Aw, Ak, Az]; positivity
  let K := max (2 * M) (max (Dd * (Ad + 1)) (Aw * Real.sqrt D))
  have hKf : 2 * M ≤ K := le_max_left _ _
  have hKd : Dd * (Ad + 1) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKw : Aw * Real.sqrt D ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 < K := (by linarith only [hM] : 0 < 2 * M).trans_le hKf
  let c := min cf (min cd (min ch cz))
  let θ := min θf (min 1 (min θh θz))
  let C := max (Cf + Cf) (max Cd (Ch + Ch + Cz))
  have hc : 0 < c := lt_min hcf (lt_min hcd (lt_min hch hcz))
  have hθ : 0 < θ := lt_min hθf (lt_min one_pos (lt_min hθh hθz))
  have hC : 0 < C := (add_pos hCf hCf).trans_le (le_max_left _ _)
  refine ⟨K, c, C, θ, p, hK, hc, hC, hθ, zero_lt_one.trans_le hp, ?_⟩
  intro t ht N hN i j hij v hv
  let w := |(i : ℝ) - j|
  let b := deriv (slopeCost μ) t
  let Y (q : ℤ) (ω : Config 1) := (regFlat μ t b 0 N q ω).toReal
  let E (r : ℝ) : Set (Config 1) := {ω | r < |Y i ω - Y j ω|}
  change P (E (K * v ^ p * Real.sqrt w)) ≤ _
  have hw : 1 ≤ w := by
    change (1 : ℝ) ≤ |(i : ℝ) - j|
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
  have hv0 := zero_lt_one.trans_le hv
  have hsqrt : 1 ≤ Real.sqrt w := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hw
  have hvs : v ≤ v ^ p := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hv hp
  have hpv : 0 ≤ v ^ p := Real.rpow_nonneg hv0.le _
  have hR0 (s : ℝ) (hs : 1 ≤ s) : 0 ≤ scaleR μ s t :=
    (mul_nonneg hcr.le (Real.rpow_nonneg (zero_le_one.trans hs) _)).trans (hrough s hs t ht).1
  have hRup (s : ℝ) (hs : 1 ≤ s) : scaleR μ s t ≤ Cr * s ^ (1 / 2 - ξ) :=
    (hrough s hs t ht).2.1.trans (hrough s hs t ht).2.2
  have hRgrowth r s hr hrs := (hgrowth t ht r s hr hrs).2.1
  have hflatcase (hQ : scaleR μ N t ≤ M * Real.sqrt w) :
      P (E (K * v ^ p * Real.sqrt w)) ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
    have hf := rough_flat_pair_tail F P hP μ t b N i j (M * Real.sqrt w) cf Cf θf v hCf.le hQ
      (hflat t ht N hN v hv) hv0.le
    have hth : 2 * (M * Real.sqrt w) * v ≤ K * v ^ p * Real.sqrt w := by
      calc
        _ = (2 * M) * v * Real.sqrt w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hKf hvs hv0.le hK.le) (Real.sqrt_nonneg _)
    refine ((measure_mono (fun _ hw' => lt_of_le_of_lt hth hw')).trans hf).trans ?_
    exact rough_exp_tail_mono hc.le hC.le (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) hv
  by_cases hN₁ : N = 1
  · apply hflatcase
    have hh := hRup 1 le_rfl
    rw [Real.one_rpow, mul_one] at hh
    simpa only [hN₁, Nat.cast_one, mul_one] using
      hh.trans ((le_max_right 1 Cr).trans (le_mul_of_one_le_right (zero_le_one.trans hM) hsqrt))
  have hN₂ : 2 ≤ N := by omega
  by_cases hlargeW : scaleW μ N t ≤ w
  · apply hflatcase
    have hh := Real.sqrt_le_sqrt hlargeW
    rw [scaleW, Real.sqrt_sq (hR0 N (by exact_mod_cast hN))] at hh
    exact hh.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hM)
  have hW₂ : scaleW μ 2 t ≤ D := by
    have hR₂ := hRup 2 (by norm_num)
    have h₂ : (2 : ℝ) ^ (1 / 2 - ξ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 / 2 - ξ ≤ 1 by linarith only [hξ])
    unfold scaleW
    apply (pow_le_pow_left₀ (hR0 2 (by norm_num)) (hR₂.trans (mul_le_mul_of_nonneg_left h₂ hCr.le))
      2).trans
    rw [mul_comm Cr]
    exact le_max_right _ _
  obtain ⟨s, hs, hsN, hsW, hWs⟩ :=
    rough_select_scale μ t w D hw hD hW₂ hRgrowth hR0 N hN₂ (le_of_not_ge hlargeW)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hQs := hR0 s hs1
  have hsqrt_Q : Real.sqrt w ≤ scaleR μ s t := by
    simpa only [scaleW, Real.sqrt_sq hQs] using Real.sqrt_le_sqrt hsW
  have hQ_sqrt : scaleR μ s t ≤ Real.sqrt D * Real.sqrt w := by
    simpa only [scaleW, Real.sqrt_sq hQs, Real.sqrt_mul (show 0 ≤ D by linarith only [hD])] using
      Real.sqrt_le_sqrt hWs
  by_cases hsm : 2 * (v + 1) * scaleU μ s t ≤ u
  · obtain ⟨Z, _, hZ₁, hZtail, hZcost⟩ := hcost t ht s hs2 0 i
    let Bq (q : ℤ) := (translate (vtx 0 q)) ⁻¹' roughHitEvent μ t N s v
    let Bz : Set (Config 1) := {ω | v < Z ω}
    have hB0 : P (roughHitEvent μ t N s v) ≤ ENNReal.ofReal (Ch * Real.exp (-(ch * v ^ θh))) := by
      refine (measure_mono ?_).trans (hhits t ht N hN s hs1 hsN' v hv)
      rintro ω ⟨k, π, hπ, hval, z, hz, hzcol, hlarge⟩
      have hval' : (walkCost ω π : ℝ) - tangentLine μ t b (vtx N k) = Y 0 ω := by
        simpa only [reducedCost, show vtx 0 0 = (0 : Vertex 1) from rfl, sub_zero] using hval
      have hcol : (z.1 : ℝ) = s := by exact_mod_cast hzcol
      exact ⟨k, π, Or.inl ⟨hπ, hval'⟩, z, hz, hcol.ge,
        hcol.trans_le (le_min (by linarith only [hs1]) hsN'), hlarge⟩
    have hB (q : ℤ) : P (Bq q) ≤ ENNReal.ofReal (Ch * Real.exp (-(c * v ^ θ))) :=
      ((rough_measure_translate_preimage_le F P hP q _).trans hB0).trans
        (rough_exp_tail_mono (θ := θ) hc.le hCh.le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) le_rfl
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hv)
    have hBz : P Bz ≤ ENNReal.ofReal (Cz * Real.exp (-(c * v ^ θ))) :=
      (hZtail v hv).trans (rough_exp_tail_mono hc.le hCz.le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) le_rfl
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hv)
    have hsub := rough_window_measure_le F hU P hP μ hμ t κ hκ (hκb t ht) N s hs hsN i j hsW
      Z v u Cz Ck p₁ p hCz hCk hp₁₀ hpz hpk hv hZ₁ hsm hQs (hpower t ht s hs1).2 hZcost
    have hfin : Aw * v ^ p * scaleR μ s t ≤ K * v ^ p * Real.sqrt w := by
      calc
        _ ≤ Aw * v ^ p * (Real.sqrt D * Real.sqrt w) :=
          mul_le_mul_of_nonneg_left hQ_sqrt (mul_nonneg hAw hpv)
        _ = (Aw * Real.sqrt D) * v ^ p * Real.sqrt w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKw hpv) (Real.sqrt_nonneg
          _)
    have hU₁ := rough_measure_union_tail P _ _ Ch Ch _ hCh.le hCh.le (hB i) (hB j)
    have hU₂ := rough_measure_union_tail P _ _ (Ch + Ch) Cz _ (add_nonneg hCh.le hCh.le) hCz.le hU₁
      hBz
    refine ((measure_mono (fun _ hh => lt_of_le_of_lt hfin hh)).trans (hsub.trans hU₂)).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_nonneg _))
  · have hlim : Real.sqrt w ≤ Ad * v ^ p :=
      (hsqrt_Q.trans (rough_large_slope_scale μ s t u Cr ξ v hs1 hu hCr hξ hv hQs
        (hRup s hs1) (lt_of_not_ge hsm))).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv hpβ) hAd)
    have hw' : w ≤ Ad * v ^ p * Real.sqrt w := by
      calc
        w = Real.sqrt w * Real.sqrt w := by rw [Real.mul_self_sqrt (zero_le_one.trans hw)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hlim (Real.sqrt_nonneg _)
    have hv' : v ≤ v ^ p * Real.sqrt w :=
      hvs.trans (le_mul_of_one_le_right hpv hsqrt)
    have hth : Dd * (w + v) ≤ K * v ^ p * Real.sqrt w := by
      calc
        _ ≤ Dd * (Ad * v ^ p * Real.sqrt w + v ^ p * Real.sqrt w) :=
          mul_le_mul_of_nonneg_left (add_le_add hw' hv') hDd.le
        _ = (Dd * (Ad + 1)) * v ^ p * Real.sqrt w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hpv) (Real.sqrt_nonneg
          _)
    refine ((measure_mono (fun _ hh => lt_of_le_of_lt hth hh)).trans
      (hdetour t b κ hκ (hκb t ht) N hN₂ i j hij v hv)).trans ?_
    simpa only [Real.rpow_one] using
      rough_exp_tail_mono (θ := θ) (θ' := 1) hc.le hC.le ((min_le_right _ _).trans (min_le_left _
        _))
        ((le_max_left _ _).trans (le_max_right _ _)) ((min_le_right _ _).trans (min_le_left _ _)) hv

private theorem rough_integer_increment_of_inputs
    (h_profile_hits_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ s : ℝ, 1 ≤ s → s ≤ N → ∀ B : ℝ, 1 ≤ B →
        P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
            ((IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx
              N j) =
                (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
              (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
                ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
              (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))) ∧
            ∃ z ∈ π.support, s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
              B * scaleW μ s t < |lineOffset t 0 z|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))))
    (h_profile_flat_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ B : ℝ, 1 ≤ B →
        P {ω | B * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))))
    (h_profile_cost_window_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
        ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
          (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
          ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
            s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
            (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
              (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
            (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
              (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
              (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t))
    (h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
          (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
            c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
            profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
          (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
            profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_scaleR_envelopeB_rough_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T),
      ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
        c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
        envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ K c C θ p : ℝ, 0 < K ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧ 0 < p ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N → ∀ i j : ℤ, i ≠ j →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | K * v ^ p * Real.sqrt |(i : ℝ) - j| <
          |(regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal -
            (regFlat μ t (deriv (slopeCost μ) t) 0 N j ω).toReal|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) :=
  rough_integer_increment_of_inputs_core h_profile_hits_of_useful h_profile_flat_of_useful
    h_profile_cost_window_of_useful h_profileE_profileK_bounds_of_useful h_scaleR_growth
    h_scaleR_envelopeB_rough_of_useful h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ

/-- Root increments of the interpolated profile (pl:2565–2569). -/
theorem profile_root_increment_of_useful_of_inputs
    (h_profile_hits_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ s : ℝ, 1 ≤ s → s ≤ N → ∀ B : ℝ, 1 ≤ B →
        P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
            ((IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx
              N j) =
                (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
              (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
                ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
              (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))) ∧
            ∃ z ∈ π.support, s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
              B * scaleW μ s t < |lineOffset t 0 z|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))))
    (h_profile_flat_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ B : ℝ, 1 ≤ B →
        P {ω | B * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))))
    (h_profile_cost_window_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
        ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
          (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
          ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
            s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
            (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
              (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
            (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
              (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
              (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t))
    (h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
          (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
            c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
            profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
          (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
            profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_scaleR_envelopeB_rough_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T),
      ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
        c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
        envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ x y : ℝ, x ≠ y → ∀ v : ℝ, 1 ≤ v →
      P {ω | v * Real.sqrt |x - y| <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  obtain ⟨K, c, C, θ, p, hK, hc, hC, hθ, hp, htail⟩ :=
    rough_integer_increment_of_inputs h_profile_hits_of_useful h_profile_flat_of_useful
      h_profile_cost_window_of_useful h_profileE_profileK_bounds_of_useful
      h_scaleR_growth h_scaleR_envelopeB_rough_of_useful
      h_exists_abs_deriv_slopeCost_le_of_useful
      F hU P hP μ hμ
  obtain ⟨c', C', θ', hc', hC', hθ', hnorm⟩ :=
    rough_normalize_tail P (4 * K) c (3 * C) θ p (by positivity) hc (by positivity) hθ hp
  refine ⟨c', C', θ', hc', hC', hθ', fun t ht N hN x y _ => ?_⟩
  let X (i : ℤ) (ω : Config 1) := (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal
  exact hnorm (fun ω => |linInterp (fun i => X i ω) x - linInterp (fun i => X i ω) y|)
    (Real.sqrt |x - y|) (Real.sqrt_nonneg _) (fun v hv =>
      rough_interp_tail P X K c C θ p hK.le hC.le (htail t ht N hN) x y v hv)

/-- Hölder tail on the interval `[a, a + w]` (pl:2571–2576). -/
theorem profile_holder_of_useful_of_inputs
    (h_profile_hits_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ s : ℝ, 1 ≤ s → s ≤ N → ∀ B : ℝ, 1 ≤ B →
        P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
            ((IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx
              N j) =
                (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
              (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
                ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
              (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))) ∧
            ∃ z ∈ π.support, s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
              B * scaleW μ s t < |lineOffset t 0 z|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))))
    (h_profile_flat_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ B : ℝ, 1 ≤ B →
        P {ω | B * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))))
    (h_profile_cost_window_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
        ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
          (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
          ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
            s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
            (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
              (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
            (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
              (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
              (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t))
    (h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
          (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
            c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
            profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
          (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
            profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_scaleR_envelopeB_rough_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T),
      ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
        c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
        envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (α : ℝ) (hα : 0 < α) (hα' : α < 1 / 2) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ a w : ℝ, 0 < w → ∀ v : ℝ, 1 ≤ v →
      MeasurableSet {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ∧
      P {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  obtain ⟨c, C, θ, hc, hC, hθ, hroot⟩ :=
    profile_root_increment_of_useful_of_inputs h_profile_hits_of_useful h_profile_flat_of_useful
      h_profile_cost_window_of_useful h_profileE_profileK_bounds_of_useful
      h_scaleR_growth h_scaleR_envelopeB_rough_of_useful
      h_exists_abs_deriv_slopeCost_le_of_useful
      F hU P hP μ hμ
  obtain ⟨c', C', hc', hC', hchain⟩ := holder_tail_of_increment_tail c C θ α hc hC hθ hα hα'
  refine ⟨c', C', θ, hc', hC', hθ, fun t ht N hN a w hw => ?_⟩
  let f (i : ℤ) (ω : Config 1) := (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal
  let X (x : ℝ) (ω : Config 1) := linInterp (fun i => f i ω) x
  have hm (x : ℝ) : Measurable (X x) := by
    have h (i : ℤ) : Measurable (f i) := (regFlat_measurable μ t _ 0 N i).ereal_toReal
    unfold X linInterp
    exact (h _).add ((h _).sub (h _) |>.const_mul _)
  exact hchain P X (fun ω => continuous_linInterp (fun i => f i ω)) hm a w hw
    (fun x _ y _ hxy => hroot t ht N hN x y hxy)

end FPPCurvature
