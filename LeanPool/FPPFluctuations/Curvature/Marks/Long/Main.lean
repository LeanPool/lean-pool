/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Marks.Long.Attainment
import LeanPool.FPPFluctuations.Curvature.Marks.Long.Cylinder
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Wop
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tightness on the entire free-terminal strip, pl:4306–4324. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem long_layer_count {k : ℕ} (hk : 1 ≤ k) {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ' : ζ < 1 / 100) :
    k ≤ respLayers ζ k ∧
      2 * (respLayers ζ k : ℝ) * (k : ℝ) ^ 19 ≤ 4 * ((k : ℝ) ^ 20) ^ (1.01 : ℝ) := by
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hL : 0 < (k : ℝ) ^ 19 := by positivity
  have hn : 1 ≤ (k : ℝ) ^ 20 := one_le_pow₀ hkR
  constructor
  · have h : (k : ℝ) ≤ ((k : ℝ) ^ 20) ^ (1 + ζ) / (k : ℝ) ^ 19 := by
      rw [le_div_iff₀ hL, ← pow_succ' (k : ℝ) 19]
      exact (Real.rpow_one ((k : ℝ) ^ 20)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    have hr : (k : ℝ) ≤ (respLayers ζ k : ℝ) := h.trans (Nat.le_ceil _)
    exact_mod_cast hr
  · have hceil : (respLayers ζ k : ℝ) < ((k : ℝ) ^ 20) ^ (1 + ζ) / (k : ℝ) ^ 19 + 1 := by
      unfold respLayers
      exact Nat.ceil_lt_add_one (by positivity)
    have h := mul_lt_mul_of_pos_right hceil hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h
    have hu := Real.rpow_le_rpow_of_exponent_le hn (show 1 + ζ ≤ 1.01 by linarith)
    have hl := (pow_le_pow_right₀ hkR (by decide : 19 ≤ 20)).trans
      ((Real.rpow_one ((k : ℝ) ^ 20)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 : ℝ) ≤ 1.01)))
    linarith only [h, hu, hl]

private theorem long_eventually_scale_thresholds {heLong Cp Bp D H₀ : ℝ}
    (hExp : 0 < heLong) (hCp : 0 < Cp) :
    ∀ᶠ n : ℝ in atTop, max 48 H₀ ≤ n ^ heLong ∧
      Cp * Real.log n ^ Bp + 1 ≤ n ^ heLong ∧ 1 ≤ Real.log n ∧ D ^ 2 * 4 ≤ n := by
  have hasym : ∀ᶠ n : ℝ in atTop, max 48 H₀ ≤ n ^ heLong ∧
      Cp * Real.log n ^ Bp + 1 ≤ n ^ heLong ∧ 1 ≤ Real.log n ∧ D ^ 2 * 4 ≤ n := by
    filter_upwards [(tendsto_rpow_atTop hExp).eventually_ge_atTop (max 48 H₀),
      ends_eventually_log_rpow_le Bp hExp (show 0 < (2 * Cp)⁻¹ by positivity),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (D ^ 2 * 4)] with n hn hpoly hlog hlarge
    have hmul := mul_le_mul_of_nonneg_left hpoly hCp.le
    have hcoef : Cp * (2 * Cp)⁻¹ = 1 / 2 := by field_simp
    rw [← mul_assoc, hcoef] at hmul
    exact ⟨hn, by linarith only [hmul, (le_max_left 48 H₀).trans hn], hlog, hlarge⟩
  exact hasym

private theorem long_scale_comparisons {k m : ℕ} {heLong Γ e : ℝ} (hkm : k ≤ m)
    (hn : (1 : ℝ) ≤ (k : ℝ) ^ 20) (he : 0 ≤ e) (hExpΓ : heLong * Γ ≤ min e (1 / 20))
    (hlog : 1 ≤ Real.log ((k : ℝ) ^ 20)) :
    let n := (k : ℝ) ^ 20
    let H := n ^ heLong
    let v := n ^ (-e)
    H ^ Γ ≤ m ∧ 0 ≤ v ∧ v ≤ H ^ (-Γ) ∧ v ≤ Real.log n ^ (1 : ℝ) := by
  intro n H v
  have hn₀ := zero_lt_one.trans_le hn
  have hHm : H ^ Γ ≤ m := by
    rw [show H = n ^ heLong from rfl, ← Real.rpow_mul hn₀.le]
    refine (Real.rpow_le_rpow_of_exponent_le hn (hExpΓ.trans (min_le_right _ _))).trans ?_
    have heq : n ^ (1 / 20 : ℝ) = (k : ℝ) := by
      dsimp only [n]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
      norm_num
    rw [heq]
    exact_mod_cast hkm
  have hv : 0 ≤ v := Real.rpow_nonneg hn₀.le _
  have hvΓ : v ≤ H ^ (-Γ) := by
    rw [show H = n ^ heLong from rfl, ← Real.rpow_mul hn₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hn
    linarith only [hExpΓ.trans (min_le_left e (1 / 20)), mul_neg heLong Γ]
  have hvlog : v ≤ Real.log n ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr he)).trans hlog
  exact ⟨hHm, hv, hvΓ, hvlog⟩

private theorem long_width_bound {n N D Q : ℝ} (hn : 1 ≤ n) (hN₀ : 0 < N)
    (hQ : 0 ≤ Q) (hu : Q ≤ Real.sqrt N * D) (hNcap : N ≤ 4 * n ^ (1.01 : ℝ))
    (hnlarge : D ^ 2 * 4 ≤ n) : Q ^ 2 ≤ n ^ 3 := by
  have hn₀ := zero_lt_one.trans_le hn
  have hh := pow_le_pow_left₀ hQ hu 2
  rw [mul_pow, Real.sq_sqrt hN₀.le] at hh
  refine hh.trans ?_
  calc
    N * D ^ 2 ≤ (4 * n ^ (1.01 : ℝ)) * D ^ 2 :=
      mul_le_mul_of_nonneg_right hNcap (sq_nonneg _)
    _ = (D ^ 2 * 4) * n ^ (1.01 : ℝ) := by ring
    _ ≤ n * n ^ (1.01 : ℝ) := mul_le_mul_of_nonneg_right hnlarge (by positivity)
    _ ≤ n ^ 3 := by
      calc
        _ = n ^ (1 + (1.01 : ℝ)) := by rw [Real.rpow_add hn₀, Real.rpow_one]
        _ ≤ n ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
        _ = n ^ 3 := Real.rpow_ofNat _ _

private theorem long_cylinder_attains (P : Measure (Config 1)) (μ : PtNorm 1)
    {t' : ℝ} {L m : ℕ} {f : ℤ → EReal} (hL : 1 ≤ L) (hm₁ : 1 ≤ m)
    (hminimum : ∀ᵐ ω ∂P, ∃ a b : ℤ,
      ∃ π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L (m : ℤ) b),
        IsLayeredWalk L 0 m π ∧ f a ≠ ⊤ ∧
          pricedCost μ t' L 0 m f (fun _ => 0) ω π = layeredValue μ t' L 0 m f (fun _ => 0) ω)
    (hcv : ∀ ω, cylinderValue μ t' L m 0 0 ⊤ (fun a _ => f a) ω =
      layeredValue μ t' L 0 m f (fun _ => 0) ω) :
    let φ : ℤ → ℤ → EReal := fun a _ => f a
    ∀ᵐ ω ∂P, ∃ (a b : ℤ) (π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L (0 + m) b)),
      IsLayeredWalk L 0 (0 + m) π ∧ (∀ w ∈ π.support, w ∈ cylinderRegion μ t' L m 0 0 ⊤) ∧
        φ a b ≠ ⊤ ∧ φ a b + (↑(reducedCost μ t' (deriv (slopeCost μ) t') ω π) : EReal) =
          cylinderValue μ t' L m 0 0 ⊤ φ ω := by
  intro φ
  filter_upwards [hminimum] with ω hω
  have hω' : ∃ a b : ℤ,
      ∃ π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L (0 + m) b),
        IsLayeredWalk L 0 (0 + m) π ∧ f a ≠ ⊤ ∧
          pricedCost μ t' L 0 (0 + m) f (fun _ => 0) ω π =
            layeredValue μ t' L 0 m f (fun _ => 0) ω := by
    rw [zero_add]
    exact hω
  obtain ⟨a, b, π, hπ, ha, hc⟩ := hω'
  refine ⟨a, b, π, hπ, fun w hw => long_mem_cylinder μ t' hL hm₁ hπ hw, ha, ?_⟩
  rw [hcv]
  simpa only [pricedCost, add_zero] using hc

/-- The statement assumed as `h_cylinderTight_of_useful` in `long_tight_of_inputs`. -/
private abbrev CylinderTightOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ Γ C H₀ : ℝ, 0 < Γ ∧ 0 < C ∧ 0 < H₀ ∧ ∃ k₀ : ℕ, ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, k₀ ≤ k →
      ∀ m : ℕ, H ^ Γ ≤ (m : ℝ) → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ v : ℝ, 0 ≤ v → v ≤ H ^ (-Γ) → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (κ : ℤ) (h : ℝ) (D : EReal)
      (φ : ℤ → ℤ → EReal),
      (∀ y₀ y₁ : ℤ, φ y₀ y₁ ≠ ⊥) →
      (∀ᵐ ω ∂P, (∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤) →
        ∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤ ∧
          φ y₀ y₁ + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) =
            cylinderValue μ t (k ^ 19) m κ h D φ ω) →
      P {ω | ¬ CylinderTight μ t (k ^ 19) m κ h D φ H v ω} ≤ ENNReal.ofReal (C / H)

/-- The statement assumed as `h_whole_holdsWOP` in `long_tight_of_inputs`. -/
private abbrev WholeHoldsWOPInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0 (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight
                  ((q.val.1 ^ 19)) c π))|
              ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)}

/-- The statement assumed as `h_layeredProfile_attain_moments_of_useful` in
`long_tight_of_inputs`. -/
private abbrev LayeredProfileAttainMomentsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      (∀ y : ℤ, ∀ᵐ ω ∂P, ∃ w : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y =
          (layeredTime (k ^ 19) 0 m ω y w : EReal) +
            ((-(respTilt μ k t x * ((w : ℝ) - y)) : ℝ) : EReal) ∧
          layeredTime (k ^ 19) 0 m ω y w ≠ ⊤) ∧
      (∀ y : ℤ, Measurable (layeredProfile (k ^ 19) m (respTilt μ k t x) · y)) ∧
      (∀ y₀ : ℤ, P.map (fun ω (y : ℤ) =>
          (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y + y₀)).toReal) =
        P.map (fun ω (y : ℤ) => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
        Integrable (fun ω => |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r) P ∧
        ∫ ω, |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r ∂P ≤
          C * ((m : ℝ) * (k : ℝ) ^ 19) ^ r

/-- The statement assumed as `h_scaleR_growth` in `long_tight_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The conclusion of `long_tight_of_inputs`. -/
private abbrev LongTightOfInputsConclusion (P : Measure (Config 1)) (μ : PtNorm 1) : Prop :=
    ∀ e : ℝ, 0 < e → ∃ he : ℝ, 0 < he ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ t' : ℝ, |t'| ≤ 5 / 4 → deriv (slopeCost μ) t' = respTilt μ k t x →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ f : ℤ → EReal, (∀ y, f y ≠ ⊥) → (∃ y, f y = 0) → {y : ℤ | f y ≠ ⊤}.Finite →
      (∀ y, f y ≠ ⊤ → 0 ≤ f y ∧ |(y : ℝ)| ≤ scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') →
      P {ω | ¬ ∀ (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19)
      m b))
          (π' : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) m b')),
          IsLayeredWalk (k ^ 19) 0 m π → IsLayeredWalk (k ^ 19) 0 m π' →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
          => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π' ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
          => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          (∀ c : ℤ, ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) ≤ ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) →
            ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤
              ((m * k ^ 19 : ℕ) : ℝ) - ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) →
            |((walkCutHeight (k ^ 19) c π - walkCutHeight (k ^ 19) c π' : ℤ) : ℝ)| ≤
              ((k : ℝ) ^ 20) ^ (-he) * scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') ∧
          ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧
            ((m * k ^ 19 : ℕ) : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧
            (edgeMidpoint e).1 ≤ ((m * k ^ 19 : ℕ) : ℝ) / 3} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-he))

private theorem long_tight_of_inputs_core_part1 (μ : PtNorm (1 : ℕ)) (Γ : ℝ) (kc ka : ℕ)
    (aux1 : ℝ)
    (_hgrowth : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → aux1 * (s / r) ^
        (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ aux1
        * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) (D : ℝ)
    (_hunit : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → scaleR μ (1 : ℝ) t ≤ D) (e : ℝ) :
    let heLong : ℝ := min (1 / 40 : ℝ) (min e (1 / 20 : ℝ) / Γ)
    ∀ (ζ : ℝ) (Cp : ℝ) (Bp : ℝ) (kp : ℕ) (k : ℕ) (_hk : max (48 : ℕ) (max kc (max ka kp)) ≤ k)
      (t' : ℝ) (ht' : |t'| ≤ (5 / 4 : ℝ)) (m : ℕ) (_hm : respLayers ζ k ≤ m)
      (_hm' : m < (2 : ℕ) * respLayers ζ k) (f : ℤ → EReal)
      (_hf : ∀ (y : ℤ), f y ≠ ⊤ → (0 : EReal) ≤ f y ∧ |(↑y : ℝ)| ≤ scaleW μ (↑(m * k ^ (19 : ℕ)) :
          ℝ) t'),
    let n : ℝ := (↑k : ℝ) ^ (20 : ℕ)
    let L : ℕ := k ^ (19 : ℕ)
    let N : ℝ := (↑m : ℝ) * (↑L : ℝ)
    let H : ℝ := n ^ heLong
    let v : ℝ := n ^ (-e)
    let _A : ℝ := Cp * Real.log n ^ Bp
    let Q : ℝ := scaleR μ N t'
    let W : ℝ := scaleW μ N t'
    let φ : ℤ → ℤ → EReal := fun (a _x : ℤ) ↦ f a
    ∀ (_hk48 : (48 : ℕ) ≤ k) (hk₂ : (2 : ℕ) ≤ k) (_hkn : (1 : ℝ) ≤ (↑k : ℝ)) (_hn : (1 : ℝ) ≤ n)
      (_hL : (1 : ℕ) ≤ L) (_hml : k ≤ respLayers ζ k)
      (_hmu : (2 : ℝ) * (↑(respLayers ζ k) : ℝ) * (↑k : ℝ) ^ (19 : ℕ) ≤ (4 : ℝ) * ((↑k : ℝ) ^ (20 :
          ℕ)) ^ (1.01 : ℝ)) (_hkm : k ≤ m) (_hm48 : (48 : ℕ) ≤ m) (_hm₁ : (1 : ℕ) ≤ m)
      (_hN₁ : (1 : ℝ) ≤ N) (_hN₀ : (0 : ℝ) < N) (_hNcap : N ≤ (4 : ℝ) * n ^ (1.01 : ℝ))
      (_hA : Cp * Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bp + (1 : ℝ) ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ heLong)
      (_hnlarge : D ^ (2 : ℕ) * (4 : ℝ) ≤ (↑k : ℝ) ^ (20 : ℕ))
      (_hvlog : ((↑k : ℝ) ^ (20 : ℕ)) ^ (-e) ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ (1 : ℝ))
      (_hQ : (0 : ℝ) ≤ Q) (_hW : (0 : ℝ) < W) (_hWlarge : W ≤ n ^ (3 : ℕ))
      (_hcv : ∀ (ω : Config (1 : ℕ)), cylinderValue μ t' L m (0 : ℤ) (0 : ℝ) ⊤ φ ω = layeredValue
          μ t' L (0 : ℤ) (↑m : ℤ) f (fun (_x : ℤ) ↦ (0 : EReal)) ω),
    let q : { q : ℕ × ℝ // (2 : ℕ) ≤ q.1 ∧ |q.2| ≤ (5 / 4 : ℝ) } := Subtype.mk (k, t') (And.intro
        hk₂ ht')
    ∀ (Gw : Set (Config (1 : ℕ)))
      (_hGw : Gw ⊆ {ω : Config (1 : ℕ) | ∀ (a b : ℤ), (0 : ℤ) ≤ a → a < b → (↑b : ℝ) * (↑(↑q : ℕ ×
          ℝ).1 : ℝ) ^ (19 : ℕ) ≤ (2 : ℝ) * (↑(respLayers ζ (↑q : ℕ × ℝ).1) : ℝ) * (↑(↑q : ℕ × ℝ).1
          : ℝ) ^ (19 : ℕ) → ∀ (y : ℤ), |(↑y : ℝ)| ≤ ((↑(↑q : ℕ × ℝ).1 : ℝ) ^ (20 : ℕ)) ^ (3 : ℕ) →
          ∀ (s₀ : ℝ), (↑(↑q : ℕ × ℝ).1 : ℝ) ^ (19 : ℕ) ≤ s₀ → s₀ ≤ ((↑b : ℝ) - (↑a : ℝ)) * (↑(↑q :
          ℕ × ℝ).1 : ℝ) ^ (19 : ℕ) → ∀ (w : ℤ) (π : (latticeGraph (1 : ℕ)).Walk (cutSite ((↑q : ℕ
          × ℝ).1 ^ (19 : ℕ)) a y) (cutSite ((↑q : ℕ × ℝ).1 ^ (19 : ℕ)) b w)), IsLayeredWalk ((↑q :
          ℕ × ℝ).1 ^ (19 : ℕ)) a b π → (∀ (w' : ℤ) (π' : (latticeGraph (1 : ℕ)).Walk (cutSite ((↑q
          : ℕ × ℝ).1 ^ (19 : ℕ)) a y) (cutSite ((↑q : ℕ × ℝ).1 ^ (19 : ℕ)) b w')), IsLayeredWalk
          ((↑q : ℕ × ℝ).1 ^ (19 : ℕ)) a b π' → reducedCost μ (↑q : ℕ × ℝ).2 (deriv (slopeCost μ)
          (↑q : ℕ × ℝ).2) ω π ≤ reducedCost μ (↑q : ℕ × ℝ).2 (deriv (slopeCost μ) (↑q : ℕ × ℝ).2)
          ω π' + Real.log ((↑(↑q : ℕ × ℝ).1 : ℝ) ^ (20 : ℕ)) ^ (1 : ℝ) * scaleR μ s₀ (↑q : ℕ ×
          ℝ).2) → (∀ (i j : ℕ), i ≤ j → j ≤ π.length → ((π.getVert i).1 ∈ range fun (c : ℤ) ↦ c *
          (↑(↑q : ℕ × ℝ).1 : ℤ) ^ (19 : ℕ)) → ((π.getVert j).1 ∈ range fun (c : ℤ) ↦ c * (↑(↑q : ℕ
          × ℝ).1 : ℤ) ^ (19 : ℕ)) → s₀ ≤ (↑((π.getVert j).1 - (π.getVert i).1) : ℝ) → |lineOffset
          (↑q : ℕ × ℝ).2 (0 : ℝ) (π.getVert j - π.getVert i)| ≤ Cp * Real.log ((↑(↑q : ℕ × ℝ).1 :
          ℝ) ^ (20 : ℕ)) ^ Bp * scaleW μ (↑((π.getVert j).1 - (π.getVert i).1) : ℝ) (↑q : ℕ × ℝ).2
          ∧ |segmentReduced μ (↑q : ℕ × ℝ).2 ω π i j| ≤ Cp * Real.log ((↑(↑q : ℕ × ℝ).1 : ℝ) ^ (20
          : ℕ)) ^ Bp * scaleR μ (↑((π.getVert j).1 - (π.getVert i).1) : ℝ) (↑q : ℕ × ℝ).2) ∧ (s₀ =
          (↑(↑q : ℕ × ℝ).1 : ℝ) ^ (19 : ℕ) → ∀ (c : ℤ), a ≤ c → c < b → ∀ x ∈ π.support, c * (↑(↑q
          : ℕ × ℝ).1 : ℤ) ^ (19 : ℕ) ≤ x.1 → x.1 ≤ (c + (1 : ℤ)) * (↑(↑q : ℕ × ℝ).1 : ℤ) ^ (19 :
          ℕ) → |lineOffset (↑q : ℕ × ℝ).2 (0 : ℝ) (x - cutSite ((↑q : ℕ × ℝ).1 ^ (19 : ℕ)) c
          (walkCutHeight ((↑q : ℕ × ℝ).1 ^ (19 : ℕ)) c π))| ≤ Cp * Real.log ((↑(↑q : ℕ × ℝ).1 : ℝ)
          ^ (20 : ℕ)) ^ Bp * scaleW μ ((↑(↑q : ℕ × ℝ).1 : ℝ) ^ (19 : ℕ)) (↑q : ℕ × ℝ).2) ∧ ∀ x ∈
          π.support, |lineOffset (↑q : ℕ × ℝ).2 ((↑y : ℝ) - (↑q : ℕ × ℝ).2 * ((↑a : ℝ) * (↑(↑q : ℕ
          × ℝ).1 : ℝ) ^ (19 : ℕ))) x| ≤ Cp * Real.log ((↑(↑q : ℕ × ℝ).1 : ℝ) ^ (20 : ℕ)) ^ Bp *
          scaleW μ (((↑b : ℝ) - (↑a : ℝ)) * (↑(↑q : ℕ × ℝ).1 : ℝ) ^ (19 : ℕ)) (↑q : ℕ × ℝ).2})
      (Ga : Set (Config (1 : ℕ))),
    let Gc : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | CylinderTight μ t' L m (0 : ℤ) (0 : ℝ)
        ⊤ φ H v ω}
    ∀ (ω : Config (1 : ℕ)) (_hgood : ω ∉ (Gc ∩ Gw ∩ Ga)ᶜ) (_hmem : ω ∈ Gc ∩ Gw ∩ Ga)
      (_hww : ω ∈ Gw),
    let Test : (j a b : ℤ) → (latticeGraph (1 : ℕ)).Walk (cutSite L (0 : ℤ) a) (cutSite L j b) →
        Prop := fun (j a b : ℤ) (π : (latticeGraph (1 : ℕ)).Walk (cutSite L (0 : ℤ) a) (cutSite L
        j b)) ↦ IsLayeredWalk L (0 : ℤ) j π ∧ (∀ w ∈ π.support, w ∈ cylinderRegion μ t' L m (0 :
        ℤ) (0 : ℝ) ⊤) ∧ φ a b ≠ ⊤ ∧ φ a b ≠ ⊥ ∧ φ a b + (↑(reducedCost μ t' (deriv (slopeCost μ)
        t') ω π) : EReal) ≤ cylinderValue μ t' L m (0 : ℤ) (0 : ℝ) ⊤ φ ω + (↑(v * Q) : EReal) ∧ (∀
        w ∈ π.support, |lineOffset t' (0 : ℝ) w| ≤ H * W ∧ (↑|lineOffset t' (0 : ℝ) w| : EReal) ≤
        (⊤ - (↑H⁻¹ : EReal)) * (↑W : EReal)) ∧ reducedCost μ t' (deriv (slopeCost μ) t') ω π ≤ H *
        Q
    ∀ (_hcut : (0 : ℤ) + (↑m : ℤ) = (↑m : ℤ))
      (_hsupport : ∀ (a b : ℤ) (π : (latticeGraph (1 : ℕ)).Walk (cutSite L (0 : ℤ) a) (cutSite L
          (↑m : ℤ) b)), IsLayeredWalk L (0 : ℤ) (↑m : ℤ) π → ∀ w ∈ π.support, w ∈ cylinderRegion μ
          t' L m (0 : ℤ) (0 : ℝ) ⊤) (a : ℤ) (b : ℤ)
      (π : (latticeGraph (1 : ℕ)).Walk (cutSite L (0 : ℤ) a) (cutSite L (↑m : ℤ) b))
      (_hπ : IsLayeredWalk L (0 : ℤ) (↑m : ℤ) π)
      (_hc : pricedCost μ t' L (0 : ℤ) (↑m : ℤ) f (fun (_x : ℤ) ↦ (0 : EReal)) ω π ≤ layeredValue μ
          t' L (0 : ℤ) (↑m : ℤ) f (fun (_x : ℤ) ↦ (0 : EReal)) ω + (↑(v * Q) : EReal))
      (_hown : ∀ (w : ℤ) (q : (latticeGraph (1 : ℕ)).Walk (cutSite L (0 : ℤ) a) (cutSite L (↑m :
          ℤ) w)), IsLayeredWalk L (0 : ℤ) (↑m : ℤ) q → reducedCost μ t' (deriv (slopeCost μ) t') ω
          π ≤ reducedCost μ t' (deriv (slopeCost μ) t') ω q + v * Q) (_ha : f a ≠ ⊤)
      (_ha' : f a ≠ ⊥) (_hy : |(↑a : ℝ)| ≤ W) (_hNlower : (↑k : ℝ) ^ (19 : ℕ) ≤ N),
    Test (↑m : ℤ) a b π := by
  intro heLong ζ Cp Bp kp k hk t' ht' m hm hm' f hf n L N H v A Q W φ hk48 hk₂ hkn hn hL hml hmu
    hkm hm48 hm₁ hN₁ hN₀ hNcap hA hnlarge hvlog hQ hW hWlarge hcv q Gw hGw Ga Gc ω hgood hmem hww
      Test hcut hsupport a b π hπ hc hown ha ha' hy hNlower
  have hmaker := hGw hww
  have hwm := hmaker 0 m le_rfl (by exact_mod_cast (show 0 < m by omega)) (by
      change (m : ℝ) * (k : ℝ) ^ 19 ≤ 2 * (respLayers ζ k : ℝ) * (k : ℝ) ^ 19
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm'.le) (by positivity))
    a (hy.trans hWlarge) N hNlower (by
      simp only [q, Int.cast_zero, Int.cast_natCast, sub_zero, Nat.cast_pow, N, L, le_refl])
    b π hπ (fun w ρ hρ => (hown w ρ hρ).trans (by
      simpa only [q, n, Nat.cast_pow] using
        add_le_add_right (mul_le_mul_of_nonneg_right hvlog hQ)
          (reducedCost μ t' (deriv (slopeCost μ) t') ω ρ)))
  have hcost : |reducedCost μ t' (deriv (slopeCost μ) t') ω π| ≤ A * Q := by
    have hstart : (π.getVert 0).1 ∈ Set.range (fun c : ℤ => c * ((k : ℤ) ^ 19)) :=
      ⟨0, by rw [π.getVert_zero]; simp only [cutSite, vtx, zero_mul]⟩
    have hend : (π.getVert π.length).1 ∈ Set.range (fun c : ℤ => c * ((k : ℤ) ^ 19)) :=
      ⟨m, by rw [π.getVert_length]; simp only [cutSite, vtx, L, Nat.cast_pow]⟩
    have hdis : ((π.getVert π.length).1 - (π.getVert 0).1 : ℤ) = (m : ℤ) * L := by
      rw [π.getVert_length, π.getVert_zero]
      simp only [cutSite, vtx, zero_mul, sub_zero]
    have h := (hwm.1 0 π.length (Nat.zero_le _) le_rfl hstart hend
      (by rw [hdis]; push_cast; rfl)).2
    rw [long_segmentReduced_full, hdis] at h
    simpa only [q, A, Q, N, Int.cast_mul, Int.cast_natCast] using h
  have hA' : A + 1 ≤ H := hA
  refine ⟨hπ, hsupport a b π hπ, ha, ha', ?_, ?_, ?_⟩
  · rw [hcv]
    simpa only [pricedCost, add_zero, Q, N] using hc
  · intro w hw
    have hvisit : |lineOffset t' (a : ℝ) w| ≤ A * W := by
      simpa only [q, n, Int.cast_zero, Int.cast_natCast, zero_mul, mul_zero, sub_zero, A, W, N, L,
      Nat.cast_pow] using hwm.2.2 w hw
    have hsum : lineOffset t' 0 w = lineOffset t' (a : ℝ) w + a := by
      unfold lineOffset
      ring
    refine ⟨?_, ?_⟩
    · rw [hsum]
      calc
        _ ≤ |lineOffset t' (a : ℝ) w| + |(a : ℝ)| := abs_add_le _ _
        _ ≤ A * W + W := add_le_add hvisit hy
        _ ≤ H * W := by rw [← add_one_mul]; exact mul_le_mul_of_nonneg_right hA' hW.le
    · rw [EReal.top_sub (EReal.coe_ne_top _), EReal.top_mul_coe_of_pos hW]
      exact le_top
  · exact (le_abs_self _).trans (hcost.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hA']) hQ))

/-- The proof of `long_tight_of_inputs`, stated with names for its long hypotheses and its
conclusion. -/
private theorem long_tight_of_inputs_core (h_cylinderTight_of_useful : CylinderTightOfUsefulInput)
    (h_whole_holdsWOP : WholeHoldsWOPInput)
    (h_layeredProfile_attain_moments_of_useful : LayeredProfileAttainMomentsOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    LongTightOfInputsConclusion P μ := by
  unfold LongTightOfInputsConclusion
  obtain ⟨Γ, Cc, H₀, hΓ, hCc, _hH₀, kc, hcylinder⟩ := h_cylinderTight_of_useful F hU P hP μ hμ
  obtain ⟨ka, hprofile⟩ := h_layeredProfile_attain_moments_of_useful F hU P hP μ hμ
  obtain ⟨_, _, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨D, _hD, hunit⟩ := profileCost_scaleR_one_upper μ
  intro e he
  let heLong : ℝ := min (1 / 40) (min e (1 / 20) / Γ)
  have hExp : 0 < heLong := lt_min (by norm_num) (div_pos (lt_min he (by norm_num)) hΓ)
  refine ⟨heLong, hExp, ?_⟩
  have hExpΓ : heLong * Γ ≤ min e (1 / 20) :=
    (le_div_iff₀ hΓ).mp (min_le_right _ _)
  intro ζ hζ hζ'
  obtain ⟨Cp, Bp, hCp, _hBp, hwhole⟩ := h_whole_holdsWOP F hU P hP μ hμ 1 one_pos ζ hζ hζ'
  obtain ⟨Cw, hCw, hwop⟩ := ends_measurableWitness_of_holdsWOP hwhole heLong hExp
  have hasym := long_eventually_scale_thresholds (H₀ := H₀) (D := D) (Bp := Bp) hExp hCp
  obtain ⟨kp, hp⟩ := ends_eventually_pow_nat (p := 20) (by decide) hasym
  refine ⟨Cc + Cw, add_pos hCc hCw, max 48 (max kc (max ka kp)), ?_⟩
  intro k hk t ht x hx t' ht' htq m hm hm' f hbot hzero hfinite hf
  let n : ℝ := (k : ℝ) ^ 20
  let L : ℕ := k ^ 19
  let N : ℝ := (m : ℝ) * L
  let H : ℝ := n ^ heLong
  let v : ℝ := n ^ (-e)
  let A : ℝ := Cp * Real.log n ^ Bp
  let Q : ℝ := scaleR μ N t'
  let W : ℝ := scaleW μ N t'
  let φ : ℤ → ℤ → EReal := fun a _ => f a
  have hk48 : 48 ≤ k := by omega
  have hk₂ : 2 ≤ k := by omega
  have hkn : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hn : 1 ≤ n := one_le_pow₀ hkn
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hL : 1 ≤ L := one_le_pow₀ (show 1 ≤ k by omega)
  have ⟨hml, hmu⟩ := long_layer_count (show 1 ≤ k by omega) hζ.le hζ'
  have hkm := hml.trans hm
  have hm48 : 48 ≤ m := hk48.trans hkm
  have hm₁ : 1 ≤ m := by omega
  have hN₁ : 1 ≤ N := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm₁) (by exact_mod_cast hL)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN₁
  have hNcap : N ≤ 4 * n ^ (1.01 : ℝ) := by
    have hmR : (m : ℝ) ≤ 2 * (respLayers ζ k : ℝ) := by exact_mod_cast hm'.le
    exact (mul_le_mul_of_nonneg_right hmR (Nat.cast_nonneg L)).trans (by simpa only [L, n,
    Nat.cast_pow] using hmu)
  have ⟨hH, hA, hlog, hnlarge⟩ := hp k (by omega)
  have hH48 : 48 ≤ H := (le_max_left _ _).trans hH
  obtain ⟨hHm, hv, hvΓ, hvlog⟩ := long_scale_comparisons hkm hn he.le hExpΓ hlog
  have hQ : 0 ≤ Q := Real.sSup_nonneg fun _ hr => hr.1.le
  have hW : 0 < W := scaleW_pos μ hN₀ t'
  have hWlarge : W ≤ n ^ 3 := by
    have hh := (hgrowth t' ht' 1 N le_rfl hN₁).2.1
    rw [div_one] at hh
    exact long_width_bound hn hN₀ hQ
      (hh.trans (mul_le_mul_of_nonneg_left (hunit t' ht') (Real.sqrt_nonneg _))) hNcap hnlarge
  have hprof := (hprofile k (by omega) t ht x hx m hm₁).1
  rw [← htq] at hprof
  have hminimum : ∀ᵐ ω ∂P, ∃ a b : ℤ,
      ∃ π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L (m : ℤ) b),
        IsLayeredWalk L 0 m π ∧ f a ≠ ⊤ ∧
          pricedCost μ t' L 0 m f (fun _ => 0) ω π = layeredValue μ t' L 0 m f (fun _ => 0) ω := by
    filter_upwards [long_ae_finite_paths F hU P hP, ae_all_iff.mpr hprof] with ω hpaths hprofω
    exact long_priced_minimum μ t' L m f ω hzero hfinite hpaths hprofω
  have hcv (ω : Config 1) :
      cylinderValue μ t' L m 0 0 ⊤ φ ω = layeredValue μ t' L 0 m f (fun _ => 0) ω := by
    simpa only [zero_add] using long_cylinderValue_eq μ t' hL hm₁ 0 f ω
  have hcyl_attain := long_cylinder_attains P μ hL hm₁ hminimum hcv
  have hct := hcylinder H ((le_max_right _ _).trans hH) k (by omega) m hHm
    (by simpa only [Nat.cast_mul, Nat.cast_pow, N, L, n] using hNcap) v hv hvΓ t' ht' 0 0 ⊤ φ
    (fun a _ => hbot a) (hcyl_attain.mono fun _ h _ => h)
  let q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} := ⟨(k, t'), hk₂, ht'⟩
  obtain ⟨Gw, hGw_ms, hGw_tail, hGw⟩ := hwop q
  obtain ⟨Ga, hGa_ms, hGa_tail, hGa⟩ := ends_measurableWitness_of_ae hminimum
  let Gc : Set (Config 1) := {ω | CylinderTight μ t' L m 0 0 ⊤ φ H v ω}
  have hhInv : H⁻¹ = n ^ (-heLong) := (Real.rpow_neg hn₀.le heLong).symm
  have hbad : P Gcᶜ ≤ ENNReal.ofReal (Cc * n ^ (-heLong)) := by
    rw [← hhInv, ← div_eq_mul_inv]
    exact hct
  have hwbad : P Gwᶜ ≤ ENNReal.ofReal (Cw * n ^ (-heLong)) := by
    simpa only [q, n, Nat.cast_pow] using hGw_tail
  have hGc_ms : MeasurableSet Gc := measurableSet_cylinderTight μ t' L m 0 0 ⊤ φ H v
  obtain ⟨hGwGc_ms, hGwGc⟩ := ends_measurableWitness_inter (by positivity) (by positivity)
    hGc_ms hGw_ms hbad hwbad
  have hnull : P Gaᶜ ≤ ENNReal.ofReal 0 := by rw [hGa_tail, ENNReal.ofReal_zero]
  obtain ⟨_, hcombined⟩ := ends_measurableWitness_inter (by positivity) le_rfl
    hGwGc_ms hGa_ms hGwGc hnull
  refine calc
    _ ≤ P ((Gc ∩ Gw) ∩ Ga)ᶜ := measure_mono ?_
    _ ≤ _ := by simpa only [add_zero, ← add_mul] using hcombined
  intro ω hω
  by_contra hgood
  have hmem : ω ∈ (Gc ∩ Gw) ∩ Ga := by simpa only [Set.mem_compl_iff, not_not] using hgood
  have hcyl := hmem.1.1
  have hww := hmem.1.2
  have haa := hmem.2
  obtain ⟨a₀, b₀, π₀, _, hf₀, hv₀⟩ := hGa ω haa
  have hvfin : layeredValue μ t' L 0 m f (fun _ => 0) ω ≠ ⊤ ∧
      layeredValue μ t' L 0 m f (fun _ => 0) ω ≠ ⊥ := by
    rw [← hv₀, pricedCost, add_zero, ← EReal.coe_toReal hf₀ (hbot a₀), ← EReal.coe_add]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  let Test (j : ℤ) (a b : ℤ) (π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L j b)) : Prop :=
    IsLayeredWalk L 0 j π ∧ (∀ w ∈ π.support, w ∈ cylinderRegion μ t' L m 0 0 ⊤) ∧
      φ a b ≠ ⊤ ∧ φ a b ≠ ⊥ ∧
      φ a b + (↑(reducedCost μ t' (deriv (slopeCost μ) t') ω π) : EReal) ≤
        cylinderValue μ t' L m 0 0 ⊤ φ ω + ((v * Q : ℝ) : EReal) ∧
      (∀ w ∈ π.support, |lineOffset t' 0 w| ≤ H * W ∧
        ((|lineOffset t' 0 w| : ℝ) : EReal) ≤ (⊤ - ((H⁻¹ : ℝ) : EReal)) * (W : EReal)) ∧
      reducedCost μ t' (deriv (slopeCost μ) t') ω π ≤ H * Q
  have hcut : (0 : ℤ) + (m : ℤ) = m := zero_add _
  have hsupport : ∀ a b : ℤ,
      ∀ π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L m b), IsLayeredWalk L 0 m π →
        ∀ w ∈ π.support, w ∈ cylinderRegion μ t' L m 0 0 ⊤ := by
    rw [← hcut]
    exact fun _ _ _ hp _ hw => long_mem_cylinder μ t' hL hm₁ hp hw
  have hcyl' : ∀ (a b a' b' : ℤ)
      (π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L m b))
      (π' : (latticeGraph 1).Walk (cutSite L 0 a') (cutSite L m b')),
      Test m a b π → Test m a' b' π' →
      (∀ c : ℤ, N / H ≤ ((c * L : ℤ) : ℝ) → ((c * L : ℤ) : ℝ) ≤ N - N / H →
        |((walkCutHeight L c π - walkCutHeight L c π' : ℤ) : ℝ)| ≤ W / H) ∧
      ∀ j₀ j₁ : ℤ, N / H ≤ ((j₀ * L : ℤ) : ℝ) → ((j₁ * L : ℤ) : ℝ) ≤ N - N / H →
        N / H ≤ (((j₁ - j₀) * L : ℤ) : ℝ) →
        ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧ j₀ ≤ layerOf L e ∧ layerOf L e < j₁ := by
    rw [← hcut]
    have hc : CylinderTight μ t' L m 0 0 ⊤ φ H v ω := hcyl
    intro a b a' b' π π' hp hp'
    simpa only [zero_mul, Int.cast_zero, zero_add] using hc a b a' b' π π' hp hp'
  have htest (a b : ℤ) (π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L m b))
      (hπ : IsLayeredWalk L 0 m π) (hc : pricedCost μ t' L 0 m f (fun _ => 0) ω π ≤
        layeredValue μ t' L 0 m f (fun _ => 0) ω + ((v * Q : ℝ) : EReal)) :
      Test m a b π := by
    obtain ⟨⟨ha, ha'⟩, hown⟩ := long_near_minimum_fixed_start μ t' L m f ω π hπ (v * Q) hvfin hc
    have hy : |(a : ℝ)| ≤ W := by simpa only [W, N, L, Nat.cast_mul] using (hf a ha).2
    have hNlower : (k : ℝ) ^ 19 ≤ N := by
      change _ ≤ (m : ℝ) * (L : ℝ)
      rw [show (k : ℝ) ^ 19 = (L : ℝ) by simp only [L, Nat.cast_pow]]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hm₁)
    exact long_tight_of_inputs_core_part1 μ Γ kc ka _ hgrowth D hunit e ζ Cp Bp kp k hk t' ht' m
      hm hm' f hf hk48 hk₂ hkn hn hL hml hmu hkm hm48 hm₁ hN₁ hN₀ hNcap hA hnlarge hvlog hQ hW
      hWlarge hcv Gw hGw Ga ω hgood hmem hww hcut hsupport a b π hπ hc hown ha ha' hy hNlower
  obtain ⟨j₀, j₁, hj₀, hj₁, hjlen, hjmid⟩ := long_cylinder_interior hL hm48 hH48
  apply hω
  intro a b a' b' π π' hπ hπ' hp hp'
  have hpair := hcyl' a b a' b' π π'
    (htest a b π hπ (by simpa only [v, n, Q, N, L, Nat.cast_mul, Nat.cast_pow] using hp))
    (htest a' b' π' hπ' (by simpa only [v, n, Q, N, L, Nat.cast_mul, Nat.cast_pow] using hp'))
  constructor
  · intro c hc₀ hc₁
    have hc₀' : N / H ≤ ((c * L : ℤ) : ℝ) := by
      simpa only [div_eq_mul_inv, hhInv, N, L, n, Nat.cast_mul, Nat.cast_pow] using hc₀
    have hc₁' : ((c * L : ℤ) : ℝ) ≤ N - N / H := by
      simpa only [div_eq_mul_inv, hhInv, N, L, n, Nat.cast_mul, Nat.cast_pow] using hc₁
    have hd := hpair.1 c hc₀' hc₁'
    rw [div_eq_mul_inv, hhInv, mul_comm W] at hd
    simpa only [W, N, L, n, Nat.cast_mul, Nat.cast_pow] using hd
  · obtain ⟨edge, h₁, h₂, h₃, h₄⟩ := hpair.2 j₀ j₁ hj₀ hj₁ hjlen
    have hmid := hjmid edge (long_common_edge_ordinary hπ h₁) h₃ h₄
    exact ⟨edge, h₁, h₂, by simpa only [L, Nat.cast_mul, Nat.cast_pow] using hmid.1,
      by simpa only [L, Nat.cast_mul, Nat.cast_pow] using hmid.2⟩

/-- Tightness of near-minimal crossings with a tilted free terminal (m:long). The exponent is
chosen before the strip-length parameter and before the prices. -/
theorem long_tight_of_inputs
    (h_cylinderTight_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ Γ C H₀ : ℝ, 0 < Γ ∧ 0 < C ∧ 0 < H₀ ∧ ∃ k₀ : ℕ, ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, k₀ ≤ k →
      ∀ m : ℕ, H ^ Γ ≤ (m : ℝ) → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ v : ℝ, 0 ≤ v → v ≤ H ^ (-Γ) → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (κ : ℤ) (h : ℝ) (D : EReal)
      (φ : ℤ → ℤ → EReal),
      (∀ y₀ y₁ : ℤ, φ y₀ y₁ ≠ ⊥) →
      (∀ᵐ ω ∂P, (∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤) →
        ∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤ ∧
          φ y₀ y₁ + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) =
            cylinderValue μ t (k ^ 19) m κ h D φ ω) →
      P {ω | ¬ CylinderTight μ t (k ^ 19) m κ h D φ H v ω} ≤ ENNReal.ofReal (C / H))
    (h_whole_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0 (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight
                  ((q.val.1 ^ 19)) c π))|
              ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)})
    (h_layeredProfile_attain_moments_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      (∀ y : ℤ, ∀ᵐ ω ∂P, ∃ w : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y =
          (layeredTime (k ^ 19) 0 m ω y w : EReal) +
            ((-(respTilt μ k t x * ((w : ℝ) - y)) : ℝ) : EReal) ∧
          layeredTime (k ^ 19) 0 m ω y w ≠ ⊤) ∧
      (∀ y : ℤ, Measurable (layeredProfile (k ^ 19) m (respTilt μ k t x) · y)) ∧
      (∀ y₀ : ℤ, P.map (fun ω (y : ℤ) =>
          (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y + y₀)).toReal) =
        P.map (fun ω (y : ℤ) => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
        Integrable (fun ω => |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r) P ∧
        ∫ ω, |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r ∂P ≤
          C * ((m : ℝ) * (k : ℝ) ^ 19) ^ r)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ e : ℝ, 0 < e → ∃ he : ℝ, 0 < he ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ t' : ℝ, |t'| ≤ 5 / 4 → deriv (slopeCost μ) t' = respTilt μ k t x →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ f : ℤ → EReal, (∀ y, f y ≠ ⊥) → (∃ y, f y = 0) → {y : ℤ | f y ≠ ⊤}.Finite →
      (∀ y, f y ≠ ⊤ → 0 ≤ f y ∧ |(y : ℝ)| ≤ scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') →
      P {ω | ¬ ∀ (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19)
      m b))
          (π' : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) m b')),
          IsLayeredWalk (k ^ 19) 0 m π → IsLayeredWalk (k ^ 19) 0 m π' →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
          => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π' ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
          => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          (∀ c : ℤ, ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) ≤ ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) →
            ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤
              ((m * k ^ 19 : ℕ) : ℝ) - ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) →
            |((walkCutHeight (k ^ 19) c π - walkCutHeight (k ^ 19) c π' : ℤ) : ℝ)| ≤
              ((k : ℝ) ^ 20) ^ (-he) * scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') ∧
          ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧
            ((m * k ^ 19 : ℕ) : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧
            (edgeMidpoint e).1 ≤ ((m * k ^ 19 : ℕ) : ℝ) / 3} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-he)) :=
  long_tight_of_inputs_core h_cylinderTight_of_useful h_whole_holdsWOP
    h_layeredProfile_attain_moments_of_useful h_scaleR_growth F hU P hP μ hμ

end FPPCurvature
