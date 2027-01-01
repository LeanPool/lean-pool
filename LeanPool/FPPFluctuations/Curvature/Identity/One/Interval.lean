/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.One.Price
import LeanPool.FPPFluctuations.Curvature.Identity.One.PriceWindow
import LeanPool.FPPFluctuations.Curvature.Identity.One.Linear
import LeanPool.FPPFluctuations.Curvature.Identity.One.Profile

/-! The first passing level for the three tests of an interval (pl:3571–3590). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem one_intervalZ_tail_of_integer (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ) (c u ε Cε M : ℝ) (hM : 0 ≤ M)
    (htail : ∀ z : ℕ, 1 ≤ z →
      P {ω | ¬ IntervalTests μ t h L a b c u ε Cε z ω} ≤ ENNReal.ofReal (M * Real.exp (-(z : ℝ)))) :
    ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h L a b c u ε Cε ω} ≤
      ENNReal.ofReal (((M + 1) * Real.exp 1) * Real.exp (-1 * s ^ (1 : ℝ))) := by
  intro s hs
  rw [Real.rpow_one, neg_one_mul, mul_assoc, ← Real.exp_add]
  by_cases hs' : 1 ≤ s
  · let z := ⌊s⌋₊
    have hz : 1 ≤ z := Nat.le_floor (by simpa only [Nat.cast_one] using hs')
    have hzs : (z : ℝ) ≤ s := Nat.floor_le hs
    have hsz : s < z + 1 := Nat.lt_floor_add_one _
    refine (measure_mono (t := {ω | ¬ IntervalTests μ t h L a b c u ε Cε z ω}) ?_).trans
      ((htail z hz).trans (ENNReal.ofReal_le_ofReal (mul_le_mul (by linarith) ?_ (by positivity)
        (by linarith))))
    · intro ω hω htest
      change ENNReal.ofReal s < intervalZ μ t h L a b c u ε Cε ω at hω
      apply hω.not_ge
      refine (one_intervalZ_le_of_tests μ t h L a b c u ε Cε hz htest).trans ?_
      rw [← ENNReal.ofReal_natCast z]
      exact ENNReal.ofReal_le_ofReal hzs
    · exact Real.exp_le_exp.mpr (by linarith only [hsz])
  · refine (measure_mono (t := Set.univ) (subset_univ _)).trans ?_
    rw [measure_univ, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hM])
      (Real.one_le_exp_iff.mpr (by linarith only [lt_of_not_ge hs']))

private theorem one_cut_offsets (L : ℕ) (i j y w : ℤ) (t : ℝ) :
    (( (cutSite L j w).1 - (cutSite L i y).1 : ℤ) : ℝ) = ((j - i : ℤ) : ℝ) * L ∧
    lineOffset t 0 (cutSite L j w - cutSite L i y) = ((w - y : ℤ) : ℝ) - t * (((j - i : ℤ) : ℝ) *
      L) := by
  simp only [cutSite, vtx, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast, sub_zero, sub_mul, and_self]

private theorem one_error_sum {D₁ D₂ p₁ p₂ b C : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD : D₁ + D₂ ≤ C) (h₁ : p₁ ≤ C) (h₂ : p₂ ≤ C) (hb : 1 ≤ b) :
    D₁ * b ^ p₁ + D₂ * b ^ p₂ ≤ C * b ^ C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg (zero_le_one.trans hb) _))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb h₁) hD₁)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb h₂) hD₂)

private theorem one_measure_union_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X E₁ E₂ E₃ : Set Ω} {M₁ M₂ M₃ z : ℝ}
    (h₁ : P E₁ ≤ ENNReal.ofReal (M₁ * Real.exp (-z)))
    (h₂ : P E₂ ≤ ENNReal.ofReal (M₂ * Real.exp (-z)))
    (h₃ : P E₃ ≤ ENNReal.ofReal (M₃ * Real.exp (-z)))
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hSub : X ⊆ E₁ ∪ E₂ ∪ E₃) :
    P X ≤ ENNReal.ofReal ((M₁ + M₂ + M₃) * Real.exp (-z)) := by
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans ((add_le_add (add_le_add h₁ h₂) h₃).trans
      ?_)))
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The statement assumed as `h_layeredTime_sub_passageTime_le_of_useful` in
`intervalZ_tail_of_inputs`. -/
private abbrev LayeredTimeSubPassageTimeLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A : ℝ) (_hA : 1 ≤ A),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ i j : ℤ, i < j →
        ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤ A * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        ∀ y w : ℤ, |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) →
          (∀ ω, layeredTime (k ^ 19) i j ω y w < ⊤) ∧
          (∀ ω, ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) ≤
            layeredTime (k ^ 19) i j ω y w) ∧
          P {ω | ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) +
                ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)) <
              layeredTime (k ^ 19) i j ω y w} ≤
            ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20) ^ θ)))

/-- The statement assumed as `h_scaleR_growth` in `intervalZ_tail_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_allwalk_reducedCost_lower_of_useful` in
`intervalZ_tail_of_inputs`. -/
private abbrev AllwalkReducedCostLowerOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v)))

/-- The statement assumed as `h_profile_cost_window_of_useful` in `intervalZ_tail_of_inputs`. -/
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

/-- The conclusion of `intervalZ_tail_of_inputs`. -/
private abbrev IntervalZTailOfInputsConclusion (P : Measure (Config 1)) (μ : PtNorm 1) : Prop :=
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
          ∀ h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε
            ω} ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))

private theorem intervalZ_tail_of_inputs_core_hPrice (P : Measure (Config (1 : ℕ)))
    (μ : PtNorm (1 : ℕ)) (u Cp cp p : ℝ) (kp : ℕ)
    (hprice : ∀ (k : ℕ), kp ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (i j : ℤ), i < j → (↑(j - i) :
        ℝ) * (↑k : ℝ) ^ (19 : ℕ) ≤ (16 : ℝ) * ((4 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (101 / 100 : ℝ))
        → ∀ (y w : ℤ), |(↑(w - y) : ℝ) - t * ((↑(j - i) : ℝ) * (↑k : ℝ) ^ (19 : ℕ))| ≤ (↑(j - i) :
        ℝ) * (↑k : ℝ) ^ (19 : ℕ) / (4 : ℝ) → ∀ (v : ℝ), (1 : ℝ) ≤ v → (P : Set (Config (1 : ℕ)) →
        ℝ≥0∞) {ω : Config (1 : ℕ) | ENNReal.ofReal ((↑(passageTime ω (cutSite (k ^ (19 : ℕ)) i y)
        (cutSite (k ^ (19 : ℕ)) j w)) : ℝ) + v * scaleR μ ((↑(j - i) : ℝ) * (↑k : ℝ) ^ (19 : ℕ))
        t) < layeredTime (k ^ (19 : ℕ)) i j ω y w} ≤ ENNReal.ofReal (Cp * Real.exp (-(cp * ((↑k :
        ℝ) ^ (20 : ℕ) + v) ^ p)))) (kw : ℕ) :
    let us : ℝ := min u (1 / 4 : ℝ)
    ∀ (k : ℕ) (_hk : max (2 : ℕ) (max kp kw) ≤ k) (t : ℝ) (_ht : |t| ≤ (5 / 4 : ℝ)) (a : ℤ) (b : ℤ)
      (_hSize : ((↑b : ℝ) - (↑a : ℝ)) * (↑k : ℝ) ^ (19 : ℕ) ≤ (2 : ℝ) * ((4 : ℝ) * ((↑k : ℝ) ^ (20
          : ℕ)) ^ (101 / 100 : ℝ))),
    let _L : ℕ := k ^ (19 : ℕ)
    ∀ (_hk₂ : (2 : ℕ) ≤ k),
    ∀ (i j : ℤ), a ≤ i → i < j → j ≤ b → ∀ (y w : ℤ), |lineOffset t (0 : ℝ) (cutSite (k ^ (19 :
        ℕ)) j w - cutSite (k ^ (19 : ℕ)) i y)| ≤ us * (((↑j : ℝ) - (↑i : ℝ)) * (↑k : ℝ) ^ (19 :
        ℕ)) → ∀ (v : ℝ), (1 : ℝ) ≤ v → (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) |
        ENNReal.ofReal ((↑(passageTime ω (cutSite (k ^ (19 : ℕ)) i y) (cutSite (k ^ (19 : ℕ)) j
        w)) : ℝ) + v * scaleR μ (((↑j : ℝ) - (↑i : ℝ)) * (↑k : ℝ) ^ (19 : ℕ)) t) < layeredTime (k
        ^ (19 : ℕ)) i j ω y w} ≤ ENNReal.ofReal (Cp * Real.exp (-(cp * ((↑k : ℝ) ^ (20 : ℕ) + v) ^
        p))) := by
  intro us k hk t ht a b hSize L hk₂ i j hi hij hj y w hw v hv
  have hdiff : 0 ≤ ((j : ℝ) - i) * (k : ℝ) ^ 19 :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij.le)) (by positivity)
  have hOff := (one_cut_offsets L i j y w t).2
  dsimp [L] at hOff
  rw [Nat.cast_pow, Int.cast_sub] at hOff
  rw [hOff] at hw
  have hspan : ((j : ℝ) - i) * (k : ℝ) ^ 19 ≤
      16 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right
      (show (j : ℝ) - i ≤ (b : ℝ) - a by exact_mod_cast (show j - i ≤ b - a by omega))
      (show 0 ≤ (k : ℝ) ^ 19 by positivity)
    have hn : 0 ≤ ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by positivity
    exact hh.trans (hSize.trans (by linarith only [hn]))
  simpa only [Int.cast_sub] using hprice k
    ((le_max_left kp kw).trans ((le_max_right 2 _).trans hk)) t ht i j hij
    (by simpa only [Int.cast_sub] using hspan) y w
    (by
      have hcap := hw.trans (mul_le_mul_of_nonneg_right (min_le_right u (1 / 4)) hdiff)
      simp only [Int.cast_sub] at hcap ⊢
      linarith only [hcap])
    v hv

/-- The proof of `intervalZ_tail_of_inputs`, stated with names for its long hypotheses and its
conclusion. -/
private theorem intervalZ_tail_of_inputs_core
    (h_layeredTime_sub_passageTime_le_of_useful : LayeredTimeSubPassageTimeLeOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput)
    (h_allwalk_reducedCost_lower_of_useful : AllwalkReducedCostLowerOfUsefulInput)
    (h_profile_cost_window_of_useful : ProfileCostWindowOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    IntervalZTailOfInputsConclusion P μ := by
  unfold IntervalZTailOfInputsConclusion
  obtain ⟨cl, Cl, hcl, hCl, hamp⟩ := h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  obtain ⟨u, hu, hcost⟩ := h_profile_cost_window_of_useful F hU P hP μ hμ
  obtain ⟨Cp, cp, p, hCp, hcp, hp, kp, hprice⟩ := layeredTime_sub_passageTime_tail_of_inputs
    h_layeredTime_sub_passageTime_le_of_useful h_scaleR_growth F hU P hP μ hμ
  obtain ⟨Ml, Dl, hMl, hDl, hlin⟩ := one_measure_interval_linear P μ hcl hCl
  obtain ⟨Mp, hMp, kw, hwindow⟩ := one_measure_cut_price_window P μ hCp hcp hp
  let us := min u (1 / 4)
  refine ⟨cl, us, hcl, lt_min hu (by norm_num), min_le_right .., ?_⟩
  intro ε hε _hε'
  obtain ⟨cf, Cf, θ, hcf, hCf, hθ, hfree⟩ := hcost ε hε
  let Df := Cf * ((8 * max 1 (1 / cf)) ^ θ⁻¹ + 2) ^ Cf
  let pf := max 1 θ⁻¹ * Cf
  let Ap := max 1 (16 / cp)
  let Dp := Ap ^ p⁻¹
  have hAp : 0 ≤ Ap := zero_le_one.trans (le_max_left ..)
  have hDf : 0 < Df := by dsimp [Df]; positivity
  have hDp : 0 < Dp := by dsimp [Dp, Ap]; positivity
  have hpf : 0 < pf := by dsimp [pf]; positivity
  let C₀ := 1 + Dl + Df + Dp + pf + p⁻¹
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀, hC₀, fun Cε hCε => ?_⟩
  obtain ⟨Mf, hMf, hprofile⟩ := one_measure_interval_free P μ u ε hCf hcf hθ
  let M := Ml + Mf + Mp
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨(M + 1) * Real.exp 1, 1, 1, by positivity, zero_lt_one, zero_lt_one,
    max 2 (max kp kw), ?_⟩
  intro k hk t ht a b hab hSize h
  let L : ℕ := k ^ 19
  let A : ℝ := (a : ℝ) * L
  let H : ℝ := ((b : ℝ) - a) * L
  have hEnd : A + H = (b : ℝ) * L := by dsimp [A, H]; ring
  have hk₂ : 2 ≤ k := (le_max_left ..).trans hk
  have hL : 4 ≤ L := by
    refine (show 4 ≤ 2 ^ 19 by decide).trans (pow_le_pow_left hk₂ _)
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hPrice : ∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ∀ y w : ℤ,
        |lineOffset t 0 (cutSite (k ^ 19) j w - cutSite (k ^ 19) i y)| ≤
          us * ((j - i) * (k ^ 19) : ℝ) →
        ∀ v : ℝ, 1 ≤ v →
        P {ω | ENNReal.ofReal ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ) +
            v * scaleR μ ((j - i) * (k ^ 19) : ℝ) t) < layeredTime (k ^ 19) i j ω y w} ≤
          ENNReal.ofReal (Cp * Real.exp (-(cp * ((k : ℝ) ^ 20 + v) ^ p))) := by
    exact intervalZ_tail_of_inputs_core_hPrice P μ u Cp cp p kp hprice kw k hk t ht a b hSize hk₂
  refine ⟨measurable_intervalZ μ t h L a b cl us ε Cε,
    fun _ _ he => one_intervalZ_congr μ t h L a b cl us ε Cε he,
    one_intervalZ_tail_of_integer P μ t h L a b cl us ε Cε M hM ?_⟩
  intro z hz
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hl := hlin t (fun r hr A b v hv => (hamp t ht r hr A b v hv).1) A H L h z
    (by linarith only [hLr]) hzR
  have hpw := hwindow k ((le_max_right kp kw).trans ((le_max_right 2 _).trans hk))
    t ht a b hab hSize h us (min_le_right ..) hPrice z hzR
  simp only [← Nat.cast_pow] at hpw
  have hf := hprofile t h (fun r hr A => hfree t ht r hr A h) A H L z hLr hzR
  apply one_measure_union_three (h₁ := hl) (h₂ := hf) (h₃ := hpw)
    (hM₁ := hMl.le) (hM₂ := hMf.le) (hM₃ := hMp.le)
  intro ω hω
  by_contra hgood
  rw [Set.mem_union, Set.mem_union, not_or, not_or] at hgood
  obtain ⟨⟨hlin', hfree'⟩, hprice'⟩ := hgood
  have hlin' := not_not.mp hlin'
  have hfree' := not_not.mp hfree'
  have hprice' := not_not.mp hprice'
  apply hω
  have hC1 : 1 ≤ Cε := by
    have hh : 1 ≤ C₀ := by dsimp [C₀]; linarith only [hDl, hDf, hDp, hpf, inv_pos.mpr hp]
    exact hh.trans hCε
  have hCD : Df + Dp ≤ Cε := by
    dsimp [C₀] at hCε
    linarith only [hCε, hDl, hpf, inv_pos.mpr hp]
  have hCp' : p⁻¹ ≤ Cε := by
    dsimp [C₀] at hCε
    linarith only [hCε, hDl, hDf, hDp, hpf]
  have hCf' : pf ≤ Cε := by
    dsimp [C₀] at hCε
    linarith only [hCε, hDl, hDf, hDp, inv_pos.mpr hp]
  have hDlin : Dl ≤ Cε := by
    dsimp [C₀] at hCε
    linarith only [hCε, hDf, hDp, hpf, inv_pos.mpr hp]
  have hcut (i j : ℤ) (hi : a ≤ i) (hij : i < j) (hj : j ≤ b) (y w : ℤ) :
      let l := ((j : ℝ) - i) * L
      let x := cutSite L i y
      let y' := cutSite L j w
      let base := z + Real.log (2 + H / l) + Real.log (profileH μ t h l x y')
      let f := Df * base ^ pf * scaleR μ l t
      let r := (Ap * (z + Real.log (profileH μ t h l x y'))) ^ p⁻¹ * scaleR μ l t
      let τ := tangentLine μ t (deriv (slopeCost μ) t) (y' - x)
      let n := profileK μ t l (lineOffset t 0 (y' - x))
      let T := (passageTime ω x y' : ℝ)
      ((1 - ε) * n - f ≤ T - τ) ∧
        (|lineOffset t 0 (y' - x)| ≤ us * l →
          T - τ ≤ (1 + ε) * n + f ∧ layeredTime L i j ω y w ≤ ENNReal.ofReal (T + r)) ∧
        f + r ≤ testError μ t h Cε z H l x y' := by
    let l := ((j : ℝ) - i) * L
    let x := cutSite L i y
    let y' := cutSite L j w
    have hlen : (((y'.1 - x.1 : ℤ) : ℝ)) = l := by
      simpa only [Int.cast_sub] using (one_cut_offsets L i j y w t).1
    have hLL : (L : ℝ) ≤ l := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show (1 : ℤ) ≤ j - i by omega))
    have hl₀ : 0 < l := by linarith only [hLr, hLL]
    have hlH : l ≤ H := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show j - i ≤ b - a by omega)) (by positivity)
    have hAx : A ≤ x.1 := by
      dsimp [A, x, cutSite, vtx]
      rw [Int.cast_mul, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
    have hyA : (y'.1 : ℝ) ≤ A + H := by
      rw [hEnd]
      dsimp [y', cutSite, vtx]
      rw [Int.cast_mul, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    have hfr := hfree' x y' hAx hyA (by rwa [hlen])
    simp only [hlen] at hfr
    refine ⟨hfr.1, ?_, ?_⟩
    · intro hd
      exact ⟨hfr.2 (hd.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hl₀.le)),
        hprice' i j hi hij hj y w hd⟩
    · let base := (z : ℝ) + Real.log (2 + H / l) + Real.log (profileH μ t h l x y')
      have hbase := one_error_base_ge_one μ t h H l z x y' hzR hl₀ hlH
      have hlogL : 0 ≤ Real.log (2 + H / l) := Real.log_nonneg (by
        have hn := div_nonneg (hl₀.trans_le hlH).le hl₀.le
        linarith only [hn])
      have hlogH := Real.log_nonneg (one_le_two.trans (one_profileH_ge_two μ t h l x y'))
      have hR : 0 ≤ scaleR μ l t := Real.sSup_nonneg fun _ hr => hr.1.le
      have hbase_le : (z : ℝ) + Real.log (profileH μ t h l x y') ≤ base := by
        dsimp [base]
        linarith only [hlogL]
      have hr : (Ap * (z + Real.log (profileH μ t h l x y'))) ^ p⁻¹ ≤ Dp * base ^ p⁻¹ := by
        dsimp only [Dp]
        rw [← Real.mul_rpow hAp (zero_le_one.trans hbase)]
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hbase_le hAp) (inv_nonneg.mpr hp.le)
      change Df * base ^ pf * scaleR μ l t +
        (Ap * (z + Real.log (profileH μ t h l x y'))) ^ p⁻¹ * scaleR μ l t ≤
          Cε * base ^ Cε * scaleR μ l t
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right ((add_le_add_right hr _).trans
        (one_error_sum hDf.le hDp.le hCD hCf' hCp' hbase)) hR
  refine ⟨?_, ?_, ?_⟩
  · intro l α hLl hAα hαH x y π _hπ hsup
    have hl₀ : 0 < l := by linarith only [hLr, hLl]
    have hlH : l ≤ H := by rw [← hEnd] at hαH; dsimp [A] at *; linarith only [hAα, hαH]
    have hh := hlin' l α hLl hAα (hαH.trans_eq hEnd.symm) x y π hsup
    let base := (z : ℝ) + Real.log (2 + H / l) + Real.log (profileH μ t h l x y)
    have hbase := one_error_base_ge_one μ t h H l z x y hzR hl₀ hlH
    have hErr : Dl * base * scaleR μ l t ≤ testError μ t h Cε z H l x y := by
      unfold testError
      have hR : 0 ≤ scaleR μ l t := Real.sSup_nonneg fun _ hr => hr.1.le
      have hh := one_error_envelope hbase hDl.le hDlin hC1
      rw [Real.rpow_one] at hh
      exact mul_le_mul_of_nonneg_right hh hR
    exact (sub_le_sub_left hErr _).trans hh
  · intro i j hi hij hj y w
    obtain ⟨hlo, _, hErr⟩ := hcut i j hi hij hj y w
    have hr : 0 ≤ (Ap * (z + Real.log (profileH μ t h (((j : ℝ) - i) * L)
        (cutSite L i y) (cutSite L j w)))) ^ p⁻¹ * scaleR μ (((j : ℝ) - i) * L) t :=
      mul_nonneg (Real.rpow_nonneg (by
        have hlog := Real.log_nonneg (one_le_two.trans (one_profileH_ge_two μ t h (((j : ℝ) - i) *
          L)
          (cutSite L i y) (cutSite L j w)))
        exact mul_nonneg hAp (by linarith only [hzR, hlog])) _)
        (Real.sSup_nonneg fun _ hr => hr.1.le)
    exact (EReal.coe_le_coe_iff.mpr ((sub_le_sub_left
      ((le_add_of_nonneg_right hr).trans hErr) _).trans hlo)).trans
        (one_free_reduced_le_cutReduced μ t L i j y w ω)
  · intro i j hi hij hj y w hd
    obtain ⟨_, hup, hErr⟩ := hcut i j hi hij hj y w
    obtain ⟨hfreeUp, hpriceUp⟩ := hup hd
    have hlog := Real.log_nonneg (one_le_two.trans (one_profileH_ge_two μ t h (((j : ℝ) - i) * L)
      (cutSite L i y) (cutSite L j w)))
    have hr : 0 ≤ (Ap * (z + Real.log (profileH μ t h (((j : ℝ) - i) * L)
        (cutSite L i y) (cutSite L j w)))) ^ p⁻¹ * scaleR μ (((j : ℝ) - i) * L) t :=
      mul_nonneg (Real.rpow_nonneg (mul_nonneg hAp
        (by linarith only [hzR, hlog])) _) (Real.sSup_nonneg fun _ hr => hr.1.le)
    have hraw := one_cutReduced_le_of_layeredTime μ t L i j y w ω
      (add_nonneg (NNReal.coe_nonneg _) hr) hpriceUp
    exact hraw.trans (EReal.coe_le_coe_iff.mpr (by linarith only [hfreeUp, hErr]))

/-- (CG-ONE) **l:one** (pl:3571–3590), conditional on cut repair, growth, walk and profile
estimates.
-/
theorem intervalZ_tail_of_inputs
    (h_layeredTime_sub_passageTime_le_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A : ℝ) (_hA : 1 ≤ A),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ i j : ℤ, i < j →
        ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤ A * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        ∀ y w : ℤ, |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) →
          (∀ ω, layeredTime (k ^ 19) i j ω y w < ⊤) ∧
          (∀ ω, ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) ≤
            layeredTime (k ^ 19) i j ω y w) ∧
          P {ω | ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) +
                ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)) <
              layeredTime (k ^ 19) i j ω y w} ≤
            ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20) ^ θ))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_allwalk_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))))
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
          ∀ h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε
            ω} ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ)) :=
  intervalZ_tail_of_inputs_core h_layeredTime_sub_passageTime_le_of_useful h_scaleR_growth
    h_allwalk_reducedCost_lower_of_useful h_profile_cost_window_of_useful F hU P hP μ hμ

end FPPCurvature
