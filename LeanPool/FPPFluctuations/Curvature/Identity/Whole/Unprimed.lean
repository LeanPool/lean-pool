/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Main
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Units
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Polylog
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Probability
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Slope
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Free-terminal walk bounds in the original slope's units (pl:3763–3767). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem whole_comap_wop {ι κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {len : κ → ℕ} {E : κ → Set Ω} (h : HoldsWOP P len E) (f : ι → κ) :
    HoldsWOP P (fun i => len (f i)) (fun i => E (f i)) := by
  intro D hD
  obtain ⟨C, hC, h⟩ := h D hD
  exact ⟨C, hC, fun i => h (f i)⟩

/-- The portion bounds in the original slope's units, uniformly over nearby test slopes. -/
theorem whole_unprimed_holdsWOP_of_inputs
    (h_intervalZ_tail : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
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
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ)))
    (h_displacement_iterate : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
         ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ → ρ₂ < 1 → ∃ u₀ ε₂ : ℝ, 0 < u₀ ∧ 0 < ε₂ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₂ → ∃ C l₀ : ℝ, 0 < C ∧ 0 < l₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ b : ℝ,
        0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ b → |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l →
        (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
        A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
          |w₁| / scaleW μ l t ≤ ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
            C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t))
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
    (h_strictConvex_timeConstant_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
         StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
         ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          0 < secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
          regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
          c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
            secondDiff μ t u ∧
          secondDiff μ t u ≤
            C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (A₀ C₀ : ℝ) (hA₀ : 0 < A₀) (hC₀ : 0 < C₀) (ζ : ℝ)
    (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) :
       ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ × ℝ // 2 ≤ q.1 ∧ |q.2.1| ≤ 1 ∧
          |q.2.2 - q.2.1| ≤ C₀ * scaleU μ ((q.1 : ℝ) ^ 20) q.2.1} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2.2 (deriv (slopeCost μ) q.val.2.2) ω π ≤
                reducedCost μ q.val.2.2 (deriv (slopeCost μ) q.val.2.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2.2) →
            ∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
              (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) ≤ q.val.1 ^ 20 →
                |lineOffset q.val.2.1 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2.1 ∧
                |segmentReduced μ q.val.2.1 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2.1} := by
  obtain ⟨_, p, _, _, c, C, u₀, _, _, _, _, _, hc, hC, hu₀, hpower⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hprofile⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  have hnon (t : ℝ) (ht : |t| ≤ 5 / 4) (w : ℝ) :
      0 ≤ regTangent μ t (deriv (slopeCost μ) t) w := by
    simpa only [profileK, one_mul, div_one] using ((hprofile t ht 1 le_rfl).2 w).1
  obtain ⟨M, hM, hnear⟩ := whole_nearby_units μ hc hC (p := p) hC₀ (whole_deriv_mono μ hnon)
    (fun t ht v hv hv' => by
      obtain ⟨_, _, _, _, _, h₁, h₂⟩ := (hpower t ht).1 v hv hv'
      exact ⟨h₁, h₂⟩)
    (fun t ht u v hu huv hv => ((hpower t ht).2.1 u v hu huv hv).2)
    (fun t ht v hv hv' => by
      obtain ⟨_, _, h₁, _, h₂, _, _⟩ := (hpower t ht).1 v hv hv'
      exact ⟨h₁, h₂⟩) hnon
  obtain ⟨γ, G, hγ, hG, hscale⟩ :=
    scaleU_le_rpow_of_useful_of_inputs h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  have hlim : Tendsto (fun s : ℝ => ((C₀ + 1) * G) * s ^ (-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hγ)
  have hevent : ∀ᶠ s : ℝ in atTop, (C₀ + 1) * G * s ^ (-γ) ≤ min u₀ (1 / 8) :=
    (hlim.eventually_lt_const (lt_min hu₀ (by norm_num))).mono fun _ h => h.le
  obtain ⟨R, hR⟩ := eventually_atTop.mp hevent
  let k₀ := ⌈R⌉₊
  let Q := {q : ℕ × ℝ × ℝ // 2 ≤ q.1 ∧ |q.2.1| ≤ 1 ∧
    |q.2.2 - q.2.1| ≤ C₀ * scaleU μ ((q.1 : ℝ) ^ 20) q.2.1}
  have hwidth (q : Q) : (1 : ℝ) ≤ (q.val.1 : ℝ) ^ 19 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ q.val.1 by have := q.property.1; omega))
  have hsmall (q : Q) (hq : k₀ ≤ q.val.1) (s : ℝ) (hs : (q.val.1 : ℝ) ^ 19 ≤ s) :
      (C₀ + 1) * scaleU μ s q.val.2.1 ≤ min u₀ (1 / 8) := by
    have hlen : R ≤ s := by
      have hk : q.val.1 ≤ q.val.1 ^ 19 := Nat.le_self_pow (by decide) _
      have hRk : R ≤ (q.val.1 : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast hq)
      exact hRk.trans ((show (q.val.1 : ℝ) ≤ (q.val.1 : ℝ) ^ 19 by exact_mod_cast hk).trans hs)
    have ht := q.property.2.1.trans (by norm_num : (1 : ℝ) ≤ 5 / 4)
    refine (mul_le_mul_of_nonneg_left ((hscale _ ht).2 s ((hwidth q).trans hs))
      (by positivity)).trans ?_
    rw [← mul_assoc]
    exact hR s hlen
  have hclose (q : Q) (s : ℝ) (hs : 0 < s) (hsn : s ≤ (q.val.1 : ℝ) ^ 20) :
      |q.val.2.2 - q.val.2.1| ≤ C₀ * scaleU μ s q.val.2.1 :=
    q.property.2.2.trans (mul_le_mul_of_nonneg_left (whole_scaleU_antitone μ hs hsn _) hC₀.le)
  have htilt (q : Q) (hq : k₀ ≤ q.val.1) : |q.val.2.2| ≤ 5 / 4 := by
    have hn : (q.val.1 : ℝ) ^ 19 ≤ (q.val.1 : ℝ) ^ 20 :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q.val.1 by have := q.property.1; omega))
          (by decide)
    have hn₀ := (zero_lt_one.trans_le (hwidth q)).trans_le hn
    exact (hnear _ _ _ hn₀ q.property.2.1 (hsmall q hq _ hn) q.property.2.2).1
  let f (q : Q) : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} :=
    ⟨(q.val.1, if k₀ ≤ q.val.1 then q.val.2.2 else 0), q.property.1, by
      change |if k₀ ≤ q.val.1 then q.val.2.2 else 0| ≤ 5 / 4
      split_ifs with h
      · exact htilt q h
      · norm_num⟩
  obtain ⟨Cp, Bp, hCp, hBp, hwhole⟩ :=
    whole_holdsWOP_of_inputs h_intervalZ_tail h_displacement_iterate
      h_profileE_profileK_bounds_of_useful h_strictConvex_timeConstant_of_useful
      F hU P hP μ hμ A₀ hA₀ ζ hζ hζ'
  let K := Cp * M ^ 2 + C₀ + (Cp * (M + M ^ 3) + M)
  have hM₀ := zero_lt_one.trans_le hM
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, Bp, hK, hBp, whole_holdsWOP_of_large (fun q : Q => q.property.1) k₀
    (whole_comap_wop hwhole f) ?_⟩
  intro q hq ω hω a b ha hab hb y hy s₀ hs₀ hs₀' w π hπ hslack i j hij hj hi' hj' hs hn
  simp only [f, ite_eq_left hq] at hω
  have h := (hω a b ha hab hb y hy s₀ hs₀ hs₀' w π hπ hslack).1 i j hij hj hi' hj' hs
  let s : ℝ := ((π.getVert j).1 - (π.getVert i).1 : ℤ)
  let Lg := Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp
  have hsL : (q.val.1 : ℝ) ^ 19 ≤ s := hs₀.trans hs
  have hspos := (zero_lt_one.trans_le (hwidth q)).trans_le hsL
  have hLg : 1 ≤ Lg := Real.one_le_rpow (ends_one_le_log q.property.1) hBp.le
  have hLc : 0 ≤ Cp * Lg := by positivity
  have hδ := hclose q s hspos hn
  obtain ⟨_, ⟨_, hscale'⟩, hrem,
      hder⟩ := hnear s q.val.2.1 q.val.2.2 hspos q.property.2.1 (hsmall q hq s hsL)
    hδ
  have hchange := whole_portion_change_units μ hspos hLc hM hδ hscale'
    (hnon _ (q.property.2.1.trans (by norm_num)) _) hrem hder ω π i j rfl h.1 h.2
  have hW : Cp * Lg * M ^ 2 + C₀ ≤ K * Lg := by
    have hv := mul_le_mul_of_nonneg_left hLg hC₀.le
    have hh : 0 ≤ (Cp * (M + M ^ 3) + M) * Lg := by positivity
    dsimp only [K]
    nlinarith only [hv, hh]
  have hQ : Cp * Lg * (M + M ^ 3) + M ≤ K * Lg := by
    have hv := mul_le_mul_of_nonneg_left hLg hM₀.le
    have hh : 0 ≤ (Cp * M ^ 2 + C₀) * Lg := by positivity
    dsimp only [K]
    nlinarith only [hv, hh]
  exact ⟨hchange.1.trans (mul_le_mul_of_nonneg_right hW (sq_nonneg _)),
    hchange.2.trans (mul_le_mul_of_nonneg_right hQ (FPPLattice.Provider.scaleR_spec μ hspos
      _).1.le)⟩

end FPPCurvature
