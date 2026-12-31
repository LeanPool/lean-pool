/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.ShellWalks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.ShellAbsolute
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.ShellEndpoints

/-! Compactness and short-walk lower bounds in the tested square, conditional on the published
inputs.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Proposition l:compact and l:short (pl:3696–3736), with the pending input theorems explicit. -/
theorem compact_and_short_of_shellZ_le_of_inputs
    (h_joinedTests_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ),
        0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
      (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t) ∧
          (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
            ∀ v : ℝ, v ≤ 1 →
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i
                y)| ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j
                w)| ≤ v →
              ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
      -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
        →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
          (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
          (∀ i j : ℕ, i ≤ j → j ≤ π.length →
            |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
          (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
            |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
              |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
      -- (l:short) lower bounds on walks between sites of the square
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
        →
        InSq x → InSq y →
          -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
          ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
            -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
              reducedCost μ t (deriv (slopeCost μ) t) ω π) := by
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨εA, hεA, hAbs⟩ :=
    compact_cut_absolute_of_shellZ_le_of_inputs h_joinedTests_of_shellZ_le h_scaleR_growth
      h_profileE_profileK_bounds_of_useful
      h_strictConvex_timeConstant_of_useful F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  obtain ⟨εV, hεV, hCont⟩ :=
    compact_cut_continuity_of_shellZ_le_of_inputs h_joinedTests_of_shellZ_le h_scaleR_growth
      h_profileE_profileK_bounds_of_useful
      h_strictConvex_timeConstant_of_useful h_displacement_iterate F hU P hP μ hμ c₁ uStar hc₁
        huStar huStar'
  obtain ⟨εW, hεW, hWalk⟩ :=
    compact_walk_and_short_of_shellZ_le_of_inputs h_joinedTests_of_shellZ_le h_scaleR_growth
      F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨min εA (min εV εW), lt_min hεA (lt_min hεV hεW), ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lamA, hlamA, hAbs⟩ := hAbs ε hε (hε'.trans_le (min_le_left ..)) Cε hCε
  obtain ⟨lamV, hlamV, hCont⟩ := hCont ε hε
    (hε'.trans_le ((min_le_right ..).trans (min_le_left ..))) Cε hCε
  obtain ⟨lamW, hlamW, hWalk⟩ := hWalk ε hε
    (hε'.trans_le ((min_le_right ..).trans (min_le_right ..))) Cε hCε
  refine ⟨min lamA (min lamV lamW), lt_min hlamA (lt_min hlamV hlamW), ?_⟩
  intro lam hlam hlam' B hB
  obtain ⟨CA, hCA, kA, hAbs⟩ := hAbs lam hlam (hlam'.trans (min_le_left ..)) B hB
  obtain ⟨CV, hCV, kV, hCont⟩ := hCont lam hlam
    (hlam'.trans ((min_le_right ..).trans (min_le_left ..))) B hB
  obtain ⟨CW, hCW, kW, hWalk⟩ := hWalk lam hlam
    (hlam'.trans ((min_le_right ..).trans (min_le_right ..))) B hB
  let CB := max CA (max CV CW)
  have hBA : CA ≤ CB := le_max_left ..
  have hBV : CV ≤ CB := (le_max_left ..).trans (le_max_right ..)
  have hBW : CW ≤ CB := (le_max_right ..).trans (le_max_right ..)
  refine ⟨CB, hCA.trans_le hBA, max kA (max kV kW), ?_⟩
  intro k hk t ht r hrL hrN i₀ y₀ ω Z hZ hshell
  dsimp only
  let Q := scaleR μ r t
  have hQ : 0 ≤ Q := Real.sSup_nonneg fun _ h => h.1.le
  let Cst := CB * (1 + Z) ^ CB
  have hmono (C : ℝ) (hC : 0 ≤ C) (hCB : C ≤ CB) : C * (1 + Z) ^ C ≤ Cst := by
    exact mul_le_mul hCB (Real.rpow_le_rpow_of_exponent_le (by linarith) hCB)
      (by positivity) (hC.trans hCB)
  have hMA := hmono CA hCA.le hBA
  have hMV := hmono CV hCV.le hBV
  have hMW := hmono CW hCW.le hBW
  have hAbs' := hAbs k ((le_max_left ..).trans hk) t ht r hrL hrN i₀ y₀ ω Z hZ hshell
  have hCont' := hCont k ((le_max_left ..).trans ((le_max_right ..).trans hk))
    t ht r hrL hrN i₀ y₀ ω Z hZ hshell
  obtain ⟨hWalk', hShort'⟩ := hWalk k ((le_max_right ..).trans ((le_max_right ..).trans hk))
    t ht r hrL hrN i₀ y₀ ω Z hZ hshell
  have hp (v : ℝ) (hv : 0 ≤ v) : 0 ≤ (v + (k : ℝ) ^ (19 : ℕ) / r) ^ (1 / 20 : ℝ) := by
    have hr : 0 ≤ r := (by positivity : 0 ≤ (k : ℝ) ^ (19 : ℕ)).trans hrL
    exact Real.rpow_nonneg (add_nonneg hv (div_nonneg (by positivity) hr)) _
  refine ⟨?_, ?_, ?_⟩
  · intro i j y w hi hj hsep
    obtain ⟨S, hS, hbound⟩ := hAbs' i j y w hi hj hsep
    refine ⟨⟨S, hS, hbound.trans (mul_le_mul_of_nonneg_right hMA hQ)⟩, ?_⟩
    intro y' w' hy' hw' v hv hdy hdw A A' hA hA'
    exact (hCont' i j y w hi hj hsep y' w' hy' hw' v hv hdy hdw A A' hA hA').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMV (hp v ((abs_nonneg _).trans
        hdy))) hQ)
  · intro a b x y π hπ hx hy hcost
    obtain ⟨hh, hs, hv⟩ := hWalk' a b x y π hπ hx hy hcost
    refine ⟨fun z hz => (hh z hz).trans hMW, ?_, ?_⟩
    · intro i j hij hj
      exact (hs i j hij hj).trans (mul_le_mul_of_nonneg_right hMW hQ)
    · intro i j hi hj v hv' hgap
      exact (hv i j hi hj v hv' hgap).trans
        (mul_le_mul_of_nonneg_right hMW (hp v ((abs_nonneg _).trans hgap)))
  · intro a b x y π hπ hx hy
    obtain ⟨hl, hs⟩ := hShort' a b x y π hπ hx hy
    refine ⟨(neg_le_neg (mul_le_mul_of_nonneg_right hMW hQ)).trans hl, ?_⟩
    intro v hv hgap
    exact (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMW (hp v ((abs_nonneg _).trans hgap))) hQ)).trans (hs v hv hgap)

end FPPCurvature
