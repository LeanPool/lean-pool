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
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Probability
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Polylog
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Initial
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Deterministic
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Speed
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Probability
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Free-terminal walk bounds in primed units (pl:3746–3762). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Proposition l:whole in the units of any slope of absolute value at most five quarters. -/
theorem whole_holdsWOP_of_inputs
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (A₀ : ℝ) (hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (hζ' : ζ < 1 / 100) :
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
                  ((q.val.1 ^ 19)) c
                π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)} := by
  obtain ⟨ρ₁, hρ₁, hρ₁', hiter⟩ := h_displacement_iterate F hU P hP μ hμ
  let ρ := (ρ₁ + 1) / 2
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith only [hρ₁']
  have hρ₁₂ : ρ₁ < ρ := by dsimp [ρ]; linarith only [hρ₁']
  have hρ : 0 ≤ ρ := hρ₁.le.trans hρ₁₂.le
  obtain ⟨v, ε₂, hv, hε₂, hiter⟩ := hiter ρ hρ₁₂ hρ'
  let ε := min ε₂ 1 / 2
  have hε : 0 < ε := div_pos (lt_min hε₂ one_pos) (by norm_num)
  have hε' : ε < 1 := by
    have hh := min_le_right ε₂ (1 : ℝ)
    dsimp [ε]
    linarith only [hh]
  have hεsmall : ε < ε₂ := by
    have hh := min_le_left ε₂ (1 : ℝ)
    dsimp [ε]
    linarith only [hh, hε₂]
  obtain ⟨C, l₀, hC, hl₀, hit⟩ := hiter ε hε hεsmall
  obtain ⟨c, u, hc, hu, hu', htail⟩ := h_intervalZ_tail F hU P hP μ hμ
  obtain ⟨T, hT, htail⟩ := htail ε hε hε'
  obtain ⟨A, d, κ, hA, hd, hκ, k₀, htail⟩ := htail T le_rfl
  have htail' : ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤
        2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h s : ℝ, 0 ≤ s →
      P {ω | ENNReal.ofReal s < intervalZ μ t h (k ^ 19) a b c u ε T ω} ≤
        ENNReal.ofReal (A * Real.exp (-d * s ^ κ)) :=
    fun k hk t ht a b hab hlen h => (htail k hk t ht a b hab hlen h).2.2
  obtain ⟨Z, hZ, hevent⟩ := whole_intervalTests_holdsWOP P μ hζ' hT.le hA hd hκ k₀ htail'
  obtain ⟨p₀, p, k, K, u₀, hp₀, hp, hk, hK, hu₀, hprofile⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  have hp' : 1 ≤ p := hp₀.le.trans hp
  have hS := h_strictConvex_timeConstant_of_useful F hU P hP μ hμ
  obtain ⟨g, hg, hgap⟩ := compact_profileK_angular_gap μ hS
    (fun t ht w => ((hprofile t ht 1 le_rfl).2 w).1)
    (lt_min hu hv) ((min_le_left u v).trans (hu'.trans (by norm_num)))
  obtain ⟨_, G, _, hG, hrough⟩ := scaleRA_rough_of_abs_le μ (5 / 4)
  have hG' (t : ℝ) (ht : |t| ≤ 5 / 4) : scaleR μ 1 t ≤ 2 * G := by
    have hh := (hrough t ht 1 1 le_rfl zero_lt_one).2
    simpa only [scaleRA, one_pow, div_one, one_mul, Real.sqrt_one, mul_one, ← two_mul,
      mul_comm G 2] using hh
  obtain ⟨B, β, hB, hβ, k₁, hinitial⟩ :=
    whole_initial_budgets μ hA₀ hZ hT hc hu hε hε' (zero_le_one.trans hp') hK
      (mul_pos (by norm_num) hG) hg hG'
      (fun t ht l hl w => ((hprofile t ht l hl).2 w).2)
  obtain ⟨D, hD, hwalk⟩ := whole_walk_of_budgets μ (c := c) (u := u) (v := v)
    (l₀ := l₀) hc hε hε' hp' hK hg hρ hρ' hC
  refine ⟨D * B ^ p, β * p, by positivity, by positivity, ?_⟩
  refine whole_holdsWOP_of_large (fun q => q.property.1) (max k₁ ⌈l₀⌉₊) hevent ?_
  intro q hq ω hω a b ha hab hb y hy s₀ hs₀ hs₀' w π hπ hslack
  let n : ℝ := (q.val.1 : ℝ) ^ 20
  let L : ℕ := q.val.1 ^ 19
  let J := B * Real.log n ^ β
  let S := Real.log n ^ A₀ * scaleR μ s₀ q.val.2
  have hlen : ((b : ℝ) - a) * L ≤ 4 * n ^ (101 / 100 : ℝ) := by
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by exact_mod_cast ha)) (by positivity)).trans
      (hb.trans (whole_respLayers_bound q.property.1 hζ'))
  have htest := hω a b ha hab hb y hy
  have hs₀L : (L : ℝ) ≤ s₀ := by simpa only [L, Nat.cast_pow] using hs₀
  have hs₀R : s₀ ≤ ((b : ℝ) - a) * L := by simpa only [L, Nat.cast_pow] using hs₀'
  obtain ⟨hcost, hheight, herr, hS, hbudget, hsmall⟩ := hinitial q.val.1
    ((le_max_left ..).trans hq) q.property.1 q.val.2 q.property.2 a b hab hlen y w ω π hπ s₀ hs₀L
        hs₀R
    (by simpa only [Nat.cast_pow] using htest) hslack
  have hL : 2 ≤ L := (by decide : 2 ≤ 2 ^ 19).trans (Nat.pow_le_pow_left q.property.1 19)
  have hl₀L : l₀ ≤ (L : ℝ) := by
    have hceil : ⌈l₀⌉₊ ≤ q.val.1 := (le_max_right ..).trans hq
    have hpow : q.val.1 ≤ L := by
      change q.val.1 ≤ q.val.1 ^ 19
      exact Nat.le_self_pow (by decide) _
    exact (Nat.le_ceil l₀).trans (by exact_mod_cast hceil.trans hpow)
  have hJ : 1 ≤ J := (Real.one_le_rpow (ends_one_le_log q.property.1) hA₀.le).trans hbudget
  have hSQ (l : ℝ) (hl : s₀ ≤ l) : S ≤ J * scaleR μ l q.val.2 := by
    have hs : 0 < s₀ := (show (0 : ℝ) < L by positivity).trans_le hs₀L
    exact mul_le_mul hbudget (scaleR_mono μ hs hl q.val.2)
      (FPPLattice.Provider.scaleR_spec μ hs q.val.2).1.le (zero_le_one.trans hJ)
  have hh := hwalk q.val.2 (y - q.val.2 * (a * L)) T (Real.log n ^ Z) s₀ S J L a b y w ω π
    hL hab hl₀L hs₀L hS hJ rfl hπ (by simpa only [L, Nat.cast_pow] using htest)
    hslack hcost hheight herr hSQ hsmall (hgap q.val.2 q.property.2)
    (fun l hl d => ((hprofile q.val.2 q.property.2 l hl).2 d).2) (hit q.val.2 q.property.2)
  have hfactor : D * J ^ p = D * B ^ p * Real.log n ^ (β * p) := by
    dsimp only [J]
    rw [Real.mul_rpow hB.le (Real.rpow_nonneg (zero_le_one.trans (ends_one_le_log q.property.1)) β),
      ← Real.rpow_mul (zero_le_one.trans (ends_one_le_log q.property.1))]
    ring
  rw [hfactor] at hh
  simpa only [L, n, Nat.cast_pow] using hh

end FPPCurvature
