/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Main
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Priced
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Radii
import LeanPool.FPPFluctuations.Curvature.Identity.Center.WholeVisits
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! The center estimate of pl:3805 with test thresholds chosen before the window size. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The statement assumed as `h_center_of_shellZ_le` in
`center_holdsWOP_uniform_of_deterministic`. -/
private abbrev CenterOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R A₀ : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → 0 < A₀ → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂,
    ∀ (i₀ y₀ : ℤ) (ω : Config 1),
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀
          ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z →
      ∀ (a b : ℤ) (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) a y)
          (cutSite ((k ^ 19)) b w)), IsLayeredWalk ((k ^ 19)) a b π →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        cutReduced μ t ((k ^ 19)) ω a b y w + ((B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t : ℝ) :
        EReal) →
      ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
      let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
      let o := cutSite ((k ^ 19)) i₀ y₀
      let sStar : ℝ := r * ((k : ℝ) ^ 20) ^ υ
      |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        2 * sStar ≤ (σ * ((if σ = 1 then b else a) - i') * (k ^ 19) : ℝ) →
        (∀ c : ℤ, sStar ≤ (σ * (c - i') * (k ^ 19) : ℝ) → (σ * (c - i') * (k ^ 19) : ℝ) ≤ 2 * sStar
        →
          |lineOffset t 0 (cutSite ((k ^ 19)) c (walkCutHeight ((k ^ 19)) c π) - π.getVert m₀)| ≤
            Real.log ((k : ℝ) ^ 20) ^ A₀ * scaleW μ (σ * (c - i') * (k ^ 19) : ℝ) t) →
        let OnSide := fun m : ℕ => m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - m₀) ∧
          (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ B * r
        (∀ m, OnSide m → |scaledY μ t o r (π.getVert m)| ≤ C) ∧
        (∀ m m', OnSide m → OnSide m' → m ≤ m' →
          |segmentReduced μ t ω π m m'| ≤ C * scaleR μ r t) ∧
        (∀ m m', OnSide m → OnSide m' → ∀ v : ℝ, v ≤ 1 →
          |scaledU o r (π.getVert m') - scaledU o r (π.getVert m)| ≤ v →
            |scaledY μ t o r (π.getVert m') - scaledY μ t o r (π.getVert m)| ≤
              C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))

/-- The statement assumed as `h_whole_unprimed_holdsWOP` in
`center_holdsWOP_uniform_of_deterministic`. -/
private abbrev WholeUnprimedHoldsWOPInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ C₀ : ℝ) (_hA₀ : 0 < A₀) (_hC₀ : 0 < C₀) (ζ : ℝ)
    (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100),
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
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2.1}

/-- The statement assumed as `h_respTilt_slope_scales_of_useful` in
`center_holdsWOP_uniform_of_deterministic`. -/
private abbrev RespTiltSlopeScalesOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t)

/-- The conclusion of `center_holdsWOP_uniform_of_deterministic`. -/
private abbrev CenterHoldsWOPUniformOfDeterministicConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂, ∀ i₀ y₀ : ℤ,
      3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ ≤ (i₀ * (k ^ 19) : ℝ) →
      (i₀ * (k ^ 19) : ℝ) ≤ m * (k ^ 19) - 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ →
      |(y₀ : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 →
      P {ω | shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
      ℝ))) c₁ uStar ε Cε lam i₀
            ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z ∧
          ¬ ∀ (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
          w)),
            |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 → IsLayeredWalk ((k ^ 19)) 0 m π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
            w')),
              IsLayeredWalk ((k ^ 19)) 0 m π' →
                (walkCost ω π : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w - y) ≤
                  (walkCost ω π' : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w' - y)
                  +
                    B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t) →
            ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
            let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
            let o := cutSite ((k ^ 19)) i₀ y₀
            |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
            ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
              let OnSide := fun m' : ℕ => m' ≤ π.length ∧ 0 ≤ σ * ((m' : ℤ) - m₀) ∧
                (σ * ((π.getVert m').1 - (π.getVert m₀).1) : ℝ) ≤ B * r
              (∀ m', OnSide m' → |scaledY μ t o r (π.getVert m')| ≤ C) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → m' ≤ m'' →
                |segmentReduced μ t ω π m' m''| ≤ C * scaleR μ r t) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert m'') - scaledU o r (π.getVert m')| ≤ v →
                  |scaledY μ t o r (π.getVert m'') - scaledY μ t o r (π.getVert m')| ≤
                    C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))} ≤
        ENNReal.ofReal (CD * ((k : ℝ) ^ 20) ^ (-D))

/-- The proof of `center_holdsWOP_uniform_of_deterministic`, stated with names for its long
hypotheses and its conclusion. -/
private theorem center_holdsWOP_uniform_of_deterministic_core
    (h_center_of_shellZ_le : CenterOfShellZLeInput)
    (h_whole_unprimed_holdsWOP : WholeUnprimedHoldsWOPInput)
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    CenterHoldsWOPUniformOfDeterministicConclusion P μ := by
  unfold CenterHoldsWOPUniformOfDeterministicConclusion
  obtain ⟨c, K, hc, hK, kTilt, hTilt⟩ :=
    h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨ε₀, hε₀, hDet⟩ := h_center_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, hDet⟩ := hDet ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam' ζ hζ hζ'
  obtain ⟨Cp, Bp, hCp, hBp, hWhole⟩ :=
    h_whole_unprimed_holdsWOP F hU P hP μ hμ 1 K one_pos hK ζ hζ hζ'
  intro lam₁ lam₂ υ hlam₁ hlam₁₂ hlam₂ hυ hυ' B Z R hB hZ hR
  obtain ⟨C, hC, kCenter, hDet⟩ := hDet lam hlam hlam' lam₁ lam₂ υ
    hlam₁ hlam₁₂ hlam₂ hυ hυ' B Z R (Bp + 1) hB hZ hR (by positivity)
  have hυlam : υ < lam₁ := by linarith only [hυ', hlam₁]
  obtain ⟨kRadius, hRadius⟩ := center_eventually_radius hυ hυlam 2 1 (max Cp (B / c)) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro D hD
  obtain ⟨CD, hCD, hProb⟩ := hWhole D hD
  refine ⟨CD, hCD, max kCenter (max kTilt kRadius), ?_⟩
  intro k hk t ht x hx m _hm₁ hm₂ j hj i₀ y₀ hi₀a hi₀b _hy₀
  let L : ℕ := k ^ 19
  let n := (k : ℝ) ^ 20
  let r := (2 : ℝ) ^ j * (L : ℝ)
  let s := r * n ^ υ
  let o := cutSite L i₀ y₀
  obtain ⟨hk₂, hn, hnυ, hlog, hsCap, hL⟩ := hRadius k (by omega)
  obtain ⟨_, hLr, _, hrn⟩ := center_radii_bounds (show 1 ≤ k by omega) hj
  have hL₁ : (1 : ℝ) ≤ L := by simpa only [L, Nat.cast_pow] using hL
  have hLr' : (L : ℝ) ≤ r := by simpa only [r, L, Nat.cast_pow] using hLr
  have hr₁ := hL₁.trans hLr'
  have hr := zero_lt_one.trans_le hr₁
  have hrs : r ≤ s := le_mul_of_one_le_right hr.le hnυ
  have hs : 0 < s := hr.trans_le hrs
  have hsCap' : 2 * s ≤ n := hsCap r hr.le (by simpa only [r, L, Nat.cast_pow] using hrn)
  have hrn' : r ≤ n := by linarith only [hrs, hs, hsCap']
  have hi₀a' : 3 * s ≤ (i₀ : ℝ) * L := by
    simpa only [s, r, L, n, Nat.cast_pow, mul_assoc] using hi₀a
  have hi₀b' : (i₀ : ℝ) * L ≤ (m : ℝ) * L - 3 * s := by
    simpa only [s, r, L, n, Nat.cast_pow, mul_assoc] using hi₀b
  have hmr : r ≤ (m : ℝ) * L := by linarith only [hi₀a', hi₀b', hrs, hs]
  have hmpos : (0 : ℤ) < m := by
    exact_mod_cast (pos_of_mul_pos_left (hr.trans_le hmr) (by positivity : 0 ≤ (L : ℝ)))
  obtain ⟨tq, htq, _, htqdist, _, hQcomp, _⟩ := hTilt k (by omega) t ht x hx
  let v : {q : ℕ × ℝ × ℝ // 2 ≤ q.1 ∧ |q.2.1| ≤ 1 ∧
      |q.2.2 - q.2.1| ≤ K * scaleU μ ((q.1 : ℝ) ^ 20) q.2.1} := ⟨(k,t,tq), hk₂, ht, htqdist⟩
  have hQ : 0 ≤ scaleR μ r t := Real.sSup_nonneg fun _ h => h.1.le
  have hSlog : B * scaleR μ r t ≤ Real.log n ^ (1 : ℝ) * scaleR μ r tq := by
    rw [Real.rpow_one]
    have hlogB := (div_le_iff₀ hc).mp ((le_max_right Cp (B / c)).trans hlog)
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn
    calc
      _ ≤ (Real.log n * c) * scaleR μ r t := mul_le_mul_of_nonneg_right hlogB hQ
      _ = Real.log n * (c * scaleR μ r t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hQcomp r hr₁ hrn').1 hlog0
  have hlogAbsorb : Cp * Real.log n ^ Bp ≤ Real.log n ^ (Bp + 1) := by
    have hl : Cp ≤ Real.log n := (le_max_left Cp (B / c)).trans hlog
    rw [Real.rpow_add (hCp.trans_le hl), Real.rpow_one, mul_comm Cp]
    exact mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg (Real.log_nonneg hn) _)
  have hProb' := hProb v
  simp only [v, Nat.cast_pow] at hProb'
  refine (measure_mono ?_).trans hProb'
  intro ω hbad hgood
  obtain ⟨hshell, hbad⟩ := hbad
  apply hbad
  intro y w π hy hπ hpriced m₀ i' hm₀ hi'
  dsimp only
  intro hu hyvisit σ hσ
  have hfixed := center_priced_le_cutReduced μ t (respTilt μ k t x) (B * scaleR μ r t) ω π
    (fun p hp => by simpa only [respTilt, r, L, Nat.cast_pow] using hpriced w p hp)
  have htilted (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L m w'))
      (hπ' : IsLayeredWalk L 0 m π') :
      reducedCost μ tq (deriv (slopeCost μ) tq) ω π ≤
        reducedCost μ tq (deriv (slopeCost μ) tq) ω π' +
          Real.log n ^ (1 : ℝ) * scaleR μ r tq :=
    (center_priced_le_reduced μ tq (respTilt μ k t x) (B * scaleR μ r t) ω π π' htq
      (by simpa only [respTilt, r, L, Nat.cast_pow] using hpriced w' π' hπ')).trans (add_le_add
      le_rfl hSlog)
  have hg := hgood 0 (m : ℤ) le_rfl hmpos
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm₂.le : (m : ℝ) ≤ 2 * respLayers ζ k)
      (by positivity : 0 ≤ (k : ℝ) ^ 19)) y hy r (by simpa only [L, Nat.cast_pow] using hLr')
    (by simpa only [L, Int.cast_natCast, Int.cast_zero, Nat.cast_pow, sub_zero] using hmr)
      w π hπ htilted
  have hcol : (π.getVert m₀).1 = i' * (L : ℤ) := by simpa only [L, Nat.cast_pow] using hi'
  obtain ⟨hleft, hright⟩ := center_visit_margin (a := 0) (b := m) hr hrs y₀ (π.getVert m₀)
    hcol (by simpa only [r, L, Nat.cast_pow] using hu) (by simpa only [Int.cast_zero, zero_mul,
    zero_add] using hi₀a')
    (by simpa only [Int.cast_natCast] using hi₀b')
  simp only [Int.cast_natCast] at hright
  have hreach : 2 * s ≤ (σ * ((if σ = 1 then (m : ℤ) else 0) - i') * (L : ℝ) : ℝ) := by
    rcases hσ with rfl | rfl
    · norm_num
      exact hright
    · norm_num at hleft ⊢
      linarith only [hleft]
  have hoffset (c' : ℤ) (hs₁ : s ≤ (σ * (c' - i') * (L : ℝ) : ℝ))
      (hs₂ : (σ * (c' - i') * (L : ℝ) : ℝ) ≤ 2 * s) :
      |lineOffset t 0 (cutSite L c' (walkCutHeight L c' π) - π.getVert m₀)| ≤
        Real.log n ^ (Bp + 1) * scaleW μ (σ * (c' - i') * (L : ℝ) : ℝ) t := by
    have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hL₁
    have hab : (0 : ℝ) ≤ c' ∧ (c' : ℝ) ≤ m := by
      rcases hσ with rfl | rfl
      · simp only [Int.cast_one, one_mul, sub_mul] at hs₁ hs₂ hright
        simp only [Int.cast_zero, sub_zero] at hleft
        constructor
        · apply nonneg_of_mul_nonneg_left _ hLpos
          linarith only [hleft, hs₁, hs]
        · apply le_of_mul_le_mul_right _ hLpos
          linarith only [hright, hs₂, hs]
      · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_sub, sub_mul] at hs₁ hs₂
        simp only [Int.cast_zero, sub_zero] at hleft
        rw [sub_mul] at hright
        constructor
        · apply nonneg_of_mul_nonneg_left _ hLpos
          linarith only [hleft, hs₂, hs]
        · apply le_of_mul_le_mul_right _ hLpos
          linarith only [hright, hs₁, hs]
    have hbound :=
      center_whole_visit_offsets (show 0 < L by exact_mod_cast hLpos) π hπ hm₀ hcol μ t hr
      (S := n) (H := Cp * Real.log n ^ Bp)
      (fun a b ha hb hca hcb hlag hlen => by
        exact (hg a b ha hb (by simpa only [L, Nat.cast_pow] using hca)
          (by simpa only [L, Nat.cast_pow] using hcb) hlag
          (by simpa only [n, Nat.cast_pow] using hlen)).1)
      (by exact_mod_cast hab.1) (by exact_mod_cast hab.2) σ hσ
      (hrs.trans hs₁) (hs₂.trans hsCap')
    exact hbound.trans (mul_le_mul_of_nonneg_right hlogAbsorb (by unfold scaleW; positivity))
  have h := hDet k (by omega) t (ht.trans (by norm_num)) j hj i₀ y₀ ω hshell
    0 (m : ℤ) y w π hπ (by simpa only [L, r, Nat.cast_pow] using hfixed)
    m₀ i' hm₀ hi' hu hyvisit σ hσ
  exact h (by simpa only [s, r, n, L, Nat.cast_pow] using hreach)
    (by simpa only [s, r, n, L, Nat.cast_pow] using hoffset)

/-- (CG-CENTERU, AUD-P4d P1) Paragraph pl:3805 with the window parameter `ζ` of the problem length
bound AFTER the test thresholds `ε₀, λ₀` (which come from the deterministic `center_of_shellZ_le`
alone and do not depend on `ζ`): conditional on the same three inputs as the landed
`center_holdsWOP_of_deterministic`. -/
theorem center_holdsWOP_uniform_of_deterministic
    (h_center_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R A₀ : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → 0 < A₀ → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂,
    ∀ (i₀ y₀ : ℤ) (ω : Config 1),
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀
          ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z →
      ∀ (a b : ℤ) (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) a y)
          (cutSite ((k ^ 19)) b w)), IsLayeredWalk ((k ^ 19)) a b π →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        cutReduced μ t ((k ^ 19)) ω a b y w + ((B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t : ℝ) :
        EReal) →
      ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
      let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
      let o := cutSite ((k ^ 19)) i₀ y₀
      let sStar : ℝ := r * ((k : ℝ) ^ 20) ^ υ
      |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        2 * sStar ≤ (σ * ((if σ = 1 then b else a) - i') * (k ^ 19) : ℝ) →
        (∀ c : ℤ, sStar ≤ (σ * (c - i') * (k ^ 19) : ℝ) → (σ * (c - i') * (k ^ 19) : ℝ) ≤ 2 * sStar
        →
          |lineOffset t 0 (cutSite ((k ^ 19)) c (walkCutHeight ((k ^ 19)) c π) - π.getVert m₀)| ≤
            Real.log ((k : ℝ) ^ 20) ^ A₀ * scaleW μ (σ * (c - i') * (k ^ 19) : ℝ) t) →
        let OnSide := fun m : ℕ => m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - m₀) ∧
          (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ B * r
        (∀ m, OnSide m → |scaledY μ t o r (π.getVert m)| ≤ C) ∧
        (∀ m m', OnSide m → OnSide m' → m ≤ m' →
          |segmentReduced μ t ω π m m'| ≤ C * scaleR μ r t) ∧
        (∀ m m', OnSide m → OnSide m' → ∀ v : ℝ, v ≤ 1 →
          |scaledU o r (π.getVert m') - scaledU o r (π.getVert m)| ≤ v →
            |scaledY μ t o r (π.getVert m') - scaledY μ t o r (π.getVert m)| ≤
              C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ)))
    (h_whole_unprimed_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ C₀ : ℝ) (_hA₀ : 0 < A₀) (_hC₀ : 0 < C₀) (ζ : ℝ)
    (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100),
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
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2.1})
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂, ∀ i₀ y₀ : ℤ,
      3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ ≤ (i₀ * (k ^ 19) : ℝ) →
      (i₀ * (k ^ 19) : ℝ) ≤ m * (k ^ 19) - 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ →
      |(y₀ : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 →
      P {ω | shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
      ℝ))) c₁ uStar ε Cε lam i₀
            ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z ∧
          ¬ ∀ (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
          w)),
            |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 → IsLayeredWalk ((k ^ 19)) 0 m π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
            w')),
              IsLayeredWalk ((k ^ 19)) 0 m π' →
                (walkCost ω π : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w - y) ≤
                  (walkCost ω π' : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w' - y)
                  +
                    B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t) →
            ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
            let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
            let o := cutSite ((k ^ 19)) i₀ y₀
            |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
            ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
              let OnSide := fun m' : ℕ => m' ≤ π.length ∧ 0 ≤ σ * ((m' : ℤ) - m₀) ∧
                (σ * ((π.getVert m').1 - (π.getVert m₀).1) : ℝ) ≤ B * r
              (∀ m', OnSide m' → |scaledY μ t o r (π.getVert m')| ≤ C) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → m' ≤ m'' →
                |segmentReduced μ t ω π m' m''| ≤ C * scaleR μ r t) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert m'') - scaledU o r (π.getVert m')| ≤ v →
                  |scaledY μ t o r (π.getVert m'') - scaledY μ t o r (π.getVert m')| ≤
                    C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))} ≤
        ENNReal.ofReal (CD * ((k : ℝ) ^ 20) ^ (-D)) :=
  center_holdsWOP_uniform_of_deterministic_core h_center_of_shellZ_le h_whole_unprimed_holdsWOP
    h_respTilt_slope_scales_of_useful F hU P hP μ hμ

/-- (CG-CENTERU, AUD-P4d P1) Paragraph pl:3805, uniform in `ζ` (thresholds `ε₀, λ₀` before `ζ`),
conditional on the inputs of the landed `center_holdsWOP_of_inputs`. -/
theorem center_holdsWOP_uniform_of_inputs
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
    (h_compact_and_short_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ), 0
      ≤ Z →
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
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i y)|
              ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j w)|
              ≤ v →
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
              reducedCost μ t (deriv (slopeCost μ) t) ω π))
    (h_scaleR_envelopeB_rough_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T),
    ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
      c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
      scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
      envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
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
    (h_whole_unprimed_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ C₀ : ℝ) (_hA₀ : 0 < A₀) (_hC₀ : 0 < C₀) (ζ : ℝ)
    (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100),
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
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2.1})
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂, ∀ i₀ y₀ : ℤ,
      3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ ≤ (i₀ * (k ^ 19) : ℝ) →
      (i₀ * (k ^ 19) : ℝ) ≤ m * (k ^ 19) - 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ →
      |(y₀ : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 →
      P {ω | shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
      ℝ))) c₁ uStar ε Cε lam i₀
            ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z ∧
          ¬ ∀ (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
          w)),
            |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 → IsLayeredWalk ((k ^ 19)) 0 m π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
            w')),
              IsLayeredWalk ((k ^ 19)) 0 m π' →
                (walkCost ω π : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w - y) ≤
                  (walkCost ω π' : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w' - y)
                  +
                    B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t) →
            ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
            let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
            let o := cutSite ((k ^ 19)) i₀ y₀
            |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
            ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
              let OnSide := fun m' : ℕ => m' ≤ π.length ∧ 0 ≤ σ * ((m' : ℤ) - m₀) ∧
                (σ * ((π.getVert m').1 - (π.getVert m₀).1) : ℝ) ≤ B * r
              (∀ m', OnSide m' → |scaledY μ t o r (π.getVert m')| ≤ C) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → m' ≤ m'' →
                |segmentReduced μ t ω π m' m''| ≤ C * scaleR μ r t) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert m'') - scaledU o r (π.getVert m')| ≤ v →
                  |scaledY μ t o r (π.getVert m'') - scaledY μ t o r (π.getVert m')| ≤
                    C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))} ≤
        ENNReal.ofReal (CD * ((k : ℝ) ^ 20) ^ (-D)) := by
  exact center_holdsWOP_uniform_of_deterministic
    (center_of_shellZ_le_of_inputs h_joinedTests_of_shellZ_le h_displacement_iterate
      h_compact_and_short_of_shellZ_le h_scaleR_envelopeB_rough_of_useful h_scaleR_growth
      h_profileE_profileK_bounds_of_useful)
    h_whole_unprimed_holdsWOP h_respTilt_slope_scales_of_useful F hU P hP μ hμ

end FPPCurvature
