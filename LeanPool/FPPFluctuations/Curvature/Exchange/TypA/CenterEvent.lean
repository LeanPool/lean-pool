/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Center
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Shell
import LeanPool.FPPFluctuations.Curvature.Identity.Center.UniformFin
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop

/-! The measurable centre events for the original samples in pl:4681–4683. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Under the uniform test thresholds, the centre conclusion has a measurable good event at
each of the retained sites and radii, with the original overwhelming-probability bound. -/
theorem typA_center_event (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Z : ℝ, 0 ≤ Z →
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧ ∃ k₀ : ℕ,
    ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m →
      pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3) →
      ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4), ∀ (d : ℕ) (o : Site),
      3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h₀ / 32) ≤ ((o.1 : ℝ) * (k ^ 19)) →
      ((o.1 : ℝ) * (k ^ 19)) ≤ pr.m * (k ^ 19) - 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h₀
      / 32) →
      |(o.2 * d : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 →
      let N := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
      let r := (2 : ℝ) ^ j * (k ^ 19 : ℕ)
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (CD * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        (∀ J, levelMin μ t (k ^ 19) pr J (primaryField ω) ≠ ⊤) →
        ShellTestOn μ t (k ^ 19) d N c₁ uStar ε Cε lam Z r (fun _ => True) o ω →
        CenterBound μ t (k ^ 19) d pr o r C ω := by
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨ε₀, hε₀, hCenter⟩ := center_holdsWOP_uniform F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, hCenter⟩ := hCenter ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam' h₀ hh₀ hh₀' Z hZ
  obtain ⟨C, hC, hCenter⟩ := hCenter lam hlam hlam' (h₀ / 100) (by positivity) (by linarith)
    (h₀ / 8) (h₀ / 4) (h₀ / 32) (by positivity) (by linarith) (by linarith) (by positivity)
    (by linarith) 10 Z 1 (by norm_num) hZ zero_lt_one
  refine ⟨2 * C, by positivity, ?_⟩
  intro D hD
  obtain ⟨CD, hCD, k₀, hCenter⟩ := hCenter D hD
  refine ⟨CD, hCD, max 1 k₀, ?_⟩
  intro k hk t ht x hx pr hq hm₁ hm₂ hy j hj d o hlo hhi ho
  have H := hCenter k ((le_max_right ..).trans hk) t ht x hx pr.m hm₁ hm₂ j hj o.1 (o.2 * d)
  have hlo' : 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h₀ / 32) ≤
      ((o.1 : ℤ) * (k ^ 19) : ℝ) := by simpa only [Int.cast_natCast] using hlo
  have hhi' : ((o.1 : ℤ) * (k ^ 19) : ℝ) ≤
      pr.m * (k ^ 19) - 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h₀ / 32) := by
    simpa only [Int.cast_natCast] using hhi
  have ho' : |((o.2 * d : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 := by
    simpa only [Int.cast_mul, Int.cast_natCast] using ho
  specialize H hlo' hhi' ho'
  obtain ⟨A, hA, hprob, hsub⟩ := repair_measurableWitness P (by simpa only [compl_compl] using H :
    P ({ω | _}ᶜ)ᶜ ≤ ENNReal.ofReal (CD * ((k : ℝ) ^ 20) ^ (-D)))
  let hp := measurePreserving_primaryField F hP
  refine ⟨primaryField ⁻¹' A, hp.measurable hA, ?_, ?_⟩
  · rw [← preimage_compl, hp.measure_preimage hA.compl.nullMeasurableSet]
    exact hprob
  · intro ω hω hfin hShell
    have Hgood := hsub hω
    let L := k ^ 19
    let n : ℝ := (k : ℝ) ^ 20
    have hk₁ : 1 ≤ k := (le_max_left ..).trans hk
    have hL : 1 ≤ L := one_le_pow₀ hk₁
    have hLR : 0 < (L : ℝ) := by positivity
    have hN : (L : ℝ) ≤ 4 * n ^ (101 / 100 : ℝ) := by
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
      have hn : 1 ≤ n := one_le_pow₀ hkR
      calc
        _ ≤ n := by simpa only [L, n, Nat.cast_pow] using pow_le_pow_right₀ hkR (by decide : 19 ≤
        20)
        _ ≤ n ^ (101 / 100 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one n]
          exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
    have hShellZ := typA_shellZ_of_shellTestOn μ t L d _ c₁ uStar ε Cε lam Z _
      o ω (by omega) hN (by positivity) hZ hShell
    apply typA_centerBound_of_sides μ t _ C L d pr o ω hL (by positivity) hC
      (kernelPrice_eq_tangentLine F hU P hP μ hμ t (ht.trans (by norm_num))) hfin
    intro J y w π hJy hπ hcost m₀ i' hm₀ hi' hu hy'
    have hImp := not_and.mp Hgood (by simpa only [L, n, Nat.cast_pow, Int.cast_natCast] using
    hShellZ)
    push Not at hImp
    have hcost' : ∀ (w' : ℤ)
        (π' : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m w')),
        IsLayeredWalk L 0 pr.m π' →
        (walkCost (primaryField ω) π : ℝ) -
          (deriv (slopeCost μ) t + x / scaleR μ ((k : ℝ) ^ 20) t) * (w - y) ≤
        (walkCost (primaryField ω) π' : ℝ) -
          (deriv (slopeCost μ) t + x / scaleR μ ((k : ℝ) ^ 20) t) * (w' - y) +
            10 * scaleR μ ((2 : ℝ) ^ j * (k : ℝ) ^ 19) t := by
      simpa only [hq, respTilt, Nat.cast_pow] using hcost
    have hi'' : (π.getVert m₀).1 = i' * (k : ℤ) ^ 19 := by exact_mod_cast hi'
    have hU' : |scaledU (cutSite L o.1 (o.2 * d)) ((2 : ℝ) ^ j * (k : ℝ) ^ 19) (π.getVert m₀)| ≤ 1
    := by
      simpa only [siteVertex, Nat.cast_pow] using hu
    have hY' : |scaledY μ t (cutSite L o.1 (o.2 * d)) ((2 : ℝ) ^ j * (k : ℝ) ^ 19) (π.getVert m₀)| ≤
    1 := by
      simpa only [siteVertex, Nat.cast_pow] using hy'
    simpa only [L, siteVertex, Nat.cast_pow] using
      hImp y w π (hy J y hJy) hπ hcost' m₀ i' hm₀ hi'' hU' hY'

end FPPCurvature
