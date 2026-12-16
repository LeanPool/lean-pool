/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.CenterEvent
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Input
import LeanPool.FPPFluctuations.Curvature.Marks.Good.Scales
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop

/-! A single centre event covers all retained sites and radii of one sample. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The uniform centre estimate, with the site and radius union taken before lifting to pairs. -/
theorem typA_center_simultaneous (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Z : ℝ, 0 ≤ Z →
    ∃ C : ℝ, 0 < C ∧ ∃ CD : ℝ, 0 < CD ∧ ∃ k₀ : ℕ,
    ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m →
      pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3) →
      let L := k ^ 19
      let n : ℝ := (k : ℝ) ^ 20
      let d := respShift μ k t
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (CD * n ^ (-100 : ℝ)) ∧ ∀ ω ∈ G,
        ∀ o ∈ siteSet h₀ (k ^ 20) L d pr.m,
        ∀ j ∈ radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4),
        (∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊤) →
        ShellTestOn μ t L d (4 * n ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam Z
          ((2 : ℝ) ^ j * L) (fun _ => True) o ω →
        CenterBound μ t L d pr o ((2 : ℝ) ^ j * L) C ω := by
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨ε₀, hε₀, he⟩ := typA_center_event F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, he⟩ := he ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam' h₀ hh₀ hh₀' Z hZ
  obtain ⟨C, hC, he⟩ := he lam hlam hlam' h₀ hh₀ hh₀' Z hZ
  obtain ⟨CD, hCD, kc, he⟩ := he 105 (by norm_num)
  obtain ⟨km, hmargins⟩ := good_window_margins hh₀
  refine ⟨C, hC, 12 * CD, by positivity, 1 + kc + km, ?_⟩
  intro k hk t ht x hx pr hq hm₁ hm₂ hStarts
  dsimp only
  let L := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  let d := respShift μ k t
  let O := siteSet h₀ (k ^ 20) L d pr.m
  let I := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
  have hk₁ : 1 ≤ k := by omega
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  have hm : pr.m ≤ 2 * k ^ 20 :=
    hm₂.le.trans (Nat.mul_le_mul_left 2 (repair_respLayers_le hk₁ (by linarith)))
  have hO : (O.card : ℝ) ≤ 6 * n ^ 4 := by
    simpa only [O, n, Nat.cast_pow] using typA_siteSet_card_le (n := k ^ 20) (one_le_pow₀ hk₁) hm
  have hI : (I.card : ℝ) ≤ 2 * n := by
    have H : (I.card : ℝ) ≤ ((Finset.range (k ^ 20 + 1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at H
    linarith only [H, hn]
  have hcard : ((O ×ˢ I).card : ℝ) ≤ 12 * n ^ (5 : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul, Real.rpow_ofNat]
    calc
      _ ≤ (6 * n ^ 4) * (2 * n) := mul_le_mul hO hI (by positivity) (by positivity)
      _ = _ := by ring
  let A (q : Site × ℕ) : Set RSample :=
    {ω | (∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊤) →
      ShellTestOn μ t L d (4 * n ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam Z
        ((2 : ℝ) ^ q.2 * L) (fun _ => True) q.1 ω →
      CenterBound μ t L d pr q.1 ((2 : ℝ) ^ q.2 * L) C ω}
  have hEach : ∀ q ∈ O ×ˢ I, sampleLaw F (A q)ᶜ ≤ ENNReal.ofReal (CD * n ^ (-105 : ℝ)) := by
    intro ⟨o,j⟩ h
    obtain ⟨ho, hj⟩ := Finset.mem_product.mp h
    obtain ⟨hleft, hright⟩ := hmargins k (by omega) ho j hj
    have hs := good_site_bounds ho
    have hlo : 3 * ((2 : ℝ) ^ j * (k : ℝ) ^ 19) * n ^ (h₀ / 32) ≤ (o.1 : ℝ) * (k : ℝ) ^ 19 := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using hleft
    have hhi : (o.1 : ℝ) * (k : ℝ) ^ 19 ≤
        pr.m * (k : ℝ) ^ 19 - 3 * ((2 : ℝ) ^ j * (k : ℝ) ^ 19) * n ^ (h₀ / 32) := by
      rw [Nat.cast_mul, Nat.cast_sub hs.1.le, sub_mul, Nat.cast_pow] at hright
      exact le_sub_comm.mp hright
    have hheight : |(o.2 * d : ℝ)| ≤ n ^ 3 := by
      have hh : |(o.2 * d : ℝ)| ≤ n ^ 3 / 2 := by simpa only [n, Nat.cast_pow] using hs.2.2.2
      exact hh.trans (by linarith only [pow_nonneg (zero_le_one.trans hn) 3])
    obtain ⟨V, _, hv, hV⟩ := he k (by omega) t ht x hx pr hq hm₁ hm₂ hStarts
      j hj d o hlo hhi hheight
    have hsub : V ⊆ A (o,j) := fun _ hω => hV _ hω
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans hv
  obtain ⟨G, hG, htail, hA⟩ := repair_measurableWitness_biInter_finset
    (P := sampleLaw F) (E := A) (D := 100) (zero_lt_one.trans_le hn) hCD.le hcard
      (by simpa only [show -(100 + 5 : ℝ) = -105 by norm_num] using hEach)
  exact ⟨G, hG, htail, fun ω hω o ho j hj => hA ω hω (o,j) (Finset.mem_product.mpr ⟨ho,hj⟩)⟩

end FPPCurvature
