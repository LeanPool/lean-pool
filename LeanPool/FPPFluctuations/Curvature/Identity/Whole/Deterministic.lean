/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Canonical
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.VisitBounds
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Deterministic l:whole from interval tests, angular separation and contraction. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Uniform deterministic bounds in units of the test slope. -/
theorem whole_walk_of_budgets (μ : PtNorm 1) {c u v ε p K g ρ C l₀ : ℝ}
    (hc : 0 < c) (hε₀ : 0 < ε) (hε : ε < 1) (hp : 1 ≤ p) (hK : 0 < K)
    (hg : 0 < g) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧
    ∀ (t h T z s₀ S J : ℝ) (L : ℕ) (a b x y : ℤ) (ω : Config 1)
      (π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y)),
      2 ≤ L → a < b → l₀ ≤ L → (L : ℝ) ≤ s₀ → 0 ≤ S → 1 ≤ J →
      h = (x : ℝ) - t * (a * L) → IsLayeredWalk L a b π →
      IntervalTests μ t h L a b c u ε T z ω →
      (∀ (w : ℤ) (q : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b w)),
        IsLayeredWalk L a b q → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω q + S) →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ J * scaleR μ ((b - a) * L) t →
      (∀ w ∈ π.support, |lineOffset t h w| ≤ J * scaleW μ ((b - a) * L) t) →
      (∀ l : ℝ, (L : ℝ) ≤ l → ∀ w ∈ π.support, ∀ w' ∈ π.support,
        testError μ t h T z ((b - a) * L) l w w' ≤ J * scaleR μ l t) →
      (∀ l : ℝ, s₀ ≤ l → S ≤ J * scaleR μ l t) →
      4 * J * scaleR μ ((b - a) * L) t < (1 - ε) * g * L →
      (∀ l w : ℝ, 0 < l → min u v * l ≤ |w| → g * l ≤ profileK μ t l w) →
      (∀ l : ℝ, 1 ≤ l → ∀ w : ℝ,
        profileK μ t l w ≤ K * (1 + |w| / scaleW μ l t) ^ p * scaleR μ l t) →
      (∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ d : ℝ,
        0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ d → |w₁| ≤ v * l → |w₂| ≤ v * l →
        (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ →
        (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
        A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + d →
        |w₁| / scaleW μ l t ≤ ρ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
          C * (1 + (d + E₁ + E₂ + E₃) / scaleR μ l t)) →
      (∀ m n : ℕ, m ≤ n → n ≤ π.length →
        (π.getVert m).1 ∈ Set.range (fun i : ℤ => i * (L : ℤ)) →
        (π.getVert n).1 ∈ Set.range (fun i : ℤ => i * (L : ℤ)) →
        s₀ ≤ ((π.getVert n).1 - (π.getVert m).1 : ℤ) →
        let l : ℝ := ((π.getVert n).1 - (π.getVert m).1 : ℤ)
        |lineOffset t 0 (π.getVert n - π.getVert m)| ≤ (D * J ^ p) * scaleW μ l t ∧
        |segmentReduced μ t ω π m n| ≤ (D * J ^ p) * scaleR μ l t) ∧
      (s₀ = L → ∀ i : ℤ, a ≤ i → i < b → ∀ w ∈ π.support,
        i * (L : ℤ) ≤ w.1 → w.1 ≤ (i + 1) * (L : ℤ) →
        |lineOffset t 0 (w - cutSite L i (walkCutHeight L i π))| ≤
          (D * J ^ p) * scaleW μ L t) ∧
      (∀ w ∈ π.support, |lineOffset t h w| ≤ (D * J ^ p) * scaleW μ ((b - a) * L) t) := by
  let U := max 6 (6 * C / (1 - ρ))
  let B := (1 + ε) * K * (1 + U) ^ p + 2
  let D := 1 + 3 * ((B + 3) / c) + 3 * (B + 2)
  have hU : 0 < U := (by norm_num : (0 : ℝ) < 6).trans_le (le_max_left ..)
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro t h T z s₀ S J L a b x y ω π hL hab hl₀ hs₀ hS hJ _hh hπ
    htests hslack htotal hheight herr hSQ hsmall hgap hprofile hiterate
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  have hJ₀ := zero_lt_one.trans_le hJ
  have hJp : J ≤ J ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hJ hp
  have hsmall' : (J + 3 * J) * scaleR μ ((b - a) * L) t < (1 - ε) * g * L := by
    rw [show J + 3 * J = 4 * J by ring]
    exact hsmall
  have hslope := whole_cut_small_slope hL hab hε hc hJ₀.le hJ₀.le hg htests π hπ
    htotal (fun l hl _ => herr l hl) hgap hsmall'
  let m := ⌈s₀ / (L : ℝ)⌉
  have hle (i j : ℤ) : m ≤ j - i ↔ s₀ ≤ ((j : ℝ) - i) * L := by
    rw [Int.ceil_le, div_le_iff₀ hL₀, Int.cast_sub]
  have hdisp := whole_canonical_displacements hL hab hl₀ hS hJ₀.le hJ₀.le hρ hρ'
    hC.le htests π hπ hslack hheight herr hslope
    (fun i j h => hSQ _ ((hle i j).mp h)) hiterate
  have hnorm : max (6 * J) (C * (1 + J + 4 * J) / (1 - ρ)) ≤ U * J := by
    apply max_le (mul_le_mul_of_nonneg_right (le_max_left ..) hJ₀.le)
    calc
      _ ≤ C * (6 * J) / (1 - ρ) := by gcongr; linarith only [hJ]
      _ = (6 * C / (1 - ρ)) * J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hJ₀.le
  have hcut (i j : ℤ) (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b) (hs : s₀ ≤ ((j : ℝ) - i) * L) :
      cutReduced μ t L ω i j (walkCutHeight L i π) (walkCutHeight L j π) + (S : EReal) ≤
        ((B * J ^ p * scaleR μ ((j - i) * L) t : ℝ) : EReal) := by
    let l := ((j : ℝ) - i) * L
    let w := lineOffset t 0 (cutSite L j (walkCutHeight L j π) - cutSite L i (walkCutHeight L i π))
    let Q := scaleR μ l t
    have hl := hs₀.trans hs
    have hl₀' := hL₀.trans_le hl
    have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hl₀' t).1
    have hup := htests.2.2 i j hai hij hjb _ _
      ((hslope i j hai hij hjb).trans (mul_le_mul_of_nonneg_right (min_le_left ..) hl₀'.le))
    have hbounding := (hdisp i j hai hij hjb ((hle i j).mpr hs)).trans hnorm
    have hprof := (hprofile l (hL₁.trans hl) w).trans (show _ ≤ K * ((1 + U) * J) ^ p * Q by
      have hh : 1 + |w| / scaleW μ l t ≤ (1 + U) * J := by
        change |w| / scaleW μ l t ≤ U * J at hbounding
        linarith only [hbounding, hJ, show (1 + U) * J = J + U * J by ring]
      gcongr
      exact add_nonneg zero_le_one (div_nonneg (abs_nonneg _) (sq_nonneg _)))
    rw [Real.mul_rpow (by positivity) hJ₀.le] at hprof
    have he := herr l hl _ (compact_walkCutHeight_mem_support (by omega : 1 ≤ L) hai
      (hij.le.trans hjb) π hπ) _ (compact_walkCutHeight_mem_support (by omega : 1 ≤ L)
      (hai.trans hij.le) hjb π hπ)
    refine (add_le_add_left hup (S : EReal)).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    change (1 + ε) * profileK μ t l w + _ + S ≤ B * J ^ p * Q
    have hjp := mul_le_mul_of_nonneg_right hJp hQ.le
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_left hprof (by positivity : 0 ≤ 1 + ε),
      he, hSQ l hs, hjp]
  obtain ⟨hb₁, hb₂⟩ := whole_visit_bounds_of_cut_upper hL hab hs₀ hc
    (show 0 ≤ B * J ^ p by positivity) hJ₀.le htests π hπ hslack (fun l hl _ => herr l hl) hcut
  have hwidth : 3 * ((B * J ^ p + 3 * J) / c) ≤ D * J ^ p := by
    calc
      _ ≤ 3 * ((B * J ^ p + 3 * J ^ p) / c) := by gcongr
      _ = (3 * ((B + 3) / c)) * J ^ p := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hnonneg : 0 ≤ 3 * (B + 2) := by positivity
        dsimp [D]
        linarith only [hnonneg]
  have hcost : 3 * (B * J ^ p + 2 * J) ≤ D * J ^ p := by
    calc
      _ ≤ 3 * (B * J ^ p + 2 * J ^ p) := by gcongr
      _ = (3 * (B + 2)) * J ^ p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by dsimp [D]; linarith only [show 0 ≤ 3 * ((B + 3) / c) by positivity]) (by positivity)
  have hfull : J ≤ D * J ^ p :=
    hJp.trans (le_mul_of_one_le_left (by positivity)
      (by dsimp [D]; have h₁ : 0 ≤ 3 * ((B + 3) / c) := by positivity
          have h₂ : 0 ≤ 3 * (B + 2) := by positivity
          linarith only [h₁, h₂]))
  refine ⟨?_, ?_, fun w hw => (hheight w hw).trans (mul_le_mul_of_nonneg_right hfull (sq_nonneg _))⟩
  · intro i j hij hj hi hj' hs
    refine ⟨(hb₁ i j hij hj hi hj' hs).1.trans (mul_le_mul_of_nonneg_right hwidth (sq_nonneg _)),
      ?_⟩
    exact (hb₁ i j hij hj hi hj' hs).2.trans (mul_le_mul_of_nonneg_right hcost
      (FPPLattice.Provider.scaleR_spec μ (hL₀.trans_le (hs₀.trans hs)) t).1.le)
  · intro hs i hai hib w hw hlo hhi
    exact (hb₂ hs i hai hib w hw hlo hhi).trans (mul_le_mul_of_nonneg_right hwidth (sq_nonneg _))

end FPPCurvature
