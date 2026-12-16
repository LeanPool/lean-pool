/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.CutBounds
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Backward displacement iteration on canonical cut sites. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Apply the half-length estimate in both orders to the two consecutive cut costs. -/
theorem whole_cut_half_estimate
    {μ : PtNorm 1} {t h c u v ε T z S E J B ρ C : ℝ} {ω : Config 1}
    {L : ℕ} {a b x y : ℤ}
    (hL : 2 ≤ L) (hab : a < b) (hS : 0 ≤ S) (hE : 0 ≤ E) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (htest : IntervalTests μ t h L a b c u ε T z ω)
    (π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y))
    (hπ : IsLayeredWalk L a b π)
    (hslack : ∀ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b w)),
      IsLayeredWalk L a b p → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p + S)
    {i j k : ℤ} (hai : a ≤ i) (hij : i < j) (hjk : j < k) (hkb : k ≤ b)
    (heq : j - i = k - j)
    (herr : ∀ l : ℝ, (L : ℝ) ≤ l → ∀ p q : Vertex 1, p ∈ π.support → q ∈ π.support →
      testError μ t h T z ((b - a) * L) l p q ≤ E * scaleR μ l t)
    (hQ2 : scaleR μ (2 * ((j - i) * L)) t ≤ J * scaleR μ ((j - i) * L) t)
    (hSQ : S ≤ B * scaleR μ ((j - i) * L) t)
    (hiterate : ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ d : ℝ,
      0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ d →
      |w₁| ≤ v * ((j - i) * L) → |w₂| ≤ v * ((j - i) * L) →
      (1 - ε) * profileK μ t ((j - i) * L) w₁ - E₁ ≤ A₁ →
      (1 - ε) * profileK μ t ((j - i) * L) w₂ - E₂ ≤ A₂ →
      A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * ((j - i) * L)) (w₁ + w₂) + E₃ + d →
      |w₁| / scaleW μ ((j - i) * L) t ≤
        ρ * (|w₁ + w₂| / scaleW μ (2 * ((j - i) * L)) t) +
          C * (1 + (d + E₁ + E₂ + E₃) / scaleR μ ((j - i) * L) t)) :
    let l := ((j : ℝ) - i) * L
    let V := fun d : ℤ => cutSite L d (walkCutHeight L d π)
    let w₁ := lineOffset t 0 (V j - V i)
    let w₂ := lineOffset t 0 (V k - V j)
    let w := lineOffset t 0 (V k - V i)
    |w₁| ≤ v * l → |w₂| ≤ v * l → |w| ≤ u * (2 * l) →
    max (|w₁| / scaleW μ l t) (|w₂| / scaleW μ l t) ≤
      ρ * (|w| / scaleW μ (2 * l) t) + C * (1 + B + (2 + J) * E) := by
  dsimp only
  intro hw₁ hw₂ hw
  let l := ((j : ℝ) - i) * L
  let V := fun d : ℤ => cutSite L d (walkCutHeight L d π)
  let w₁ := lineOffset t 0 (V j - V i)
  let w₂ := lineOffset t 0 (V k - V j)
  let w := lineOffset t 0 (V k - V i)
  let Q := scaleR μ l t
  have hL₁ : 1 ≤ L := by omega
  have hl : (L : ℝ) ≤ l := by
    apply le_mul_of_one_le_left (by positivity)
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + i ≤ j by omega))
  have hl₀ : 0 < l := (show (0 : ℝ) < L by positivity).trans_le hl
  have hl₂ : (L : ℝ) ≤ 2 * l := by linarith only [hl, hl₀]
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hl₀ t).1
  have hlen₁ : ((k : ℝ) - j) * L = l := by
    have hh : (j : ℝ) - i = k - j := by exact_mod_cast heq
    dsimp [l]
    rw [hh]
  have hlen₂ : ((k : ℝ) - i) * L = 2 * l := by
    have hh : (j : ℝ) - i = k - j := by exact_mod_cast heq
    dsimp [l]
    rw [show (k : ℝ) - i = (j - i) + (j - i) by linarith only [hh], add_mul, two_mul]
  have hsum : w₁ + w₂ = w := by
    dsimp [w₁, w₂, w]
    rw [← lineOffset_sub t 0 (V i) (V j), ← lineOffset_sub t 0 (V j) (V k),
      ← lineOffset_sub t 0 (V i) (V k)]
    ring
  have hV (d : ℤ) (ha : a ≤ d) (hb : d ≤ b) : V d ∈ π.support :=
    compact_walkCutHeight_mem_support hL₁ ha hb π hπ
  have hi := hV i hai (hij.le.trans (hjk.le.trans hkb))
  have hj := hV j (hai.trans hij.le) (hjk.le.trans hkb)
  have hk := hV k (hai.trans (hij.le.trans hjk.le)) hkb
  have hA₁ := compact_cutReduced_eq_real hL hij μ t ω (walkCutHeight L i π) (walkCutHeight L j π)
  have hA₂ := compact_cutReduced_eq_real hL hjk μ t ω (walkCutHeight L j π) (walkCutHeight L k π)
  have hA := compact_cutReduced_eq_real hL (hij.trans hjk) μ t ω (walkCutHeight L i π)
    (walkCutHeight L k π)
  have hfull := compact_cutReduced_eq_real hL hab μ t ω x y
  have hbudget := compact_cut_costs_add_le hL₁ hai hij.le hjk.le hkb π hπ hfull hA₁ hA₂ hA
    (whole_le_cutReduced_add hslack hfull)
  have hlo₁ := htest.2.1 i j hai hij (hjk.le.trans hkb) (walkCutHeight L i π) (walkCutHeight L j π)
  have hlo₂ := htest.2.1 j k (hai.trans hij.le) hjk hkb (walkCutHeight L j π) (walkCutHeight L k π)
  have hup := htest.2.2 i k hai (hij.trans hjk) hkb (walkCutHeight L i π) (walkCutHeight L k π)
    (by simpa only [hlen₂] using hw)
  rw [hA₁, EReal.coe_le_coe_iff] at hlo₁
  rw [hA₂, EReal.coe_le_coe_iff, hlen₁] at hlo₂
  rw [hA, EReal.coe_le_coe_iff, hlen₂] at hup
  have he₁ := herr l hl _ _ hi hj
  have he₂ := herr l hl _ _ hj hk
  have he₃ := (herr (2 * l) hl₂ _ _ hi hk).trans (mul_le_mul_of_nonneg_left hQ2 hE)
  have h₁ := (sub_le_sub_left he₁ _).trans hlo₁
  have h₂ := (sub_le_sub_left he₂ _).trans hlo₂
  have h₃ := hbudget.trans (add_le_add_left (hup.trans (add_le_add_right he₃ _)) S)
  have hnorm : (S + E * Q + E * Q + E * (J * Q)) / Q ≤ B + (2 + J) * E := by
    apply (div_le_iff₀ hQ).mpr
    calc
      _ ≤ B * Q + E * Q + E * Q + E * (J * Q) := by gcongr
      _ = _ := by ring
  change max (|w₁| / scaleW μ l t) (|w₂| / scaleW μ l t) ≤ _
  apply max_le
  · have hh := hiterate w₁ w₂ _ _ (E * Q) (E * Q) (E * (J * Q)) S
      (by positivity) (by positivity) (by positivity) hS hw₁ hw₂ h₁ h₂ (by rwa [hsum])
    rw [hsum] at hh
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hnorm hC])
  · have hh := hiterate w₂ w₁ _ _ (E * Q) (E * Q) (E * (J * Q)) S
      (by positivity) (by positivity) (by positivity) hS hw₂ hw₁ h₂ h₁
      (by rwa [add_comm w₂ w₁, hsum, add_comm])
    rw [add_comm w₂ w₁, hsum] at hh
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hnorm hC])

end FPPCurvature
