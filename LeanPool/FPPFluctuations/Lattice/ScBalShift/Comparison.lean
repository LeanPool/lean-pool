/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Penalties
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum

/-! Pathwise transfer of the physical comparison to scaled costs and derivatives. -/

public section

namespace FPPLattice

open CurvatureVariance Set
open scoped ENNReal

theorem ScStripFrame.shift_comparison (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (ξ r : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (S : Finset ℤ) (σ : ℤ) (hσ : |σ| = 1)
    (ω ω' : Config 1) (a a' : ScOfferIndex)
    (ha : a.2.1 ∈ S)
    (hmin : ∀ t : ScOfferIndex, t.2.1 ∈ S →
      b.twoOfferReal μ N φ ξ z (ω, r) a ≤ b.twoOfferReal μ N φ ξ z (ω, r) t)
    (hmin' : ∀ t : ScOfferIndex,
      b.twoOfferReal μ N φ ξ z (ω', r) a' ≤ b.twoOfferReal μ N φ ξ z (ω', r) t)
    (hgeo : ∀ i j : ℤ, ∃ p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j),
      IsStripWalk 0 N p ∧ p.IsPath ∧ (walkCost ω p : ℝ≥0∞) = stripTime 0 N ω (vtx 0 i) (vtx N j))
    (D : ℝ) (hD₀ : 0 ≤ D) (hd : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hD : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|) :
    let G := b.shiftStart μ (φ 0) (z 0 - ξ)
    let H := b.shiftStart μ (φ 0) (z 0 + ξ)
    let f := b.shiftEnd μ N (φ 1) (z 1)
    let l := (2 * ξ * b.Q) * r
    let ch := corShiftCharge 0 N S S G H f l ω
    ch ≠ ⊤ →
    (∀ (e : Bool) (i : S) (j : ℤ)
        (p : (latticeGraph 1).Walk (corVtx 0 0 i) (corVtx 0 N j)),
        p.IsPath → corWalkIn (corStripEdges 0 0 N) p →
        (((if e then G i else H i + l) + (walkCost ω p : ℝ) + f j : ℝ) : EReal) =
          corBest 0 N (↑S) (↑S) G H f l ω →
        corBest 0 N univ univ G H f l ω' ≤
          corBest 0 N (↑S) (↑S) G H f l ω + (ch : EReal) +
          ((if e then G (i + σ) - G i + f (j + σ) - f j else 0 : ℝ) : EReal)) →
    b.Q * b.twoOfferReal μ N φ ξ z (ω', r) a' ≤
      b.Q * b.twoOfferReal μ N φ ξ z (ω, r) a +
      (((σ : ℝ) * (b.Q / b.width μ)) * b.shiftGradient μ N φ ξ z a +
        2 * D * b.Q / b.width μ ^ 2 + ch.toReal) := by
  dsimp only
  intro hch hc
  let G := b.shiftStart μ (φ 0) (z 0 - ξ)
  let H := b.shiftStart μ (φ 0) (z 0 + ξ)
  let f := b.shiftEnd μ N (φ 1) (z 1)
  let l := (2 * ξ * b.Q) * r
  let ch := corShiftCharge 0 N S S G H f l ω
  let C₀ := b.shiftOffset μ N
  let M := b.Q * b.twoOfferReal μ N φ ξ z (ω, r) a
  let M' := b.Q * b.twoOfferReal μ N φ ξ z (ω', r) a'
  let Δ := if a.1 then G (a.2.1 + σ) - G a.2.1 + f (a.2.2 + σ) - f a.2.2 else 0
  have eq_best (ω₀ : Config 1) (I : Set ℤ) (u : ScOfferIndex) (hu : u.2.1 ∈ I)
      (hm : ∀ t : ScOfferIndex, t.2.1 ∈ I →
        b.twoOfferReal μ N φ ξ z (ω₀, r) u ≤ b.twoOfferReal μ N φ ξ z (ω₀, r) t) :
      corBest 0 N I I G H f l ω₀ =
        ((b.Q * b.twoOfferReal μ N φ ξ z (ω₀, r) u + C₀ : ℝ) : EReal) := by
    have he := sc_shift_corBest_eq_of_minimizer N (by exact_mod_cast hN) I G H f l ω₀ u hu
      (fun t ht => by
        rw [b.twoOfferReal_physical μ N φ ξ z (ω₀, r) u,
          b.twoOfferReal_physical μ N φ ξ z (ω₀, r) t]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hm t ht) b.hQ.le) _)
    rw [he, b.twoOfferReal_physical μ N φ ξ z (ω₀, r) u]
  have hM : corBest 0 N (↑S) (↑S) G H f l ω = ((M + C₀ : ℝ) : EReal) :=
    eq_best ω (↑S) a ha hmin
  have hM' : corBest 0 N univ univ G H f l ω' = ((M' + C₀ : ℝ) : EReal) :=
    eq_best ω' univ a' (mem_univ _) (fun t _ => hmin' t)
  obtain ⟨p, hp, hpath, hcost⟩ := hgeo a.2.1 a.2.2
  have he (n j : ℤ) : corVtx 0 n j = vtx n j := by simp only [corVtx, zero_mul, sub_zero]
  let q := p.copy (he 0 a.2.1).symm (he N a.2.2).symm
  have hqPath : q.IsPath := by simpa only [q, SimpleGraph.Walk.isPath_copy] using hpath
  have hqStrip : corWalkIn (corStripEdges 0 0 N) q := by
    unfold corWalkIn q
    rw [corStripEdges_zero, SimpleGraph.Walk.darts_copy]
    exact hp
  have hqCost : (walkCost ω q : ℝ) =
      (corTime 0 0 N ω (corVtx 0 0 a.2.1) (corVtx 0 N a.2.2)).toReal := by
    dsimp only [q]
    rw [CurvatureVariance.Infra.Geodesics.walkCost_copy, corTime_zero_chart, he, he,
      ← hcost, ENNReal.coe_toReal]
  have hEq : (((if a.1 then G a.2.1 else H a.2.1 + l) +
      (walkCost ω q : ℝ) + f a.2.2 : ℝ) : EReal) = corBest 0 N (↑S) (↑S) G H f l ω := by
    rw [hM, hqCost, b.twoOfferReal_physical μ N φ ξ z (ω, r) a]
  have hh := hc a.1 ⟨a.2.1, ha⟩ a.2.2 q hqPath hqStrip hEq
  change corBest 0 N univ univ G H f l ω' ≤
    corBest 0 N (↑S) (↑S) G H f l ω + (ch : EReal) + (Δ : EReal) at hh
  rw [hM, hM', ← EReal.coe_ennreal_toReal (show ch ≠ ⊤ from hch),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  have hdelt := b.shift_delta_le_gradient μ N φ ξ z hD₀ σ hσ a (hd := hd) (hD := hD)
  change Δ ≤ _ at hdelt
  change M' ≤ M + (_ + ch.toReal)
  linarith only [hh, hdelt]

end FPPLattice
