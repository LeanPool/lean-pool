/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Indexed
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Portion

/-! Ordering the two pieces of the dyadic portion along the original walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Two canonical transitions farther out on one side of the visit give the two half-portions
in the original walk orientation. Only the half incident to the arbitrary visit needs
one layer of padding. -/
theorem center_dyadic_halves {L : ℕ} (hL : 1 ≤ L) {a b y w : ℤ}
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    (π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hπ : IsLayeredWalk L a b π) {c₀ c₁ c₂ z₀ z₁ z₂ : ℤ}
    {m₀ m₁ m₂ : ℕ} (hm₀ : m₀ ≤ π.length) (hm₁ : m₁ ≤ π.length) (hm₂ : m₂ ≤ π.length)
    (hv₀ : π.getVert m₀ = cutSite L c₀ z₀) (hv₁ : π.getVert m₁ = cutSite L c₁ z₁)
    (hv₂ : π.getVert m₂ = cutSite L c₂ z₂)
    (hbefore₁ : ∀ j < m₁, (π.getVert j).1 ≤ c₁ * L)
    (hafter₁ : ∀ j, m₁ ≤ j → j ≤ π.length → c₁ * L ≤ (π.getVert j).1)
    (hbefore₂ : ∀ j < m₂, (π.getVert j).1 ≤ c₂ * L)
    (hafter₂ : ∀ j, m₂ ≤ j → j ≤ π.length → c₂ * L ≤ (π.getVert j).1)
    (S : ℝ) (hslack : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
      cutReduced μ t L ω a b y w + (S : EReal)) (reverse : Bool) :
    let i := if reverse then c₂ else c₀
    let k := if reverse then c₀ else c₂
    let z := if reverse then z₂ else z₀
    let z' := if reverse then z₀ else z₂
    a ≤ i → i < c₁ → c₁ < k → k ≤ b →
    ∃ (p : (latticeGraph 1).Walk (cutSite L i z) (cutSite L c₁ z₁))
      (q : (latticeGraph 1).Walk (cutSite L c₁ z₁) (cutSite L k z')),
      IsLayeredWalk L (if reverse then i else i - 1) c₁ p ∧
      IsLayeredWalk L c₁ (if reverse then k + 1 else k) q ∧
      ((reducedCost μ t (deriv (slopeCost μ) t) ω p +
        reducedCost μ t (deriv (slopeCost μ) t) ω q : ℝ) : EReal) ≤
          cutReduced μ t L ω i k z z' + (S : EReal) := by
  dsimp only
  intro ha hi hk hb
  let i := if reverse then c₂ else c₀
  let k := if reverse then c₀ else c₂
  let im := if reverse then m₂ else m₀
  let km := if reverse then m₀ else m₂
  let z := if reverse then z₂ else z₀
  let z' := if reverse then z₀ else z₂
  have hLZ : 0 < (L : ℤ) := by omega
  have hiV : π.getVert im = cutSite L i z := by cases reverse <;> assumption
  have hkV : π.getVert km = cutSite L k z' := by cases reverse <;> assumption
  have himLen : im ≤ π.length := by cases reverse <;> assumption
  have hkmLen : km ≤ π.length := by cases reverse <;> assumption
  have hiCol : (π.getVert im).1 = i * (L : ℤ) := congrArg Prod.fst hiV
  have hmidCol : (π.getVert m₁).1 = c₁ * (L : ℤ) := congrArg Prod.fst hv₁
  have hkCol : (π.getVert km).1 = k * (L : ℤ) := congrArg Prod.fst hkV
  have him : im ≤ m₁ := by
    by_contra! h
    have hh := hafter₁ im h.le himLen
    rw [hiCol] at hh
    exact (mul_lt_mul_of_pos_right hi hLZ).not_ge hh
  have hkm : m₁ ≤ km := by
    by_contra! h
    have hh := hbefore₁ km h
    rw [hkCol] at hh
    exact (mul_lt_mul_of_pos_right hk hLZ).not_ge hh
  have hmidUpper (j : ℕ) (hj : j ≤ m₁) : (π.getVert j).1 ≤ c₁ * (L : ℤ) := by
    rcases hj.eq_or_lt with rfl | hj
    · exact hmidCol.le
    · exact hbefore₁ j hj
  have hiLower : (!reverse) = false → ∀ u, im ≤ u → u ≤ m₁ → i * (L : ℤ) ≤ (π.getVert u).1 := by
    cases reverse
    · simp
    · intro _ u hu hu'
      exact hafter₂ u hu (hu'.trans hm₁)
  have hkUpper : reverse = false → ∀ u, m₁ ≤ u → u ≤ km → (π.getVert u).1 ≤ k * (L : ℤ) := by
    cases reverse
    · intro _ u _ hu
      rcases hu.eq_or_lt with hu | hu
      · rw [hu, hkCol]
      · exact hbefore₂ u hu
    · simp
  have hleft := center_indexed_layers hL π hπ him hiCol hmidCol (!reverse) false hiLower
    (fun _ u _ hu => hmidUpper u hu)
  have hright := center_indexed_layers hL π hπ hkm hmidCol hkCol false reverse
    (fun _ u hu hu' => hafter₁ u hu (hu'.trans hkmLen)) hkUpper
  have hleft' : IsLayeredWalk L (if reverse then i else i - 1) c₁
      ((π.drop im).take (m₁ - im)) := by cases reverse <;> exact hleft
  have hright' : IsLayeredWalk L c₁ (if reverse then k + 1 else k)
      ((π.drop m₁).take (km - m₁)) := by cases reverse <;> exact hright
  obtain ⟨p, hp, hpCost⟩ := center_indexed_walk μ t ω π him hiV hv₁ hleft'
  obtain ⟨q, hq, hqCost⟩ := center_indexed_walk μ t ω π hkm hv₁ hkV hright'
  refine ⟨p, q, hp, hq, ?_⟩
  rw [hpCost, hqCost, center_indexed_split μ t ω π him hkm]
  exact
    center_indexed_portion_slack hL ha (hi.trans hk) hb μ t ω π hπ (him.trans hkm) hiV hkV S hslack

end FPPCurvature
