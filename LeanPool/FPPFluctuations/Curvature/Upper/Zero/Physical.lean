/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Minimum
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle

/-! Conversion from the scaled minimum to physical costs for the corridor coupling. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Set
open scoped ENNReal

private theorem upper_zero_form_endpoints (μ : PtNorm 1) (b : UpperZeroFrame) (i j : ℤ) :
    upperForm μ b.slope b.secant
      (point (corVtx b.chart b.length j - corVtx b.chart 0 i)) =
      b.shiftOffset μ + b.vertical μ * (j : ℝ) - b.vertical μ * (i : ℝ) := by
  change (slopeCost μ b.slope - b.slope * b.secant) *
    (((b.length : ℤ) - b.chart * j - (0 - b.chart * i) : ℤ) : ℝ) +
    b.secant * ((j - i : ℤ) : ℝ) = _ + _ - _
  unfold UpperZeroFrame.shiftOffset UpperZeroFrame.vertical
  change _ = _ +
    ((slopeCost μ b.slope - b.slope * b.secant) * ((0 - b.chart * 1 : ℤ) : ℝ) +
      b.secant * ((1 : ℤ) : ℝ)) * (j : ℝ) -
    ((slopeCost μ b.slope - b.slope * b.secant) * ((0 - b.chart * 1 : ℤ) : ℝ) +
      b.secant * ((1 : ℤ) : ℝ)) * (i : ℝ)
  push_cast
  ring

theorem UpperZeroFrame.twoOfferReal_physical (b : UpperZeroFrame) (μ : PtNorm 1)
    (hk : |b.chart| ≤ 1) (hN : 2 ≤ b.length) (hQ : 0 < b.Q)
    (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (v : Config 1 × ℝ) (a : ScOfferIndex) :
    (if a.1 then b.shiftStart μ (φ 0) (z 0 - ξ) a.2.1
      else b.shiftStart μ (φ 0) (z 0 + ξ) a.2.1 + (2 * ξ * b.Q) * v.2) +
      (corTime b.chart 0 b.length v.1 (corVtx b.chart 0 a.2.1)
        (corVtx b.chart b.length a.2.2)).toReal +
      b.shiftEnd μ (φ 1) (z 1) a.2.2 =
      b.Q * b.twoOfferReal μ φ ξ z v a + b.shiftOffset μ := by
  obtain ⟨first, i, j⟩ := a
  simp only [UpperZeroFrame.twoOfferReal, UpperZeroFrame.offerPenalty, b.kernel_eq μ hk hN,
    EReal.toReal_coe, upper_zero_form_endpoints, UpperZeroFrame.shiftStart, UpperZeroFrame.shiftEnd]
  rw [show b.startHeight i - (z 0 - ξ) = b.startHeight i - z 0 + ξ by ring,
    show b.startHeight i - (z 0 + ξ) = b.startHeight i - z 0 - ξ by ring]
  cases first
  · simp only [Bool.false_eq_true, ite_false]
    field_simp [hQ.ne']
    ring
  · simp only [ite_true]
    field_simp [hQ.ne']
    ring

private theorem upper_zero_le_add_iInf {ι τ : Type*} [Nonempty ι] (A : ι → ℝ) (B : τ → ℝ)
    [Nonempty τ] (m : ℝ) (h : ∀ i j, m ≤ A i + B j) :
    (m : EReal) ≤ (⨅ i, (A i : EReal)) + (⨅ j, (B j : EReal)) := by
  let a := ⨅ i, (A i : EReal)
  have hlo (j : τ) : ((m - B j : ℝ) : EReal) ≤ a :=
    le_iInf fun i => EReal.coe_le_coe_iff.mpr (sub_le_iff_le_add.mpr (h i j))
  obtain ⟨j⟩ := ‹Nonempty τ›
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ha : (a.toReal : EReal) = a :=
    EReal.coe_toReal ((iInf_le (fun i => (A i : EReal)) i).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (hlo j)).ne'
  change (m : EReal) ≤ a + _
  rw [← ha]
  have hb : ((m - a.toReal : ℝ) : EReal) ≤ ⨅ j, (B j : EReal) := by
    refine le_iInf fun t => EReal.coe_le_coe_iff.mpr ?_
    have ht := hlo t
    rw [← ha, EReal.coe_le_coe_iff] at ht
    linarith only [ht]
  exact (show (m : EReal) = (a.toReal : EReal) + ((m - a.toReal : ℝ) : EReal) by
    rw [← EReal.coe_add, add_sub_cancel]).trans_le (add_le_add_right hb _)

theorem upper_zero_corBest_eq_of_minimizer (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N) (S : Set ℤ)
    (G H f : ℤ → ℝ) (l : ℝ) (ω : Config 1) (a : ScOfferIndex)
    (ha : a.2.1 ∈ S)
    (hmin : ∀ u : ScOfferIndex, u.2.1 ∈ S →
      (if a.1 then G a.2.1 else H a.2.1 + l) +
        (corTime k 0 N ω (corVtx k 0 a.2.1) (corVtx k N a.2.2)).toReal + f a.2.2 ≤
      (if u.1 then G u.2.1 else H u.2.1 + l) +
        (corTime k 0 N ω (corVtx k 0 u.2.1) (corVtx k N u.2.2)).toReal + f u.2.2) :
    corBest k N S S G H f l ω =
      ((((if a.1 then G a.2.1 else H a.2.1 + l) +
        (corTime k 0 N ω (corVtx k 0 a.2.1) (corVtx k N a.2.2)).toReal + f a.2.2) : ℝ) : EReal) :=
          by
  let s := corVtx k 0 a.2.1
  let t := corVtx k N a.2.2
  have hs : corInStrip k 0 N s := cor_contact_inStrip_left (by omega) _
  have ht : corInStrip k 0 N t := cor_contact_inStrip_right (by omega) _
  have hfin {x y : Vertex 1} (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y) :
      corTime k 0 N ω x y ≠ ⊤ :=
    (corTime_lt_top hk (by simpa only [zero_add] using hN) ω hx hy).ne
  let g (first : Bool) (i : ℤ) : ℝ := if first then G i else H i + l
  let m := g a.1 a.2.1 + (corTime k 0 N ω s t).toReal + f a.2.2
  change _ = (m : EReal)
  apply le_antisymm
  · have hself : corTime k 0 N ω s s = 0 :=
      le_antisymm ((corTimeIn_le_walkCost ω (corWalkIn.nil _ _)).trans_eq (by simp [walkCost]))
        bot_le
    have hstart : corArrivalMin k N S S G H l ω s ≤ (g a.1 a.2.1 : EReal) := by
      obtain ⟨first, i, j⟩ := a
      cases first
      · refine (min_le_right _ _).trans ((iInf_le _ (⟨i, ha⟩ : S)).trans_eq ?_)
        simp only [s, g, Bool.false_eq_true, ite_false, hself, EReal.coe_ennreal_zero, add_zero]
      · refine (min_le_left _ _).trans ((iInf_le _ (⟨i, ha⟩ : S)).trans_eq ?_)
        simp only [s, g, ite_eq_left (show true = true from rfl), hself, EReal.coe_ennreal_zero,
          add_zero]
    have hend : corExit k N f ω s ≤ (((corTime k 0 N ω s t).toReal + f a.2.2 : ℝ) : EReal) := by
      rw [EReal.coe_add, EReal.coe_ennreal_toReal (hfin hs ht)]
      exact iInf_le _ a.2.2
    exact (iInf_le _ (⟨s, hs⟩ : {x : Vertex 1 // corInStrip k 0 N x})).trans
      ((add_le_add hstart hend).trans_eq (by simp only [m, EReal.coe_add, add_assoc]))
  · refine le_iInf fun x => ?_
    let A (first : Bool) (i : S) :=
      g first i + (corTime k 0 N ω (corVtx k 0 i) x).toReal
    let B (j : ℤ) := (corTime k 0 N ω x (corVtx k N j)).toReal + f j
    have hAB (first : Bool) (i : S) (j : ℤ) : m ≤ A first i + B j := by
      have htri := corTimeIn_triangle (corStripEdges k 0 N) ω (corVtx k 0 i) x (corVtx k N j)
      have h₁ := hfin (cor_contact_inStrip_left (by omega) i) x.property
      have h₂ := hfin x.property (cor_contact_inStrip_right (by omega) j)
      have hd := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) htri
      change (corTime k 0 N ω (corVtx k 0 i) (corVtx k N j)).toReal ≤
        (corTime k 0 N ω (corVtx k 0 i) x + corTime k 0 N ω x (corVtx k N j)).toReal at hd
      rw [ENNReal.toReal_add h₁ h₂] at hd
      have hh := hmin (first, i, j) i.property
      dsimp only [m, s, t, A, B, g] at *
      linarith only [hd, hh]
    let : Nonempty S := ⟨⟨_, ha⟩⟩
    have hA (first : Bool) :
        (⨅ i, (A first i : EReal)) =
          if first then corArrival k N S G 0 ω x else corArrival k N S H l ω x := by
      have hc (i : S) := EReal.coe_ennreal_toReal
        (hfin (cor_contact_inStrip_left (by omega) i) x.property)
      cases first
      · simp only [A, g, Bool.false_eq_true, ite_false, corArrival, EReal.coe_add, hc]
      · simp only [A, g, ite_true, corArrival, add_zero,
          EReal.coe_add, hc]
    have hB : (⨅ j, (B j : EReal)) = corExit k N f ω x := by
      simp only [B, corExit, EReal.coe_add, EReal.coe_ennreal_toReal
        (hfin x.property (cor_contact_inStrip_right (by omega) _))]
    have hG := upper_zero_le_add_iInf (A true) B m (hAB true)
    have hH := upper_zero_le_add_iInf (A false) B m (hAB false)
    rw [hA, hB] at hG
    change (m : EReal) ≤ corArrival k N S G 0 ω x + corExit k N f ω x at hG
    simp only [hA, hB, Bool.false_eq_true, ite_false] at hH
    change _ ≤ min _ _ + _
    rcases le_total (corArrival k N S G 0 ω x) (corArrival k N S H l ω x) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]

end FPPCurvature
