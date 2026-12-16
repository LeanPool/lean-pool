/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Selection
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum

/-! Conversion from scaled offers to physical corridor costs. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped ENNReal

/-- Initial endpoint price in the shifted strip expression. -/
@[expose] noncomputable def ScStripFrame.shiftStart (b : ScStripFrame) (μ : PtNorm 1)
    (g : ℝ → ℝ) (s : ℝ) (i : ℤ) : ℝ :=
  b.secant μ * i + b.Q * g (b.startHeight μ i - s)

/-- Terminal endpoint price in the shifted strip expression. -/
@[expose] noncomputable def ScStripFrame.shiftEnd (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (g : ℝ → ℝ) (s : ℝ) (j : ℤ) : ℝ :=
  -(b.secant μ) * j + b.Q * g (b.endHeight μ N j - s)

/-- Longitudinal contribution of the linear form in the shifted strip expression. -/
@[expose] noncomputable def ScStripFrame.shiftOffset (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) : ℝ :=
  (N : ℝ) * slopeCost μ b.t - b.secant μ * (b.t * N)

private theorem sc_shift_vtx_zero (n j : ℤ) : corVtx 0 n j = vtx n j := by
  simp only [corVtx, zero_mul, sub_zero]

theorem ScStripFrame.twoOfferReal_physical (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (v : Config 1 × ℝ) (a : ScOfferIndex) :
    (if a.1 then b.shiftStart μ (φ 0) (z 0 - ξ) a.2.1
      else b.shiftStart μ (φ 0) (z 0 + ξ) a.2.1 + (2 * ξ * b.Q) * v.2) +
      (corTime 0 0 N v.1 (corVtx 0 0 a.2.1) (corVtx 0 N a.2.2)).toReal +
      b.shiftEnd μ N (φ 1) (z 1) a.2.2 =
      b.Q * b.twoOfferReal μ N φ ξ z v a + b.shiftOffset μ N := by
  obtain ⟨first, i, j⟩ := a
  have hd : vtx (N : ℤ) j - vtx 0 i = vtx N (j - i) := Prod.ext (sub_zero _) rfl
  simp only [ScStripFrame.twoOfferReal, ScStripFrame.shiftStart, ScStripFrame.shiftEnd,
    ScStripFrame.shiftOffset, ScStripFrame.reduced, sc_shift_vtx_zero,
    corTime_zero_chart]
  rw [hd]
  simp only [scLinear, vtx, Int.cast_natCast, Int.cast_sub]
  rw [show (b.startHeight μ i - (z 0 - ξ)) = b.startHeight μ i - z 0 + ξ by ring,
    show (b.startHeight μ i - (z 0 + ξ)) = b.startHeight μ i - z 0 - ξ by ring]
  cases first
  · simp only [Bool.false_eq_true, ite_false]
    field_simp [b.hQ.ne']
    ring
  · simp only [ite_true]
    field_simp [b.hQ.ne']
    ring

private theorem sc_shift_le_add_iInf {ι τ : Type*} [Nonempty ι] (A : ι → ℝ) (B : τ → ℝ)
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

theorem sc_shift_corBest_eq_of_minimizer (N : ℤ) (hN : 2 ≤ N) (S : Set ℤ)
    (G H f : ℤ → ℝ) (l : ℝ) (ω : Config 1) (a : ScOfferIndex)
    (ha : a.2.1 ∈ S)
    (hmin : ∀ u : ScOfferIndex, u.2.1 ∈ S →
      (if a.1 then G a.2.1 else H a.2.1 + l) +
        (corTime 0 0 N ω (corVtx 0 0 a.2.1) (corVtx 0 N a.2.2)).toReal + f a.2.2 ≤
      (if u.1 then G u.2.1 else H u.2.1 + l) +
        (corTime 0 0 N ω (corVtx 0 0 u.2.1) (corVtx 0 N u.2.2)).toReal + f u.2.2) :
    corBest 0 N S S G H f l ω =
      ((((if a.1 then G a.2.1 else H a.2.1 + l) +
        (corTime 0 0 N ω (corVtx 0 0 a.2.1) (corVtx 0 N a.2.2)).toReal + f a.2.2) : ℝ) : EReal) :=
          by
  let s := corVtx 0 0 a.2.1
  let t := corVtx 0 N a.2.2
  have hs : corInStrip 0 0 N s := cor_contact_inStrip_left (by omega) _
  have ht : corInStrip 0 0 N t := cor_contact_inStrip_right (by omega) _
  have hfin {x y : Vertex 1} (hx : corInStrip 0 0 N x) (hy : corInStrip 0 0 N y) :
      corTime 0 0 N ω x y ≠ ⊤ :=
    (corTime_lt_top (by norm_num : |(0 : ℤ)| ≤ 1) (by simpa only [zero_add] using hN) ω hx hy).ne
  let g (first : Bool) (i : ℤ) : ℝ := if first then G i else H i + l
  let m := g a.1 a.2.1 + (corTime 0 0 N ω s t).toReal + f a.2.2
  change _ = (m : EReal)
  apply le_antisymm
  · have hself : corTime 0 0 N ω s s = 0 :=
      le_antisymm ((corTimeIn_le_walkCost ω (corWalkIn.nil _ _)).trans_eq (by simp [walkCost]))
        bot_le
    have hstart : corArrivalMin 0 N S S G H l ω s ≤ (g a.1 a.2.1 : EReal) := by
      obtain ⟨first, i, j⟩ := a
      cases first
      · refine (min_le_right _ _).trans ((iInf_le _ (⟨i, ha⟩ : S)).trans_eq ?_)
        simp only [s, g, Bool.false_eq_true, ite_false, hself, EReal.coe_ennreal_zero, add_zero]
      · refine (min_le_left _ _).trans ((iInf_le _ (⟨i, ha⟩ : S)).trans_eq ?_)
        simp only [s, g, ite_eq_left (show true = true from rfl), hself, EReal.coe_ennreal_zero,
          add_zero]
    have hend : corExit 0 N f ω s ≤ (((corTime 0 0 N ω s t).toReal + f a.2.2 : ℝ) : EReal) := by
      rw [EReal.coe_add, EReal.coe_ennreal_toReal (hfin hs ht)]
      exact iInf_le _ a.2.2
    exact (iInf_le _ (⟨s, hs⟩ : {x : Vertex 1 // corInStrip 0 0 N x})).trans
      ((add_le_add hstart hend).trans_eq (by simp only [m, EReal.coe_add, add_assoc]))
  · refine le_iInf fun x => ?_
    let A (first : Bool) (i : S) :=
      g first i + (corTime 0 0 N ω (corVtx 0 0 i) x).toReal
    let B (j : ℤ) := (corTime 0 0 N ω x (corVtx 0 N j)).toReal + f j
    have hAB (first : Bool) (i : S) (j : ℤ) : m ≤ A first i + B j := by
      have htri := corTimeIn_triangle (corStripEdges 0 0 N) ω (corVtx 0 0 i) x (corVtx 0 N j)
      have h₁ := hfin (cor_contact_inStrip_left (by omega) i) x.property
      have h₂ := hfin x.property (cor_contact_inStrip_right (by omega) j)
      have hd := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) htri
      change (corTime 0 0 N ω (corVtx 0 0 i) (corVtx 0 N j)).toReal ≤
        (corTime 0 0 N ω (corVtx 0 0 i) x + corTime 0 0 N ω x (corVtx 0 N j)).toReal at hd
      rw [ENNReal.toReal_add h₁ h₂] at hd
      have hh := hmin (first, i, j) i.property
      dsimp only [m, s, t, A, B, g] at *
      linarith only [hd, hh]
    let : Nonempty S := ⟨⟨_, ha⟩⟩
    have hA (first : Bool) :
        (⨅ i, (A first i : EReal)) =
          if first then corArrival 0 N S G 0 ω x else corArrival 0 N S H l ω x := by
      have hc (i : S) := EReal.coe_ennreal_toReal
        (hfin (cor_contact_inStrip_left (by omega) i) x.property)
      cases first
      · simp only [A, g, Bool.false_eq_true, ite_false, corArrival, EReal.coe_add, hc]
      · simp only [A, g, ite_true, corArrival, add_zero,
          EReal.coe_add, hc]
    have hB : (⨅ j, (B j : EReal)) = corExit 0 N f ω x := by
      simp only [B, corExit, EReal.coe_add, EReal.coe_ennreal_toReal
        (hfin x.property (cor_contact_inStrip_right (by omega) _))]
    have hG := sc_shift_le_add_iInf (A true) B m (hAB true)
    have hH := sc_shift_le_add_iInf (A false) B m (hAB false)
    rw [hA, hB] at hG
    change (m : EReal) ≤ corArrival 0 N S G 0 ω x + corExit 0 N f ω x at hG
    simp only [hA, hB, Bool.false_eq_true, ite_false] at hH
    change _ ≤ min _ _ + _
    rcases le_total (corArrival 0 N S G 0 ω x) (corArrival 0 N S H l ω x) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]

end FPPLattice
