/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Crude.Radius
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Identification of corridor contacts with the axis-strip contacts at chart zero. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem cor_contact_zero_vtx (l j : ℤ) : corVtx 0 l j = vtx l j := by
  simp only [corVtx, zero_mul, sub_zero]

private theorem cor_contact_zero_inStrip (N : ℤ) (x : Vertex 1) :
    corInStrip 0 0 N x ↔ InStrip 0 N x := by
  simp only [corInStrip, corColumn, zero_mul, add_zero, InStrip]

theorem cor_contact_zero_vertical (μ : PtNorm 1) : corVertical μ 0 = μ.val (pt2 0 1) := by
  rw [corVertical, cor_contact_zero_vtx]
  congr 1
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact Int.cast_zero
  · apply PiLp.ext
    intro i
    exact Int.cast_one

private theorem cor_contact_zero_arrival (N : ℤ) (I : Finset ℤ) (G : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x : Vertex 1) :
    corArrival 0 N (↑I) G c ω x = famArrival N ω I (fun i => G i + c) x := by
  simp only [corArrival, famArrival,  corTime_zero_chart,
    cor_contact_zero_vtx]
  exact le_antisymm (le_iInf₂ fun i hi => iInf_le _ (⟨i, hi⟩ : (↑I : Set ℤ)))
    (le_iInf fun i => iInf₂_le (i : ℤ) i.property)

private theorem cor_contact_zero_exit (N : ℤ) (f : ℤ → ℝ) (ω : Config 1) (x : Vertex 1) :
    corExit 0 N f ω x = termCost N ω f x := by
  simp only [corExit, termCost, corTime_zero_chart, cor_contact_zero_vtx]

private theorem cor_contact_zero_familyBest (N : ℤ) (I : Finset ℤ) (G f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) :
    corFamilyBest 0 N (↑I) G f c ω = famMin N ω I (fun i => G i + c) f := by
  simp only [corFamilyBest, famMin,  corTime_zero_chart,
    cor_contact_zero_vtx]
  exact le_antisymm (le_iInf₂ fun i hi => iInf_le _ (⟨i, hi⟩ : (↑I : Set ℤ)))
    (le_iInf fun i => iInf₂_le (i : ℤ) i.property)

theorem ae_corContact_zero_chart_iff (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (K : StripCompetition) (hN : 2 ≤ K.N)
    (_hS : K.I₁.Nonempty) (_hT : K.I₂.Nonempty)
    (hf : ∀ i j : ℤ, |K.F i - K.F j| ≤ (corVertical μ 0 - κ) * |(i : ℝ) - j|) :
    ∀ᵐ ω ∂P, ∀ h c : ℝ, 0 ≤ h → ∀ p : Vertex 1,
      corContact 0 K.N K.I₁ K.I₂ K.G₁ K.G₂ K.F h c ω p ↔ K.IsContact ω c h p := by
  rw [cor_contact_zero_vertical] at hf
  filter_upwards [ae_exists_termCost_eq_of_vertical_gap F hexp hzero P hP μ hμ κ hκ]
    with ω hterm h c hh p
  have he (x : Vertex 1) (hx : corInStrip 0 0 K.N x) : corExit 0 K.N K.F ω x ≠ ⊥ := by
    obtain ⟨_, _, _, _, he⟩ := hterm K.N hN K.F hf x ((cor_contact_zero_inStrip _ _).mp hx)
    rw [cor_contact_zero_exit, he]
    exact EReal.coe_ne_bot _
  have hb : corBest 0 K.N (↑K.I₁) (↑K.I₂) K.G₁ K.G₂ K.F c ω = K.U ω c := by
    rw [corBest_eq_min_familyBest 0 K.N (by omega) K.I₁ K.I₂ K.G₁ K.G₂ K.F c ω he,
      cor_contact_zero_familyBest, cor_contact_zero_familyBest]
    simp only [StripCompetition.U, add_zero]
  have hdist (x : Vertex 1) :
      ((stripTime 0 K.N ω p x : EReal) ≤ (h : EReal)) ↔
        stripTime 0 K.N ω p x ≤ ENNReal.ofReal h := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hh]
  have hin (x : Vertex 1) (hx : stripTime 0 K.N ω p x ≤ ENNReal.ofReal h) (hne : p ≠ x) :
      InStrip 0 K.N p ∧ InStrip 0 K.N x := by
    by_contra hn
    rw [stripTime_eq_top_of_not_inStrip _ _ _ hne hn] at hx
    exact ENNReal.ofReal_lt_top.not_ge hx
  simp only [corContact, cor_contact_zero_inStrip, corArrivalMin, cor_contact_zero_arrival,
    add_zero, cor_contact_zero_exit, hb, corTime_zero_chart, hdist, StripCompetition.IsContact,
    StripCompetition.D, StripCompetition.V, StripCompetition.A₁, StripCompetition.A₂]
  constructor
  · rintro ⟨_, hcost, x, y, _, _, hx, hy, hxA, hyA⟩
    exact ⟨hcost, ⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩
  · rintro ⟨hcost, ⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩
    have hxy : x ≠ y := by
      rintro rfl
      exact hxA.not_gt hyA
    have hp : InStrip 0 K.N p := by
      by_cases hpx : p = x
      · exact (hin y hy (hpx.trans_ne hxy)).1
      · exact (hin x hx hpx).1
    have hstrip (z : Vertex 1) (hz : stripTime 0 K.N ω p z ≤ ENNReal.ofReal h) :
        InStrip 0 K.N z := by
      by_cases hpz : p = z
      · exact hpz ▸ hp
      · exact (hin z hz hpz).2
    exact ⟨hp, hcost, x, y, hstrip x hx, hstrip y hy, hx, hy, hxA, hyA⟩

theorem corContactMass_zero_chart_eq (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (K : StripCompetition) (hN : 2 ≤ K.N)
    (hS : K.I₁.Nonempty) (hT : K.I₂.Nonempty)
    (hf : ∀ i j : ℤ, |K.F i - K.F j| ≤ (corVertical μ 0 - κ) * |(i : ℝ) - j|)
    (h : ℝ) (hh : 0 ≤ h) :
    corContactMass P 0 K.N K.I₁ K.I₂ K.G₁ K.G₂ K.F h = K.contactMass P h := by
  refine lintegral_congr fun c => tsum_congr fun p => measure_congr ?_
  filter_upwards [ae_corContact_zero_chart_iff F hexp hzero P hP μ hμ κ hκ K hN hS hT hf]
    with ω hω
  exact hω h c hh p

end FPPLattice
