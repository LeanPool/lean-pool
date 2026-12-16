/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorContact.Axis
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! The axis-chart specialization of the corridor contact estimate. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

private theorem cor_contact_zero_vtx (l j : ℤ) : corVtx 0 l j = vtx l j := by
  simp only [corVtx, zero_mul, sub_zero]

private theorem cor_contact_zero_inStrip (N : ℤ) (x : Vertex 1) :
    corInStrip 0 0 N x ↔ InStrip 0 N x := by
  simp only [corInStrip, corColumn, zero_mul, add_zero, InStrip]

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

/-- The axis identification is pointwise even for measures with no coercivity assumption.
If a terminal cost is bottom, the contact cost comparison at that point holds automatically. -/
private theorem powContact_zero_iff (K : StripCompetition) (hN : 2 ≤ K.N)
    (ω : Config 1) (h c : ℝ) (hh : 0 ≤ h) (p : Vertex 1) :
    K.IsContact ω c h p ↔ corContact 0 K.N K.I₁ K.I₂ K.G₁ K.G₂ K.F h c ω p := by
  have hdist (x : Vertex 1) :
      ((stripTime 0 K.N ω p x : EReal) ≤ (h : EReal)) ↔
        stripTime 0 K.N ω p x ≤ ENNReal.ofReal h := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hh]
  have hin (x : Vertex 1) (hx : stripTime 0 K.N ω p x ≤ ENNReal.ofReal h) (hne : p ≠ x) :
      InStrip 0 K.N p ∧ InStrip 0 K.N x := by
    by_contra hn
    rw [stripTime_eq_top_of_not_inStrip _ _ _ hne hn] at hx
    exact ENNReal.ofReal_lt_top.not_ge hx
  have hcost (hp : InStrip 0 K.N p) :
      (K.D ω c p + K.V ω p ≤ K.U ω c + (h : EReal)) ↔
      (K.D ω c p + K.V ω p ≤ corBest 0 K.N K.I₁ K.I₂ K.G₁ K.G₂ K.F c ω + (h : EReal)) := by
    by_cases hbot : K.V ω p = ⊥
    · simp only [hbot, EReal.add_bot, bot_le]
    · have he (x : Vertex 1) (hx : corInStrip 0 0 K.N x) : corExit 0 K.N K.F ω x ≠ ⊥ := by
        intro hxb
        have hpx := corTime_lt_top (k := 0) (a := 0) (b := K.N) (by norm_num)
          (by simpa only [zero_add] using hN) ω ((cor_contact_zero_inStrip _ _).mpr hp) hx
        have hpbot := corExit_le_add 0 K.N ω K.F hpx
        rw [hxb, EReal.add_bot, cor_contact_zero_exit] at hpbot
        exact hbot (le_bot_iff.mp hpbot)
      rw [corBest_eq_min_familyBest 0 K.N (by omega) K.I₁ K.I₂ K.G₁ K.G₂ K.F c ω he,
        cor_contact_zero_familyBest, cor_contact_zero_familyBest]
      simp only [StripCompetition.U, add_zero]
  simp only [corContact, cor_contact_zero_inStrip, corArrivalMin, cor_contact_zero_arrival,
    add_zero, cor_contact_zero_exit, corTime_zero_chart, hdist, StripCompetition.IsContact]
  change (_ ∧ _) ↔ (_ ∧ (K.D ω c p + K.V ω p ≤ _) ∧ _)
  constructor
  · rintro ⟨hc, ⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩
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
    exact ⟨hp, (hcost hp).1 hc, x, y, hstrip x hx, hstrip y hy, hx, hy, hxA, hyA⟩
  · rintro ⟨hp, hc, x, y, _, _, hx, hy, hxA, hyA⟩
    exact ⟨(hcost hp).2 hc, ⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩

theorem pow_contactMass_zero_chart_eq (P : Measure (Config 1)) (K : StripCompetition)
    (hN : 2 ≤ K.N) (h : ℝ) (hh : 0 ≤ h) :
    K.contactMass P h = corContactMass P 0 K.N K.I₁ K.I₂ K.G₁ K.G₂ K.F h := by
  refine lintegral_congr fun c => tsum_congr fun p => ?_
  congr 1
  exact Set.ext fun ω => powContact_zero_iff K hN ω h c hh p

theorem pow_contactBound_of_corridorBound
    (P : Measure (Config 1)) (μ : PtNorm 1) (κ a : ℝ)
    (hcor : ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ h : ℝ, 1 ≤ h →
          corContactMass P k N S T G H f h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))) := by
  obtain ⟨C, hC, hbound⟩ := hcor
  refine ⟨C, hC, fun n hn I₁ I₂ g₁ g₂ f hord h hh => ?_⟩
  have hN : 2 ≤ (n : ℤ) := by exact_mod_cast hn
  rw [pow_contactMass_zero_chart_eq P _ hN h (zero_le_one.trans hh)]
  have ho : corOrderedOffers I₁ I₂ g₁ g₂ (corVertical μ 0 - κ) := by
    rw [cor_contact_zero_vertical]
    rcases hord.2 with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj, hm, hG, hH⟩
    · exact Or.inr ⟨i, j, hij, hi, hj⟩
    · exact Or.inl ⟨i, j, hij, hi, hj, hG, hH, hm⟩
  exact hbound 0 n (by norm_num) hN I₁ I₂ g₁ g₂ f ho
    (by simpa only [cor_contact_zero_vertical] using hord.1) h hh

end FPPLattice
