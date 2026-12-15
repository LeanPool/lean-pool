/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Curves
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric

/-! # Arrival-time comparisons for the two curves in the gate argument -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

variable {m M h c : ℝ} {p : ℤ × ℤ} {Fr : Frame m M}

theorem gate_side_A_prefix (a : RectifiableCurve (Pt 1)) {ρ : ℝ}
    (h₀ : a.toFun 0 = pt 0 Fr.a)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, a.toFun t ∈ strip Fr.n)
    (hcost : curveCost Fr a ≤ Fr.A (a.toFun 1) + ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fr.B (a.toFun 1) - Fr.A (a.toFun 1) - ρ ≤ Fr.B (a.toFun t) - Fr.A (a.toFun t) ∧
      Fr.D c (a.toFun t) ≤ Fr.A (a.toFun 1) + ρ := by
  have ha := arcCost_add_d_le Fr a hS le_rfl ht.1 ht.2
  rw [arcCost_zero, zero_add, h₀] at ha
  change Fr.A (a.toFun t) ≤ _ at ha
  have hs := arcCost_add_d_le Fr a hS ht.1 ht.2 le_rfl
  rw [arcCost_one] at hs
  have hb := B_le_B_add_d Fr (hS 1 (right_mem_Icc.mpr zero_le_one)) (hS t ht)
  · constructor
    · linarith only [ha, hs, hb, hcost]
    · have hmono := arcCost_mono Fr a ht.2
      rw [arcCost_one] at hmono
      exact (min_le_left _ _).trans (ha.trans (hmono.trans hcost))

theorem gate_side_B_route (b : RectifiableCurve (Pt 1)) {ρ : ℝ}
    (h₀ : b.toFun 0 = pt 0 Fr.b)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, b.toFun t ∈ strip Fr.n)
    (hcost : curveCost Fr b + c ≤ Fr.D c (b.toFun 1) + ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fr.B (b.toFun t) + c + Fr.d (b.toFun t) (b.toFun 1) ≤ Fr.D c (b.toFun 1) + ρ := by
  have hb := arcCost_add_d_le Fr b hS le_rfl ht.1 ht.2
  rw [arcCost_zero, zero_add, h₀] at hb
  change Fr.B (b.toFun t) ≤ _ at hb
  have hs := arcCost_add_d_le Fr b hS ht.1 ht.2 le_rfl
  rw [arcCost_one] at hs
  linarith only [hb, hs, hcost]

theorem gate_side_tail_lower (hp : Fr.IsContact h c p) (γ : RectifiableCurve (Pt 1))
    (hγ : IsTail Fr (label p) γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fr.D c (label p) + arcCost Fr γ t - h - 1 ≤ Fr.D c (γ.toFun t) := by
  have hU := Fr.U_le_D_add_V c (hγ.2.2.1 t ht)
  have hV := arcCost_add_V_le Fr γ hγ.2.2.1 hγ.2.1 ht
  linarith only [hp.2.1, hU, hV, hγ.2.2.2]

theorem gate_side_tail_dist (γ : RectifiableCurve (Pt 1)) (hγ : IsTail Fr (label p) γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fr.d (label p) (γ.toFun t) ≤ arcCost Fr γ t := by
  have ha := arcCost_add_d_le Fr γ hγ.2.2.1 le_rfl ht.1 ht.2
  rwa [arcCost_zero, zero_add, hγ.1] at ha

theorem gate_side_tail_excess (γ : RectifiableCurve (Pt 1)) (hγ : IsTail Fr (label p) γ)
    {Λ ℓ δ H t : ℝ} (hreg : Regular Fr (label p) Λ ℓ δ H)
    (hΛℓ : 0 ≤ Λ * ℓ) (ht : t ∈ Icc (0 : ℝ) 1)
    (htE : dist (γ.toFun t) (label p) = Λ * ℓ)
    (hfirst : ∀ s ∈ Ico (0 : ℝ) t, dist (γ.toFun s) (label p) < Λ * ℓ)
    {s : ℝ} (hs₀ : 0 ≤ s) (hst : s ≤ t) :
    dist (γ.toFun s) (label p) + dist (γ.toFun s) (γ.toFun t) ≤ Λ * ℓ + 1 + 3 * δ * H := by
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs₀, hst.trans ht.2⟩
  have hsd : dist (γ.toFun s) (label p) ≤ Λ * ℓ := by
    rcases hst.eq_or_lt with rfl | hh
    · exact htE.le
    · exact (hfirst s ⟨hs₀, hh⟩).le
  have hrad : Λ * ℓ ≤ 2 * Λ * ℓ := by linarith only [hΛℓ]
  have hpB : label p ∈ closedBall (label p) (2 * Λ * ℓ) :=
    mem_closedBall_self (hΛℓ.trans hrad)
  have htB : γ.toFun t ∈ closedBall (label p) (2 * Λ * ℓ) :=
    mem_closedBall.mpr (htE.le.trans hrad)
  have hsB : γ.toFun s ∈ closedBall (label p) (2 * Λ * ℓ) :=
    mem_closedBall.mpr (hsd.trans hrad)
  have hd₁ := (abs_le.mp (hreg _ hpB _ hsB)).1
  have hd₂ := (abs_le.mp (hreg _ hsB _ htB)).1
  have hd₃ := (abs_le.mp (hreg _ hpB _ htB)).2
  rw [dist_comm (label p), htE] at hd₃
  rw [dist_comm (label p)] at hd₁
  have hst' := arcCost_add_d_le Fr γ hγ.2.2.1 hs₀ hst ht.2
  have hcost := arcCost_add_V_le Fr γ hγ.2.2.1 hγ.2.1 ht
  have hV := toTerminal_le_add Fr.bounds (hγ.1 ▸ hγ.2.2.1 0 ⟨le_rfl, zero_le_one⟩)
    (hγ.2.2.1 t ht)
  change Fr.V (label p) ≤ Fr.d (label p) (γ.toFun t) + Fr.V (γ.toFun t) at hV
  linarith only [hd₁, hd₂, hd₃, hst', hcost, hV, gate_side_tail_dist γ hγ hs, hγ.2.2.2]

end FPPFluctuations.Gate
