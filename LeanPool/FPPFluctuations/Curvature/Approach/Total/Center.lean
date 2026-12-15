/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Applying the forward and backward center bound from the transition of an encounter walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem encounter_center_displacement (μ : PtNorm 1) (t : ℝ) (L : ℕ) {i j y h w a b : ℤ} {Pstar
  Rstar s B : ℝ}
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L i w))
    (q : (latticeGraph 1).Walk (cutSite L i w) (cutSite L b h))
    (h₀ : |lineOffset t 0 (cutSite L i w - cutSite L i j)| ≤ Pstar * scaleW μ L t)
    (h₁ : ∀ c : ℤ, a ≤ c → c ≤ b → (L : ℝ) ≤ |(((c - i) * L : ℤ) : ℝ)| →
      |(((c - i) * L : ℤ) : ℝ)| ≤ Rstar →
      |lineOffset t 0 (cutSite L c (walkCutHeight L c (p.append q)) - cutSite L i j)| ≤
        Pstar * scaleW μ |(((c - i) * L : ℤ) : ℝ)| t)
    (hL : (0 : ℝ) < L) (hs : 0 < s) (hLs : (L : ℝ) ≤ s) (hR : 2 * s ≤ Rstar)
    (hPstar : 0 ≤ Pstar)
    (hcomp : ∀ d : ℝ, (L : ℝ) ≤ d → scaleW μ L t ≤ B * scaleW μ d t)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hend : 2 * s ≤ (σ * ((if σ = 1 then b else a) - i) * L : ℝ))
    (hi : a ≤ i) (hi' : i ≤ b) :
    ∀ c : ℤ, s ≤ (σ * (c - i) * L : ℝ) → (σ * (c - i) * L : ℝ) ≤ 2 * s →
      |lineOffset t 0 (cutSite L c (walkCutHeight L c (p.append q)) -
        (p.append q).getVert p.length)| ≤ (1 + B) * Pstar * scaleW μ (σ * (c - i) * L : ℝ) t := by
  intro c hc hc'
  have hpos : 0 ≤ (σ * (c - i) * L : ℝ) := hs.le.trans hc
  have heq : |(((c - i) * L : ℤ) : ℝ)| = (σ * (c - i) * L : ℝ) := by
    rcases hσ with rfl | rfl
    · push_cast
      simp only [Int.cast_one, one_mul] at hpos ⊢
      exact abs_of_nonneg hpos
    · simp only [Int.cast_neg, Int.cast_one, one_mul, neg_mul] at hpos ⊢
      push_cast
      rw [abs_of_nonpos (by linarith only [hpos])]
  have hcb : a ≤ c ∧ c ≤ b := by
    have hcend := hc'.trans hend
    rcases hσ with rfl | rfl
    · simp only [Int.cast_one, one_mul, ite_true] at hpos hcend
      have hh : 0 ≤ (c : ℝ) - i := nonneg_of_mul_nonneg_left hpos hL
      have hh' := le_of_mul_le_mul_right hcend hL
      have hci : i ≤ c := by exact_mod_cast sub_nonneg.mp hh
      have hcb : c ≤ b := by
        exact_mod_cast (show (c : ℝ) ≤ b by linarith only [hh'])
      exact ⟨hi.trans hci, hcb⟩
    · simp only [Int.cast_neg, Int.cast_one, one_mul, neg_mul,
        ite_eq_right (by decide : (-1 : ℤ) ≠ 1)] at hpos hcend
      have hh : (c : ℝ) - i ≤ 0 := nonpos_of_mul_nonpos_left (by linarith only [hpos]) hL
      have hh' : (a : ℝ) - i ≤ (c : ℝ) - i :=
        le_of_mul_le_mul_right (by linarith only [hcend]) hL
      exact ⟨by exact_mod_cast (show (a : ℝ) ≤ c by linarith only [hh']),
        (show c ≤ i by exact_mod_cast (show (c : ℝ) ≤ i by linarith only [hh])).trans hi'⟩
  have hfar := h₁ c hcb.1 hcb.2 (heq ▸ hLs.trans hc) (heq ▸ hc'.trans hR)
  rw [heq] at hfar
  have hnear := h₀.trans
    (mul_le_mul_of_nonneg_left (hcomp _ (hLs.trans hc)) hPstar)
  rw [encounter_abs_lineOffset_comm] at hnear
  have hh := encounter_abs_lineOffset_le t hfar hnear
  rw [Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]
  refine hh.trans_eq ?_
  ring

end FPPCurvature
