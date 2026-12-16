/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Connections
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move
import Mathlib.Algebra.Order.Round

/-! Joining the cut walks to sites in the box at the prescribed layer copies. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem encounter_layerEnd_rounding (t : ℝ) (L : ℕ) (v : Vertex 1) (l : ℤ) :
    |lineOffset t 0
      (cutSite L l (round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))) - v)| ≤ 1 / 2 := by
  let d := (v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1)
  have he := abs_sub_round d
  rw [← abs_neg, neg_sub] at he
  convert he using 1
  simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, d]
  ring_nf

theorem encounter_connect_box_site (μ : PtNorm 1) (t : ℝ) (L ρ : ℕ) (κ y ya yb l : ℤ)
    (ω : Config 1) (v : Vertex 1) (Cwin Ca Cb : ℝ)
    (hW : 1 ≤ scaleW μ (ρ * L) t) (hQ : 0 ≤ scaleR μ (ρ * L) t)
    (hv : v ∈ approachBox μ t L ρ κ y) (hl : κ ≤ l) (hl' : l < κ + ρ)
    (ha : |lineOffset t 0 (cutSite L (κ - 2 * ρ) ya - cutSite L κ y)| ≤ Cwin * scaleW μ (ρ * L) t)
    (hb : |lineOffset t 0 (cutSite L (κ + 2 * ρ) yb - cutSite L κ y)| ≤ Cwin * scaleW μ (ρ * L) t)
    (hwalk : ∀ a b w w' : ℤ, κ - 2 * (ρ : ℤ) ≤ a → b ≤ κ + 2 * (ρ : ℤ) → (ρ : ℤ) ≤ b - a →
      |lineOffset t 0 (cutSite L a w - cutSite L κ y)| ≤ max Cwin 5 * scaleW μ (ρ * L) t →
      |lineOffset t 0 (cutSite L b w' - cutSite L κ y)| ≤ max Cwin 5 * scaleW μ (ρ * L) t →
      ∃ π : (latticeGraph 1).Walk (cutSite L a w) (cutSite L b w'),
        IsLayeredWalk L a b π ∧ reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ Ca * scaleR μ (ρ * L)
          t ∧
        ∀ x ∈ π.support, |lineOffset t 0 (x - cutSite L κ y)| ≤ Cb * scaleW μ (ρ * L) t)
    (hends : let lo := round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))
      let hi := round ((v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * L) - v.1))
      (∃ p : (latticeGraph 1).Walk (cutSite L l lo) v,
        IsLayeredWalk L l (l + 1) p ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ scaleR μ (ρ * L) t ∧
        ∀ x ∈ p.support, |lineOffset t 0 (x - v)| ≤ scaleW μ (ρ * L) t) ∧
      (∃ q : (latticeGraph 1).Walk v (cutSite L (l + 1) hi),
        IsLayeredWalk L l (l + 1) q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ scaleR μ (ρ * L) t ∧
        ∀ x ∈ q.support, |lineOffset t 0 (x - v)| ≤ scaleW μ (ρ * L) t))
    (C₀ : ℝ) (hCa : Ca + 1 ≤ C₀) (hCb : max Cb 5 ≤ C₀) :
    ∃ (p : (latticeGraph 1).Walk (cutSite L (κ - 2 * ρ) ya) v)
      (q : (latticeGraph 1).Walk v (cutSite L (κ + 2 * ρ) yb)),
      IsLayeredWalk L (κ - 2 * ρ) (l + 1) p ∧ IsLayeredWalk L l (κ + 2 * ρ) q ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ C₀ * scaleR μ (ρ * L) t ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ C₀ * scaleR μ (ρ * L) t ∧
      (∀ w ∈ p.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ C₀ * scaleW μ (ρ * L) t) ∧
      (∀ w ∈ q.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ C₀ * scaleW μ (ρ * L) t) := by
  let W := scaleW μ (ρ * L) t
  let Q := scaleR μ (ρ * L) t
  let z := cutSite L κ y
  have hv' : |lineOffset t 0 (v - z)| ≤ 4 * W := hv.2.2
  have hround (m : ℤ) :
      |lineOffset t 0 (cutSite L m (round ((v.2 0 : ℝ) + t * ((m * L : ℝ) - v.1))) - z)| ≤
        max Cwin 5 * W :=
    (encounter_abs_lineOffset_le t (encounter_layerEnd_rounding t L v m) hv').trans
      ((show 1 / 2 + 4 * W ≤ 5 * W by linarith only [hW]).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hW)))
  obtain ⟨⟨p, hp, hp', hps⟩, q, hq, hq', hqs⟩ := hends
  obtain ⟨p', hp₁, hp₁', hp₁s⟩ := hwalk (κ - 2 * ρ) l ya _ le_rfl (by omega) (by omega)
    (ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (hround l)
  obtain ⟨q', hq₁, hq₁', hq₁s⟩ := hwalk (l + 1) (κ + 2 * ρ) _ yb (by omega) le_rfl (by omega)
    (hround (l + 1)) (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hband (x : Vertex 1) (hx : |lineOffset t 0 (x - v)| ≤ W) :
      |lineOffset t 0 (x - z)| ≤ 5 * W :=
    (encounter_abs_lineOffset_le t hx hv').trans_eq (by ring)
  obtain ⟨hpl, hpc, hpw⟩ := encounter_append_connection μ t ω z (a := κ - 2 * ρ) (b := l) (c :=
    l + 1)
    (by omega) (by omega) p' p
    hp₁ hp hp₁' hp' hp₁s (fun x hx => hband x (hps x hx))
  obtain ⟨hql, hqc, hqw⟩ := encounter_append_connection μ t ω z (a := l) (b := l + 1) (c :=
    κ + 2 * ρ)
    (by omega) (by omega) q q'
    hq hq₁ hq' hq₁' (fun x hx => hband x (hqs x hx)) hq₁s
  have hcost : Ca * Q + Q ≤ C₀ * Q := by
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hCa hQ
  have hwid : max (Cb * W) (5 * W) ≤ C₀ * W := max_le
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hCb) (zero_le_one.trans hW))
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hCb) (zero_le_one.trans hW))
  rw [add_comm Q] at hqc
  rw [max_comm (5 * W)] at hqw
  exact ⟨p'.append p, q.append q', hpl, hql, hpc.trans hcost, hqc.trans hcost,
    fun x hx => (hpw x hx).trans hwid, fun x hx => (hqw x hx).trans hwid⟩

end FPPCurvature
