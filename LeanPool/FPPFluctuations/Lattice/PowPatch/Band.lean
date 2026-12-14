/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! Euclidean coordinates and strip margins for the switch band. -/

public section

namespace FPPLattice

open CurvatureVariance

theorem powPatch_inner_coords (u v : Pt 1) :
    inner ℝ u v = u.fst * v.fst + u.snd 0 * v.snd 0 := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial]
  change v.fst * u.fst + v.snd 0 * u.snd 0 = _
  ring

private theorem powPatch_normSq_coords (v : Pt 1) (hv : ‖v‖ = 1) :
    v.fst ^ 2 + v.snd 0 ^ 2 = 1 := by
  have h := real_inner_self_eq_norm_sq v
  rw [powPatch_inner_coords, hv] at h
  nlinarith only [h]

theorem powPatch_perp_unit (v : Pt 1) (hv : ‖v‖ = 1) :
    ‖pt2 (-(v.snd 0)) v.fst‖ = 1 := by
  rw [apGeom_pt2_norm, neg_sq, add_comm, powPatch_normSq_coords v hv, Real.sqrt_one]

theorem powPatch_inner_perp (v : Pt 1) :
    inner ℝ v (pt2 (-(v.snd 0)) v.fst) = 0 := by
  rw [powPatch_inner_coords]
  change v.fst * (-v.snd 0) + v.snd 0 * v.fst = 0
  ring

/-- Resolving a vector against a Euclidean unit direction and its counterclockwise normal. -/
theorem powPatch_coord_decompose (u v : Pt 1) (hv : ‖v‖ = 1) :
    u = inner ℝ u v • v + inner ℝ u (pt2 (-(v.snd 0)) v.fst) • pt2 (-(v.snd 0)) v.fst := by
  rw [powPatch_inner_coords u v, powPatch_inner_coords u (pt2 _ _)]
  have h := powPatch_normSq_coords v hv
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change u.fst = (u.fst * v.fst + u.snd 0 * v.snd 0) * v.fst +
        (u.fst * (-v.snd 0) + u.snd 0 * v.fst) * (-v.snd 0)
    linear_combination -u.fst * h
  · apply PiLp.ext
    intro j
    fin_cases j
    change u.snd 0 = (u.fst * v.fst + u.snd 0 * v.snd 0) * v.snd 0 +
        (u.fst * (-v.snd 0) + u.snd 0 * v.fst) * v.fst
    linear_combination -u.snd 0 * h

/-- All band points lie in the `3S` ball. In the terminal-face case, a positive longitudinal
component of at least one half forces the band strictly to the left of the switch column. -/
theorem powPatch_band_margins {z x : Vertex 1} {v : Pt 1} {S ε : ℝ}
    (hv : ‖v‖ = 1) (hS : 12 ≤ S) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hx : PowPatchBand z v S ε x) :
    ‖point x - point z‖ ≤ 3 * S ∧
      (1 / 2 ≤ v.fst → (x.1 : ℝ) < (z.1 : ℝ)) := by
  let d := point x - point z
  let p := pt2 (-(v.snd 0)) v.fst
  let ξ := inner ℝ d v
  let η := inner ℝ d p
  obtain ⟨hl, hu, hη, hη'⟩ : -2 * S - 3 ≤ ξ ∧ ξ ≤ -S + 3 ∧
      ε * S / 2 ≤ η ∧ η ≤ 2 * ε * S := hx
  have hS₀ : 0 ≤ S := by linarith only [hS]
  have hξ : ξ ≤ 0 := by linarith only [hu, hS]
  have hη₀ : 0 ≤ η := (by positivity : 0 ≤ ε * S / 2).trans hη
  have hp : ‖p‖ = 1 := powPatch_perp_unit v hv
  have hd : d = ξ • v + η • p := powPatch_coord_decompose d v hv
  have hnorm := norm_add_le (ξ • v) (η • p)
  rw [norm_smul, norm_smul, hv, hp, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos hξ, abs_of_nonneg hη₀, ← hd] at hnorm
  have hεS := mul_le_mul_of_nonneg_right hε' hS₀
  refine ⟨by linarith only [hnorm, hl, hη', hεS, hS], ?_⟩
  intro hv₁
  have hprod := mul_le_mul_of_nonpos_left hv₁ hξ
  have hsnd := (stripCompare_abs_snd_le_norm v).trans_eq hv
  have hprod' := mul_le_mul_of_nonneg_left (abs_le.mp hsnd).1 hη₀
  have hcoord := congrArg (fun w : Pt 1 => w.fst) hd
  change (x.1 : ℝ) - (z.1 : ℝ) = ξ * v.fst + η * (-v.snd 0) at hcoord
  nlinarith only [hcoord, hprod, hprod', hu, hη', hεS, hS]

/-- The transversal and its adjacent column fit inside the strip around each band vertex. -/
theorem powPatch_band_neighborhood_inStrip {n : ℕ} {z x y : Vertex 1} {v : Pt 1} {S ε : ℝ}
    (hz : InStrip 0 n z) (hzleft : 20 * S < (z.1 : ℝ))
    (hright : 10 * S ≤ (n : ℝ) - z.1 ∨ 1 / 2 ≤ v.fst)
    (hv : ‖v‖ = 1) (hS : 100 ≤ S) (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hx : PowPatchBand z v S ε x) (hy : ‖point y - point x‖ ≤ 5 * ε * S + 2) : InStrip 0 n y := by
  have hn := (powPatch_band_margins hv (by linarith only [hS]) hε (by linarith only [hε']) hx).1
  have hεS := mul_le_mul_of_nonneg_right hε' (by linarith only [hS] : 0 ≤ S)
  have hcoord := (stripCompare_abs_fst_le_norm (point x - point z)).trans hn
  have hycoord := (stripCompare_abs_fst_le_norm (point y - point x)).trans hy
  change |(x.1 : ℝ) - z.1| ≤ _ at hcoord
  change |(y.1 : ℝ) - x.1| ≤ _ at hycoord
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) ≤ y.1 by
      linarith only [(abs_le.mp hcoord).1, (abs_le.mp hycoord).1, hzleft, hεS, hS])
  · rcases hright with hfar | hpos
    · exact_mod_cast (show (y.1 : ℝ) ≤ n by
        linarith only [(abs_le.mp hcoord).2, (abs_le.mp hycoord).2, hfar, hεS, hS])
    · let d := point x - point z
      let p := pt2 (-(v.snd 0)) v.fst
      let ξ := inner ℝ d v
      let η := inner ℝ d p
      obtain ⟨_, hξ, hη, hη'⟩ : -2 * S - 3 ≤ ξ ∧ ξ ≤ -S + 3 ∧
          ε * S / 2 ≤ η ∧ η ≤ 2 * ε * S := hx
      have hη₀ : 0 ≤ η := (by positivity : 0 ≤ ε * S / 2).trans hη
      have hξ₀ : ξ ≤ 0 := by linarith only [hξ, hS]
      have hp := mul_le_mul_of_nonpos_left hpos hξ₀
      have hsnd := (stripCompare_abs_snd_le_norm v).trans_eq hv
      have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hsnd).1 hη₀
      have hd := congrArg (fun w : Pt 1 => w.fst) (powPatch_coord_decompose d v hv)
      change (x.1 : ℝ) - z.1 = ξ * v.fst + η * (-v.snd 0) at hd
      have hzR : (z.1 : ℝ) ≤ n := by exact_mod_cast hz.2
      exact_mod_cast (show (y.1 : ℝ) ≤ n by
        linarith only [hd, hp, hmul, hξ, hη', hεS, hS, hzR, (abs_le.mp hycoord).2])

end FPPLattice
