/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A short free geodesic from an interior vertex supplies a square-and-strip comparison. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem locTest_isStripWalk_of_length_lt {N : ℤ} {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) (hx₁ : (γ.length : ℝ) < x.1)
    (hx₂ : (γ.length : ℝ) < (N : ℝ) - x.1) :
    IsStripWalk 0 N γ := by
  have hins (z : Vertex 1) (hz : z ∈ γ.support) : 0 < z.1 ∧ z.1 < N := by
    have hh := (stripCompare_abs_fst_le_norm (point z - point x)).trans
      (norm_point_sub_le_length_of_mem γ hz)
    change |(z.1 : ℝ) - x.1| ≤ (γ.length : ℝ) at hh
    obtain ⟨hl, hu⟩ := abs_le.mp hh
    have ho₁ : (0 : ℝ) < z.1 := by linarith only [hl, hx₁]
    have ho₂ : (z.1 : ℝ) < N := by linarith only [hu, hx₂]
    exact ⟨by exact_mod_cast ho₁, by exact_mod_cast ho₂⟩
  intro d hd
  have hfst := hins _ (γ.dart_fst_mem_support_of_mem_darts hd)
  have hsnd := hins _ (γ.dart_snd_mem_support_of_mem_darts hd)
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact ⟨hfst.1.le, hfst.2.le⟩
    · exact ⟨hsnd.1.le, hsnd.2.le⟩
  · rintro ⟨c, hc, h⟩
    have he := h _ (Sym2.mem_mk_left d.fst d.snd)
    rcases hc with hc | hc
    · change c = 0 at hc
      exact hfst.1.ne' (he.trans hc)
    · have he' : c = N := hc
      exact hfst.2.ne (he.trans he')

theorem locTest_squareTime_eq_free_of_interior_geodesic {Cs R : ℝ}
    {N : ℤ} {p x y : Vertex 1} {ω : Config 1}
    (hx : ‖point x - point p‖ ≤ 2 * R)
    (γ : (latticeGraph 1).Walk x y) (hcost : walkCost ω γ = passageTime ω x y)
    (h₁ : (γ.length : ℝ) < x.1) (h₂ : (γ.length : ℝ) < (N : ℝ) - x.1)
    (hCs : (γ.length : ℝ) + 2 * R ≤ Cs * R) :
    squareTime Cs p R N true ω x y = passageTime ω x y := by
  refine le_antisymm ?_ (passageTime_le_squareTime Cs p R N true ω x y)
  rw [← hcost]
  exact squareTime_le_walkCost ω γ (locTest_support_in_square hx γ hCs)
    (fun _ => locTest_isStripWalk_of_length_lt γ h₁ h₂)

theorem locTest_squareTime_strip_real_triangle {Cs R : ℝ} {p x y z : Vertex 1}
    {N : ℤ} {ω : Config 1}
    (hxy : squareTime Cs p R N true ω x y < ⊤)
    (hyz : squareTime Cs p R N true ω y z < ⊤) :
    (squareTime Cs p R N true ω x z).toReal ≤
      (squareTime Cs p R N true ω x y).toReal + (squareTime Cs p R N true ω y z).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy.ne, hyz.ne⟩)
    (squareTime_strip_triangle Cs p R N ω x y z)
  rwa [ENNReal.toReal_add hxy.ne hyz.ne] at h

end FPPLattice
