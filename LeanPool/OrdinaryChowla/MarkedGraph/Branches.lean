/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Adapted.Many
public import LeanPool.OrdinaryChowla.Vertical.Statement
public import LeanPool.OrdinaryChowla.MarkedGraph.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Putting the vertical reduction on the terminal scale -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d k : ℕ} {G : Geometry s d}

/-- A nonabelian outcome cannot occur in step zero or one. -/
theorem step_two_of_nonabelian (hna : ¬ ∀ x y : G.L, ⁅x, y⁆ = 0) : 2 ≤ s := by
  by_contra! hl
  apply hna
  intro x y
  have hx : x ∈ G.model.filtration.layer 1 := by simp [G.model.filtration.one_eq_top]
  have hy : y ∈ G.model.filtration.layer 1 := by simp [G.model.filtration.one_eq_top]
  have hxy : ⁅x, y⁆ ∈ G.model.filtration.layer (1 + 1) := G.model.filtration.lie_mem hx hy
  have ht : ⁅x, y⁆ ∈ G.model.filtration.layer (s + 1) :=
    G.model.filtration.antitone (by omega) hxy
  rw [G.model.filtration.terminal, Submodule.mem_bot] at ht
  exact ht

/-- The scalar alternative is stated at positive degree even in step zero. -/
def ScalarBlocks (D : Scene) (s k : ℕ) : Prop :=
  D.Many (rate D.x k)
    (fun u f => ∃ P, Abelian.Test (s + 1) D.h u (rate D.x k) P f)

/-- Many blocks carry a native niltest with vertical character. -/
def VerticalBlocks (D : Scene) (G : Geometry s d) (k : ℕ) : Prop :=
  D.Many (rate D.x k)
    (fun u f => ∃ T : Nil G, Native G D.h (log (rate D.x k)) u f T ∧ VerticalTest T)

private theorem vertical_blocks_of {p : ℝ} (hp : p ≤ log (rate D.x k))
    (h : D.Many (exp p)
      (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧ VerticalTest T)) :
    VerticalBlocks D G k := by
  have ht : exp p ≤ rate D.x k :=
    (exp_le_exp.mpr hp).trans_eq (exp_log (rate_pos ..))
  refine h.transfer ht ?_
  rintro u f hl ⟨T, hT, hv⟩
  exact ⟨f, ⟨T, hT.mono hp, hv⟩, hl.mono ht⟩

private theorem drop_of {p : ℝ} (hp : p ≤ log (rate D.x k))
    (h : ∃ n < d, ∃ E : Geometry s n, E.model.GeometryComplexityLE p ∧
      D.Many (exp p) (NativeTest E D.h p)) : Drop D d s k := by
  obtain ⟨n, hn, E, _, hm⟩ := h
  have ht : exp p ≤ rate D.x k :=
    (exp_le_exp.mpr hp).trans_eq (exp_log (rate_pos ..))
  refine ⟨s, n, le_rfl, hn, E, Scene.Many.transfer hm ht ?_⟩
  rintro u f hl ⟨T, hT⟩
  exact ⟨f, ⟨T, hT.mono hp⟩, hl.mono ht⟩

private theorem scalar_blocks_of {p : ℝ} (hp : p ≤ log (rate D.x k))
    (h : D.Many (exp p) (fun u f => ∃ P, Abelian.Test s D.h u (exp p) P f)) :
    ScalarBlocks D s k := by
  have ht : exp p ≤ rate D.x k :=
    (exp_le_exp.mpr hp).trans_eq (exp_log (rate_pos ..))
  refine h.transfer ht ?_
  rintro u f hl ⟨P, hP⟩
  exact ⟨f, ⟨P, ⟨hP.degree.trans (Nat.le_succ _), (hP.mono ht).data⟩⟩, hl.mono ht⟩

/-- Growth of the terminal rates absorbs all losses from selecting
a vertical component, with an explicit change in the exponent. -/
theorem vertical_blocks (a b B C : ℝ) (j s F k : ℕ) (hF : 2 ≤ F)
    (hred : Vertical.Reduction s F) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d},
      Bad D G k →
      ScalarBlocks D s ((k + 1) * F) ∨ Drop D d s ((k + 1) * F) ∨
      ((¬ ∀ x y : G.L, ⁅x, y⁆ = 0) ∧ Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
        G.model.GeometryComplexityLE (log (rate D.x ((k + 1) * F))) ∧
        VerticalBlocks D G ((k + 1) * F)) := by
  filter_upwards [window, log_rad_tendsto.eventually_ge_atTop 1,
    large_x.eventually (rate_comp k F)] with D hw hr hbound
  intro d G h
  have hy := Scene.y_pos hw.1
  have hgeom := Adapted.geometry_of_many hy
    (show D.Many (rate D.x k) (NativeTest G D.h (log (rate D.x k))) from h)
  have hp : 1 ≤ log (rate D.x k) := by
    rw [rate, Real.log_exp]
    exact one_le_pow₀ hr
  have he : D.Many (exp (log (rate D.x k))) (NativeTest G D.h (log (rate D.x k))) := by
    rw [Real.exp_log (rate_pos ..)]
    exact h
  rcases hred hp hw.1.h_pos hy hgeom he with hab|hd|⟨hna, hcent, hvert⟩
  · exact .inl (scalar_blocks_of hbound hab)
  · exact .inr (.inl (drop_of hbound hd))
  · have hk' : k ≤ (k + 1) * F := by
      have hm := Nat.mul_le_mul_left (k + 1) (show 1 ≤ F by omega)
      omega
    have hg := hgeom.mono G.model (Real.log_le_log (rate_pos ..) (rate_mono hr hk'))
    exact .inr (.inr ⟨hna, hcent, hg, vertical_blocks_of hbound hvert⟩)

end Chowla.Terminal
