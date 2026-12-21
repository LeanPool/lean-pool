/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSmoothDetect

/-! # Native Smooth Partial -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells

namespace Smooth

theorem proj_add (x y : CoverPt) : projectPt (x + y) = projectPt x + projectPt y :=
  Prod.ext (map_add quotient _ _) (AddCircle.coe_add _ _ _)
theorem proj_sub (x y : CoverPt) : projectPt (x - y) = projectPt x - projectPt y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← proj_add, sub_add_cancel]
theorem proj_quot : Topology.IsQuotientMap projectPt := by
  have a (t : ℝ) : IsOpenMap (fun x : ℝ => (x : AddCircle t)) :=
    QuotientAddGroup.isOpenMap_coe
  have b : IsOpenMap quotient :=
    ((a (2 * Real.pi)).prodMap (a 1)).comp (Homeomorph.finTwoArrow (X := ℝ)).isOpenMap
  exact
    (b.prodMap (a 1)).isQuotientMap (continuous_quotient.prodMap (AddCircle.continuous_mk' _))
      (fun q => ⟨_, project_repr q⟩)

/-- Bundles a smooth complex function on the cover that descends to the quotient. -/
structure Func where
  /-- Gives the underlying complex function on the real cover. -/
  f : CoverPt → ℂ
  c : ContDiff ℝ ∞ f
  desc : ∀ {x y}, projectPt x = projectPt y → f x = f y
namespace Func
variable (g : Func)
/-- Descends the smooth function to a continuous map on the quotient. -/
def down : Space where
  toFun q := g.f (reprPt q)
  continuous_toFun :=
    proj_quot.continuous_iff.mpr
      (by
        convert g.c.continuous using 1
        exact funext fun x => g.desc (project_repr (projectPt x)))
theorem read (x : CoverPt) : g.down (projectPt x) = g.f x :=
  g.desc (project_repr _)
theorem partial_eq (i : Axis) (x : CoverPt) : partialC i g.f x = fderiv ℝ g.f x (basis i) := by
  have a : HasDerivAt (fun t : ℝ => x + t • basis i) (basis i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (basis i)).const_add x)
  have u :=
    (g.c.differentiable (by simp) (x + (0 : ℝ) • basis i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      a
  simpa [partialC, Function.comp_def] using u.deriv
/-- Takes the partial derivative along a coordinate axis of the cover. -/
def d (i : Axis) : Func where
  f := partialC i g.f
  c := by
    rw [funext (g.partial_eq i)]
    exact (g.c.fderiv_right (by simp)).clm_apply contDiff_const
  desc := by
    intro x y h
    unfold partialC
    exact
      congrArg (fun f : ℝ → ℂ => deriv f 0)
        (funext fun t => g.desc (by rw [proj_add, proj_add, h]))
/-- Sends a quotient point q to the descended function at z − q. -/
def shift (z : Pt) : Space :=
  ⟨fun q => g.down (z - q), by fun_prop⟩
theorem shift_c : Continuous g.shift :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (g.down.continuous.comp (continuous_fst.sub continuous_snd))
theorem shift_read (x : CoverPt) (y : Pt) : g.shift (projectPt x) y = g.f (x - reprPt y) := by
  rw [← read, proj_sub, project_repr]
  rfl
theorem shift_d (x : CoverPt) (y : Pt) (i : Axis) (t : ℝ) :
    HasDerivAt (fun u : ℝ => g.shift (projectPt (x + u • basis i)) y)
      ((g.d i).shift (projectPt (x + t • basis i)) y) t := by
  simp_rw [shift_read]
  have h (s : ℝ) : HasDerivAt (fun u : ℝ => x + u • basis i - reprPt y) (basis i) s := by
    simpa using ((((hasDerivAt_id' s).smul_const (basis i)).const_add x).sub_const (reprPt y))
  change HasDerivAt _ (partialC i g.f _) _
  rw [partial_eq]
  exact (g.c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (h t)
end Func

end Smooth
end C201.AppendixB.Selector.Common.Restart
