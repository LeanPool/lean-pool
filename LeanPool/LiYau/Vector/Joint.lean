/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Generator
public import LeanPool.LiYau.Smooth.Parameter

/-! # Joint smoothness of horizontal and time derivatives on open neighborhoods -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)

open Function Bundle

/-- The derivative in the time variable at a fixed spatial point. -/
def dt (u : ℝ → X → ℝ) (s : ℝ) (x : X) := deriv (fun z => u z x) s

/-- The spatial directional derivative along a fixed vector field. -/
def diff (v : Field I X) (u : ℝ → X → ℝ) (s : ℝ) := horizontal v (u s)

/-- Joint smoothness in a neighborhood of the time-space point. -/
def Joint (I : ModelWithCorners ℝ E H) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  ∀ᶠ q : ℝ × X in 𝓝 (t,x), ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ u.uncurry q

omit [IsManifold I ∞ X] in
theorem Joint.space (h : Joint I u t x) : CMDiffAt ∞ (u t) x :=
  h.self_of_nhds.comp x (contMDiffAt_const.prodMk contMDiffAt_id)

omit [IsManifold I ∞ X] in
theorem Joint.time (h : Joint I u t x) :
    HasDerivAt (fun z => u z x) (dt u t x) t := by
  have a : ContMDiffAt S S ∞ (fun z => u z x) t :=
    h.self_of_nhds.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  exact (a.contDiffAt.differentiableAt (by simp)).hasDerivAt

theorem Joint.dt (h : Joint I u t x) : Joint I (VectorForm.dt u) t x := by
  filter_upwards [h] with ⟨s,y⟩ hs
  have j := (smooth_partial hs).clm_apply (contMDiffAt_const (c:=(1:ℝ)))
  exact j

theorem Joint.diff (h : Joint I u t x) (v : Field I X) : Joint I (VectorForm.diff v u) t x := by
  let a := fun z : ℝ => (TotalSpace.mk' ℝ z 0 : TangentBundle S ℝ)
  let b := fun y : X => (v.val y : TangentBundle I X)
  let D := (equivTangentBundleProd S ℝ I X).symm
  have i : CMDiff ∞ a := contMDiff_zeroSection _ _
  have j : CMDiff ∞ b := v.property
  have k : CMDiff ∞ D := contMDiff_equivTangentBundleProd_symm
  have l := k.comp ((i.comp contMDiff_fst).prodMk (j.comp contMDiff_snd))
  let V (q : ℝ × X) : TangentSpace P q := (0, v.val q.2)
  have r : ContMDiff P (P).tangent ∞ (fun q : ℝ × X => (⟨q,V q⟩ : TangentBundle P (ℝ × X))) := by
    exact l
  filter_upwards [h.eventually_nhds] with ⟨s,y⟩ hs
  apply (hs.self_of_nhds.mvfderiv (r (s,y)) (by simp)).congr_of_eventuallyEq
  filter_upwards [hs] with ⟨z,w⟩ hz
  change mvfderiv I (u z) w (v.val w) = mvfderiv P u.uncurry (z,w) (V (z,w))
  change mfderiv I S (u z) w (v.val w) = mfderiv P S u.uncurry (z,w) (V (z,w))
  rw [mfderiv_prod_eq_add_apply (hz.mdifferentiableAt (by simp))]
  change mfderiv I S (u z) w (v.val w) =
    mfderiv S S (fun q => u q w) z (0 : TangentSpace S z) + mfderiv I S (u z) w (v.val w)
  rw [map_zero, zero_add]

end VectorForm
end
end LiYau
