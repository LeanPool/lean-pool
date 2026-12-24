/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Sheaves.Presheaf

/-! # Dominated L² limits and derivatives with varying representatives -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {X E : Type*} [MeasurableSpace X] {ν : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → Lp E 2 ν} {v : Lp E 2 ν} {f : ι → X → E} {g : X → E} {M : X → ℝ}
    (m : MemLp M 2 ν) (a : ∀ᶠ i in l, ⇑(u i) =ᵐ[ν] f i) (b : ⇑v =ᵐ[ν] g)
    (p : ∀ᶠ i in l, ∀ᵐ x ∂ν, ‖f i x‖ ≤ M x)
    (t : ∀ᵐ x ∂ν, Tendsto (fun i => f i x) l (𝓝 (g x))) : Tendsto u l (𝓝 v) := by
  let F (i) (x) := ‖f i x - g x‖^2
  have j : ∀ᶠ i in l, (fun x => ‖(u i - v) x‖^2) =ᵐ[ν] F i := by
    filter_upwards [a] with i hi
    filter_upwards [hi,b,Lp.coeFn_sub (u i) v] with x hx hy hz
    simp only [F,hz,Pi.sub_apply,hx,hy]
  have z : Tendsto (fun i => ∫ x, F i x ∂ν) l (𝓝 (∫ _ : X, (0:ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (M x + ‖v x‖)^2)
    · filter_upwards [j] with i hi
      exact (((Lp.memLp (u i-v)).norm.integrable_sq).aestronglyMeasurable).congr hi
    · filter_upwards [p] with i hi
      filter_upwards [hi,b] with x hx hy
      unfold F; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hy]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by gcongr)) 2
    · exact (m.add (Lp.memLp v).norm).integrable_sq
    filter_upwards [t] with x hx
    simpa using (hx.sub (tendsto_const_nhds (x := g x))).norm.pow 2
  rw [integral_zero] at z
  have r : Tendsto (fun i => ‖u i - v‖^2) l (𝓝 0) := by
    apply z.congr'
    filter_upwards [j] with i hi
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_congr_ae hi]
    simp only [real_inner_self_eq_norm_sq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using r.sqrt


theorem dominated_deriv {u : ℝ → Lp ℝ 2 ν} {v : Lp ℝ 2 ν} {f g : ℝ → X → ℝ}
    {M : X → ℝ} {J : Set ℝ} {t : ℝ} (o : IsOpen J) (c : Convex ℝ J) (i : t ∈ J)
    (m : MemLp M 2 ν) (a : ∀ s ∈ J, ⇑(u s) =ᵐ[ν] f s) (b : ⇑v =ᵐ[ν] g t)
    (h : ∀ s ∈ J, ∀ x, HasDerivAt (fun r => f r x) (g s x) s)
    (p : ∀ s ∈ J, ∀ x, ‖g s x‖ ≤ M x) : HasDerivAt u v t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have z : J ∈ 𝓝[≠] t := mem_nhdsWithin_of_mem_nhds (o.mem_nhds i)
  apply dominated (f := fun s x => slope (fun r => f r x) t s) m _ b
  · filter_upwards [z,self_mem_nhdsWithin] with s hs ne
    filter_upwards with x
    have j := c.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => f r x) (f' := fun r => g r x)
      (fun r hr => (h r hr x).hasDerivWithinAt) (fun r hr => p r hr x) i hs
    have q : s-t ≠ 0 := sub_ne_zero.mpr ne
    rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr q),mul_comm]
    exact j
  · filter_upwards with x
    exact hasDerivAt_iff_tendsto_slope.mp (h t i x)
  filter_upwards [z] with s hs
  rw [slope_def_module]
  filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (u s-u t),Lp.coeFn_sub (u s) (u t),a s hs,a t i]
    with x hx hy he hf
  rw [hx,Pi.smul_apply,hy,Pi.sub_apply,he,hf,slope_def_module]

end
end LiYau.Book
