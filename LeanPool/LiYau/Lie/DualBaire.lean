/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import LeanPool.LiYau.Lie.Dual
public import LeanPool.LiYau.Lie.Grading

/-! # Local boundedness by Baire category, then continuity by one dilation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s : ℝ} {κ : Type*} [Fintype κ]
namespace Reachable
variable (h : Reachable V)
include h

theorem dilate (G : Grading V κ) (x y : X) :
    dual V x y ≤ dual V (G.T x) (G.T y) / 2 := by
  apply (h.lub x y).2
  rintro _ ⟨f,c,k,rfl⟩
  have q : ∀ z, horizontalPair V ((2:ℝ) • (f ∘ G.T.symm)) ((2:ℝ) • (f ∘ G.T.symm)) z ≤ 1 := by
    intro z
    have e := G.first.pair G.smooth (c.comp G.inverse) (G.T.symm z)
    have eq : (f ∘ G.T.symm) ∘ G.T.toMulEquiv = f := by
      funext y
      exact congrArg f (G.T.symm_apply_apply y)
    change horizontalPair V ((f ∘ G.T.symm) ∘ G.T.toMulEquiv)
      ((f ∘ G.T.symm) ∘ G.T.toMulEquiv) (G.T.symm z) =
        2^2 * horizontalPair V (f ∘ G.T.symm) (f ∘ G.T.symm) (G.T (G.T.symm z)) at e
    rw [eq,G.T.apply_symm_apply] at e
    rw [pair_scale V (c.comp G.inverse),← e]
    exact k _
  have i := (h.lub (G.T x) (G.T y)).1 ⟨_,contMDiff_const.mul (c.comp G.inverse),q,rfl⟩
  apply (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
  simpa [mul_sub] using i

variable [LocallyCompactSpace X] [IsTopologicalGroup X]
theorem bounded : ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in 𝓝 (1:X), dual V 1 x ≤ r := by
  let B := fun n : ℕ => {x : X | dual V 1 x ≤ n}
  have u : ⋃ n, B n = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr (exists_nat_ge (dual V 1 x))
  obtain ⟨n,x,i⟩ := nonempty_interior_of_iUnion_of_closed (f:=B) (fun n => h.closed 1 n) u
  have y : B n ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp i
  refine ⟨2*n+1,by positivity,?_⟩
  have l : ∀ᶠ z : X in 𝓝 1, x*z ∈ B n :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using y)
  filter_upwards [l] with z hz
  have a : dual V 1 x ≤ n := interior_subset i
  have b : dual V 1 (x*z) ≤ n := hz
  have e := h.triangle x 1 (x*z)
  rw [h.symm x 1] at e
  rw [← h.left x,mul_one]
  linarith

theorem small (G : Grading V κ) (x : X) (p : 0 < r) :
    ∀ᶠ y in 𝓝 x, dual V x y < r := by
  obtain ⟨M,q,v⟩ := h.bounded
  have k (n : ℕ) : ∀ᶠ y in 𝓝 (1:X), dual V 1 y ≤ (1/2:ℝ)^n * M := by
    induction n with
    | zero => simpa using v
    | succ n ih =>
      have t : Tendsto G.T (𝓝 1) (𝓝 1) := by
        have continuousMap : Continuous (G.T : X → X) := G.T.continuous
        simpa only [map_one] using continuousMap.tendsto (1 : X)
      filter_upwards [t.eventually ih] with y hy
      have l := h.dilate G 1 y
      rw [map_one] at l
      rw [pow_succ]
      linarith
  obtain ⟨n,j⟩ := exists_pow_lt_of_lt_one (div_pos p q) (by norm_num : (1/2:ℝ) < 1)
  have l : Tendsto (fun y => x⁻¹*y) (𝓝 x) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_id).tendsto (f:=fun y => x⁻¹*y) x
  filter_upwards [l.eventually (k n)] with y hy
  rw [← h.left x⁻¹,inv_mul_cancel]
  exact hy.trans_lt ((lt_div_iff₀ q).mp j)

end Reachable
end Horizontal
end
end LiYau
