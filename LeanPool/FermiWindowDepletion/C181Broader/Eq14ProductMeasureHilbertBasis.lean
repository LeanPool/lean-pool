/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ProductLpInnerAndTotal
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Eq14 Product Measure Hilbert Basis -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace C181Broader

private theorem eq14_orthonormal_basis_countable {J Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [TopologicalSpace.SeparableSpace Y]
    (c : HilbertBasis J ℂ Y) : Countable J := by
  classical
  let B (j : J) := Metric.ball (c j) (1 / 2 : ℝ)
  refine Pairwise.countable_of_isOpen_disjoint (s := B) ?_
    (fun _ => Metric.isOpen_ball) (fun j => ⟨c j, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  change Disjoint (B i) (B j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi : dist x (c i) < (1 / 2 : ℝ) := hxi
  have hj : dist x (c j) < (1 / 2 : ℝ) := hxj
  have hc := (orthonormal_iff_ite.mp c.orthonormal) i j
  rw [ite_eq_right hij] at hc
  have hSq : dist (c i) (c j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hc, c.orthonormal.norm_eq_one i,
      c.orthonormal.norm_eq_one j]
    norm_num
  have hDist : dist (c i) (c j) < 1 := calc
    _ ≤ dist (c i) x + dist x (c j) := dist_triangle _ _ _
    _ < (1 / 2 : ℝ) + (1 / 2 : ℝ) := add_lt_add (by simpa only [dist_comm] using hi) hj
    _ = 1 := by norm_num
  have hLe := pow_le_pow_left₀ dist_nonneg hDist.le 2
  nlinarith only [hSq, hLe]

private theorem eq14_native_product_Lp_representative {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    MemLp (fun z : X × Y => u z.1 * v z.2) 2 (μ.prod ν) := by
  have hStrong : AEStronglyMeasurable (fun z : X × Y => u z.1 * v z.2) (μ.prod ν) :=
    (Lp.aestronglyMeasurable u).comp_fst.mul (Lp.aestronglyMeasurable v).comp_snd
  have hu := (Lp.memLp u).integrable_norm_pow (p := 2) two_ne_zero
  have hv := (Lp.memLp v).integrable_norm_pow (p := 2) two_ne_zero
  exact (memLp_two_iff_integrable_sq_norm hStrong).2 (by
    simpa only [norm_mul, mul_pow] using hu.mul_prod hv)

/-- Product Hilbert basis on the actual product of two finite measures.
The exact a.e. product representatives are returned. Applied to the App. B
apertures, these measures are the true restricted Lebesgue measures, and
the right factor is countably generated; no artificial screening or
approximation of the native aperture is used. -/
theorem eq14_product_measure_hilbertBasis {X Y I J : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) (c : HilbertBasis J ℂ (Lp ℂ 2 ν)) :
    ∃ d : HilbertBasis (I × J) ℂ (Lp ℂ 2 (μ.prod ν)),
      ∀ i j, ⇑(d (i, j)) =ᵐ[μ.prod ν] fun z => b i z.1 * c j z.2 := by
  classical
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : Countable J := eq14_orthonormal_basis_countable c
  let T (p : I × J) :=
    (eq14_native_product_Lp_representative μ ν (b p.1) (c p.2)).toLp
      (fun z : X × Y => b p.1 z.1 * c p.2 z.2)
  have hT (i : I) (j : J) : ⇑(T (i, j)) =ᵐ[μ.prod ν] fun z => b i z.1 * c j z.2 :=
    (eq14_native_product_Lp_representative μ ν (b i) (c j)).coeFn_toLp
  have hMul (i i' : I) (j j' : J) :
      inner ℂ (T (i, j)) (T (i', j')) = inner ℂ (b i) (b i') * inner ℂ (c j) (c j') := by
    simp only [L2.inner_def]
    calc
      _ = ∫ z : X × Y, inner ℂ (b i z.1) (b i' z.1) *
          inner ℂ (c j z.2) (c j' z.2) ∂(μ.prod ν) := by
        apply integral_congr_ae
        filter_upwards [hT i j, hT i' j'] with z hz hz'
        simp only [hz, hz', RCLike.inner_apply', map_mul]
        ac_rfl
      _ = _ := integral_prod_mul (μ := μ) (ν := ν)
        (fun x : X => inner ℂ (b i x) (b i' x))
        (fun y : Y => inner ℂ (c j y) (c j' y))
  have hOrth : Orthonormal ℂ T := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, j⟩ ⟨i', j'⟩
    rw [hMul, (orthonormal_iff_ite.mp b.orthonormal) i i',
      (orthonormal_iff_ite.mp c.orthonormal) j j']
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  let S := (Submodule.span ℂ (range T)).topologicalClosure
  have hBot : Sᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff (Sᗮ)).2
    intro w hw
    apply eq14_product_family_total μ ν b c T hT w
    intro i j
    apply (S.mem_orthogonal w).mp hw
    exact (Submodule.span ℂ (range T)).le_topologicalClosure
      (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hTop : S = ⊤ := (Submodule.orthogonal_eq_bot_iff (K := S)).mp hBot
  have hDense : ⊤ ≤ (Submodule.span ℂ (range T)).topologicalClosure := hTop.ge
  let d := HilbertBasis.mk hOrth hDense
  have hd : ⇑d = T := HilbertBasis.coe_mk hOrth hDense
  refine ⟨d, fun i j => ?_⟩
  rw [show d (i, j) = T (i, j) from congrFun hd (i, j)]
  exact hT i j

end C181Broader
