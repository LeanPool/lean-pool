/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import LeanPool.LiYau.Vector.Distribution

/-! # Locality and closability of the horizontal derivatives -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ]

theorem zero_on (D : HasAdjoints μ V) (a : Space μ V) (i : ι) {U : Set X} (o : IsOpen U) (r : ℝ)
    (e : ∀ᵐ x ∂μ, x ∈ U → read μ V none a x = r) :
    ∀ᵐ x ∂μ, x ∈ U → read μ V (some i) a x = 0 := by
  obtain ⟨A,div⟩ := D i
  apply o.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
    (((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn U)
  intro g d l k
  have p : (∫ x, A x * g x * read μ V none a x ∂μ) = (∫ x, A x * g x ∂μ) * r := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    by_cases j : x ∈ tsupport g
    · rw [hx (k j)]
    · simp [image_eq_zero_of_notMem_tsupport j]
  have q : (∫ x, horizontal (V i) g x * read μ V none a x ∂μ) =
      (∫ x, horizontal (V i) g x ∂μ) * r := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    by_cases j : x ∈ tsupport g
    · rw [hx (k j)]
    · simp [off _ j]
  have b := distribution a i d l div
  rw [p,q,div.2 g d l,add_eq_right] at b
  exact b

theorem injective (μ : Measure X) [IsLocallyFiniteMeasure μ] (V : ι →
  Field I X) (D : HasAdjoints μ V) :
    Function.Injective (form μ V).j := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a e
  apply Subtype.ext
  apply PiLp.ext
  intro j
  cases j with
  | none => exact e
  | some i =>
    have z : ∀ᵐ x ∂μ, x ∈ univ → read μ V none a x = 0 := by
      change read μ V none a = 0 at e
      rw [e]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx _
      exact hx
    change read μ V (some i) a = 0
    apply Lp.ext
    filter_upwards [zero_on D a i isOpen_univ 0 z,Lp.coeFn_zero ℝ 2 μ] with x hx hy
    exact (hx trivial).trans hy.symm

theorem local_energy (D : HasAdjoints μ V) {U : Set X} (o : IsOpen U) {a b : Space μ V}
    (t : (form μ V).Test U b) (r : ℝ) (e : ∀ᵐ x ∂μ, x ∈ U → (form μ V).j a x = r) :
    (form μ V).energy a b = 0 := by
  obtain ⟨K,k,s,y⟩ := t
  rw [energy]
  apply Finset.sum_eq_zero
  intro i _
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [zero_on D a i o r e,zero_on D b i k.isClosed.isOpen_compl 0 y] with x hx hy
  change read μ V (some i) b x * read μ V (some i) a x = 0
  by_cases j : x ∈ K
  · rw [hx (s j),mul_zero]
  · rw [hy j,zero_mul]

end VectorForm
end
end LiYau
