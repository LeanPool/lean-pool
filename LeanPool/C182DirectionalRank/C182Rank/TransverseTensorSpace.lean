/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import LeanPool.C182DirectionalRank.C182Rank.TransverseTensorLeakage

/-! A finite-dimensional orthonormal transverse tensor space. Exponential
leakage outside the cube holds for arbitrary superpositions, not only pure
tensors. The global L² mass, not an auxiliary coefficient norm, is used. -/

@[expose] public section
noncomputable section
namespace C182Rank
open Set MeasureTheory FourierTransform
open scoped FourierTransform ENNReal ComplexInnerProductSpace

/-- The points with at least one coordinate in the transverse tail. -/
def transverseCubeTail (a : ℝ) (d : ℕ) : Set (TensorSpace d) :=
  {x | ∃ i, x i ∈ transverseTail a}

theorem tensor_cube_leakage {a B : ℝ} (ha : 0 < a) (M d : ℕ) (hb : 5 * a * ((M : ℝ) + 1) ≤ B)
    (c : (Fin (d + 1) → Fin (M + 1)) → ℂ) :
    let f := tensorSpatial (d+1) (M+1) (basisWave ha M (M+1)) c
    (∫ x in transverseCubeTail a (d+1), ‖f x‖^2) ≤
      ((d+1:ℕ):ℝ) * ((16*a*transverseMass a) * (1/2:ℝ)^M) * ∫ x, ‖f x‖^2 := by
  intro f
  have hcert := actual_tensor_frequency ha M (d+1) hb c
  have hI : Integrable (fun x => ‖f x‖^2) := by
    have hm := inverse_memLp_of_L1_L2 hcert.1 hcert.2.1
    have hfn := funext hcert.2.2.2
    rw [hfn] at hm
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  let D (i : Fin (d+1)) : Set (TensorSpace (d+1)) := {x | x i ∈ transverseTail a}
  have hD (i : Fin (d+1)) : MeasurableSet (D i) := by
    have hT : MeasurableSet (transverseTail a) := measurableSet_le measurable_const
        continuous_abs.measurable
    exact hT.preimage ((PiLp.continuous_apply 2 _ i).measurable)
  let F (x : TensorSpace (d+1)) := ‖f x‖^2
  let U := transverseCubeTail a (d+1)
  have hU : MeasurableSet U := by
    have hE : U = ⋃ i, D i := by ext x; simp [U,D,transverseCubeTail]
    rw [hE]
    exact MeasurableSet.iUnion hD
  have hpos (i : Fin (d+1)) (x : TensorSpace (d+1)) : 0 ≤ (D i).indicator F x :=
    indicator_nonneg (fun y _ => sq_nonneg ‖f y‖) x
  have hi : (∫ x in U, F x) ≤ ∑ i, ∫ x in D i, F x := by
    simp only [← integral_indicator hU,← integral_indicator (hD _)]
    rw [← integral_finsetSum _ (fun i _ => hI.integrableOn.integrable_indicator (hD i))]
    apply integral_mono (hI.integrableOn.integrable_indicator hU)
      (integrable_finsetSum _ (fun i _ => hI.integrableOn.integrable_indicator (hD i)))
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨i,hi⟩ := hx
      rw [indicator_of_mem (show x ∈ U from ⟨i,hi⟩)]
      change F x ≤ ∑ i, (D i).indicator F x
      rw [← indicator_of_mem (show x ∈ D i from hi) F]
      exact Finset.single_le_sum (fun j _ => hpos j x) (Finset.mem_univ i)
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun j _ => hpos j x)
  apply hi.trans
  calc
    _ ≤ ∑ i : Fin (d+1), (16*a*transverseMass a)*(1/2:ℝ)^M*(∫ x, F x) :=
      Finset.sum_le_sum (fun i _ => tensor_coordinate_leakage ha M d hb c i)
    _ = _ := by simp [mul_assoc,F]

/-- The subspace spanned by all products of the transverse basis vectors. -/
def tensorOrthonormalSpan {a : ℝ} (ha : 0 < a) (M J d : ℕ) : Submodule ℂ (TensorL2 d) :=
  Submodule.span ℂ (Set.range (tensorOrthonormalFamily ha M J d))

theorem tensor_span_finrank {a : ℝ} (ha : 0 < a) (M J d : ℕ) :
    Module.finrank ℂ (tensorOrthonormalSpan ha M J d) = J^d := by
  change (Set.range (tensorOrthonormalFamily ha M J d)).finrank ℂ = J^d
  rw [← linearIndependent_iff_card_eq_finrank_span.mp
    (tensor_family_orthonormal ha M J d).linearIndependent]
  simp

theorem tensor_sum_rep {a : ℝ} (ha : 0 < a) (M J d : ℕ) (c : (Fin d → Fin J) → ℂ) :
    ((∑ j, c j • tensorOrthonormalFamily ha M J d j : TensorL2 d) : TensorSpace d → ℂ)
        =ᵐ[volume] tensorSpatial d J (basisWave ha M J) c := by
  have hrep (j : Fin d → Fin J) :
      (tensorOrthonormalFamily ha M J d j : TensorSpace d → ℂ) =ᵐ[volume]
        fun y => ∏ i, basisWave ha M J (j i) (y i) :=
    (tensor_memLp d _ (fun i => transverse_packet_memLp ha M (basisCoeff ha M J (j i)))).coeFn_toLp
  have hsmul (j : Fin d → Fin J) :
      (c j • tensorOrthonormalFamily ha M J d j : TensorL2 d) =ᵐ[volume]
        fun y => c j * ∏ i, basisWave ha M J (j i) (y i) := by
    filter_upwards [hrep j,Lp.coeFn_smul (c j) (tensorOrthonormalFamily ha M J d j)] with y hj hsm
    simpa only [Pi.smul_apply,smul_eq_mul,hj] using hsm
  filter_upwards [ae_all_iff.mpr hsmul,
    Lp.coeFn_finsetSum Finset.univ (fun j => c j • tensorOrthonormalFamily ha M J d j)] with y hy hz
  simpa only [Finset.sum_apply,tensorSpatial,hy] using hz

theorem tensor_span_leakage_L2 {a B : ℝ} (ha : 0 < a) (M d : ℕ) (hb : 5 * a * ((M : ℝ) + 1) ≤ B)
    (v : TensorL2 (d + 1)) (hv : v ∈ tensorOrthonormalSpan ha M (M + 1) (d + 1)) :
    (∫ x in transverseCubeTail a (d+1), ‖v x‖^2) ≤
      ((d+1:ℕ):ℝ) * ((16*a*transverseMass a) * (1/2:ℝ)^M) * ‖v‖^2 := by
  rw [tensorOrthonormalSpan, ← Fintype.range_linearCombination] at hv
  obtain ⟨c,hc⟩ := hv
  rw [Fintype.linearCombination_apply] at hc
  rw [← hc]
  let f := tensorSpatial (d+1) (M+1) (basisWave ha M (M+1)) c
  let V : TensorL2 (d+1) := ∑ j, c j • tensorOrthonormalFamily ha M (M+1) (d+1) j
  have hrep : (V : TensorSpace (d+1) → ℂ) =ᵐ[volume] f := tensor_sum_rep ha M (M+1) (d+1) c
  have hnorm : (∫ x, ‖V x‖^2) = ‖V‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) V,L2.inner_def,← integral_re (L2.integrable_inner V V)]
    simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  change _ ≤ _ * ‖V‖^2
  rw [← hnorm]
  have hE (μ : Measure (TensorSpace (d+1))) (hμ : μ ≤ volume) :
      (∫ x, ‖V x‖^2 ∂μ) = ∫ x, ‖f x‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_mono hμ hrep] with x hx
    rw [hx]
  rw [hE _ Measure.restrict_le_self,hE _ (le_refl _)]
  exact tensor_cube_leakage ha M d hb c

theorem tensor_span_exact_inverse {a B : ℝ} (ha : 0 < a) (M d : ℕ) (hb : 5 * a * ((M : ℝ) + 1) ≤ B)
    (v : TensorL2 d) (hv : v ∈ tensorOrthonormalSpan ha M (M + 1) d) :
    ∃ f : TensorSpace d → ℂ,
      Integrable f ∧ MemLp f 2 ∧ (∀ x : TensorSpace d, (∃ i, x i ∉ Icc (-B) B) → f x = 0) ∧
        ((v : TensorSpace d → ℂ) =ᵐ[volume] (𝓕⁻ f : TensorSpace d → ℂ)) := by
  rw [tensorOrthonormalSpan, ← Fintype.range_linearCombination] at hv
  obtain ⟨c,hc⟩ := hv
  rw [Fintype.linearCombination_apply] at hc
  have hcRep := tensor_sum_rep ha M (M+1) d c
  rw [hc] at hcRep
  have hcert := actual_tensor_frequency ha M d hb c
  exact ⟨_,hcert.1,hcert.2.1,hcert.2.2.1,hcRep.trans (ae_of_all _ (fun x => (hcert.2.2.2 x).symm))⟩

end C182Rank
