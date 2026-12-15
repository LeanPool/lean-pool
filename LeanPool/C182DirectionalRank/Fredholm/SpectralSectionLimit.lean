/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.Fredholm.SpectralSectionAlgebra
public import LeanPool.C182DirectionalRank.Fredholm.FeatureMajorant
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! General convergence of non-invariant spectral compressions. This is an
absolute minor expansion, valid for signed/complex trace-class eigenvalue defects. -/

@[expose] public section

noncomputable section
open Finset Matrix Filter
open scoped Topology BigOperators ComplexConjugate
namespace C182Fredholm
variable {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- A finite compression of an orthogonal projection contributes minors of norm ≤1. -/
theorem norm_projMinor_le_one (a : J → I → ℂ)
    (ha : ∀ i, (∑ j, ‖a j i‖ ^ 2) ≤ 1) (t : Finset I) : ‖projMinor a t‖ ≤ 1 := by
  let e := t.equivFin.symm
  let p : Fin t.card → I := fun j => (e j).val
  have he : corr (kernel a) p = projMinor a t :=
    Matrix.det_submatrix_equiv_self e (Matrix.of fun i k : t => projEntry a i.val k.val)
  rw [← he]
  simpa only [one_pow] using (corr_finite_bounds a 1 ha p).2

omit [DecidableEq I] in
/-- Finite-subset expansion is absolutely summable, with exponential total
majorant. Proof uses only finite elementary products, valid on arbitrary labels. -/
theorem summable_minor_weight {d : I → ℂ} (hd : Summable (fun i => ‖d i‖)) :
    Summable (fun s : Finset I => ∏ i ∈ s, ‖d i‖) := by
  classical
  refine summable_of_sum_le (c := Real.exp (∑' i, ‖d i‖))
    (fun s => prod_nonneg (fun _ _ => norm_nonneg _)) fun T => ?_
  calc ∑ s ∈ T, ∏ i ∈ s, ‖d i‖
      ≤ ∑ s ∈ (T.biUnion id).powerset, ∏ i ∈ s, ‖d i‖ :=
        sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr (subset_biUnion_of_mem id hs))
          (fun s _ _ => prod_nonneg fun _ _ => norm_nonneg _)
    _ = ∏ i ∈ T.biUnion id, (1 + ‖d i‖) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ i ∈ T.biUnion id, ‖d i‖) := Real.prod_one_add_le_exp_sum _ (fun _ =>
        norm_nonneg _)
    _ ≤ Real.exp (∑' i, ‖d i‖) := Real.exp_le_exp.mpr (hd.sum_le_tsum _ (fun _ _ => norm_nonneg _))

/-- Exact determinant of a fixed, not necessarily invariant section in terms of
the signed spectral weights. Entrywise spectral expansion is the only input
besides their ℓ¹ budget and Bessel. -/
theorem section_spectral_expansion (a : J → I → ℂ) (d : I → ℂ) (G : Matrix J J ℂ)
    (ha : ∀ i, (∑ j, ‖a j i‖ ^ 2) ≤ 1) (hd : Summable (fun i => ‖d i‖))
    (hG : ∀ j k, HasSum (fun i => a j i * d i * conj (a k i)) (G j k)) :
    (1 + G).det = ∑' t : Finset I, (∏ i ∈ t, d i) * projMinor a t := by
  let f (t : Finset I) := (∏ i ∈ t, d i) * projMinor a t
  have hf : Summable f := (summable_minor_weight hd).of_norm_bounded <| by
    intro t
    dsimp only [f]
    rw [norm_mul, norm_prod]
    exact mul_le_of_le_one_right (prod_nonneg (fun _ _ => norm_nonneg _)) (norm_projMinor_le_one a
        ha t)
  have h1 : Tendsto (fun F : Finset I => truncatedDefect a d F) atTop (𝓝 G) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => hG j k
  have hdet : Tendsto (fun F : Finset I => (1 + truncatedDefect a d F).det) atTop (𝓝 (1+G).det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp (tendsto_const_nhds.add h1)
  have h2 : Tendsto (fun F : Finset I => ∑ t ∈ F.powerset, f t) atTop (𝓝 (∑' t, f t)) :=
    hf.hasSum.comp tendsto_finset_powerset_atTop_atTop
  simp_rw [truncated_section_det] at hdet
  exact tendsto_nhds_unique hdet h2

/-- Convergence is uniform enough for the physical truncation to be entirely
unrelated to the spectral basis. The finite determinants are supplied by the
previous theorem, not assumed. -/
theorem noninvariant_section_limit {T : Type*} {l : Filter T} {K : T → Type*}
    [∀ t, Fintype (K t)] [∀ t, DecidableEq (K t)]
    (a : (t : T) → K t → I → ℂ) (d : I → ℂ) (G : (t : T) → Matrix (K t) (K t) ℂ)
    (ha : ∀ t i, (∑ j, ‖a t j i‖ ^ 2) ≤ 1) (hd : Summable (fun i => ‖d i‖))
    (hG : ∀ t j k, HasSum (fun i => a t j i * d i * conj (a t k i)) (G t j k))
    (hP : ∀ i k, Tendsto (fun t => projEntry (a t) i k) l (𝓝 (if i = k then 1 else 0))) :
    Tendsto (fun t => (1 + G t).det) l (𝓝 (∏' i, (1 + d i))) := by
  have hminor (s : Finset I) : Tendsto (fun t => projMinor (a t) s) l (𝓝 1) := by
    have hmat : Tendsto (fun t => Matrix.of fun i k : s => projEntry (a t) i.val k.val) l
        (𝓝 (1 : Matrix s s ℂ)) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
      simpa only [Matrix.of_apply, Matrix.one_apply, Subtype.ext_iff] using hP i.val k.val
    simpa only [Function.comp_def, id_eq, projMinor,
        Matrix.det_one] using continuous_id.matrix_det.continuousAt.tendsto.comp hmat
  have hsum := summable_minor_weight hd
  have hs : Summable (fun s : Finset I => ∏ i ∈ s, d i) :=
    hsum.of_norm_bounded (fun s => (Finset.norm_prod_le _ _))
  rw [tprod_one_add hs]
  simp_rw [section_spectral_expansion (a _) d (G _) (ha _) hd (hG _)]
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro s
    simpa only [mul_one] using (hminor s).const_mul (∏ i ∈ s, d i)
  · refine Eventually.of_forall fun t s => ?_
    rw [norm_mul, norm_prod]
    exact mul_le_of_le_one_right (prod_nonneg (fun _ _ => norm_nonneg _)) (norm_projMinor_le_one
        (a t) (ha t) s)

end C182Fredholm
