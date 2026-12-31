/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.BrownianGrid
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The common Gaussian drift of the rows (packet PK4d, step T4)

Let `g` be the average of `W 1 t, …, W N t`. The rows `W n s − (s / t) g` are jointly independent
of `g`, which is a nondegenerate Gaussian. This is the source of the absence of atoms in the law
of `rbmPosition`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace KPZIdentification.RBM.TasepToRbm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℤ → Ω → C(ℝ, ℝ)}

/-- The average of the terminal values of the first `N` rows. -/
noncomputable def rowAverage (W : ℤ → Ω → C(ℝ, ℝ)) (N : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, W (k + 1 : ℕ) ω t

/-- The rows with their common drift removed. -/
noncomputable def centeredRow (W : ℤ → Ω → C(ℝ, ℝ)) (N : ℕ) (t : ℝ≥0) (p : Fin N × Set.Iic t)
    (ω : Ω) : ℝ :=
  W (p.1 + 1 : ℕ) ω (p.2 : ℝ≥0) - (p.2 : ℝ≥0) / t * rowAverage W N t ω

omit [IsProbabilityMeasure μ] in
private theorem isGaussianProcess_rows (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) (N : ℕ) :
    IsGaussianProcess (fun (p : Fin N × ℝ≥0) ω => W (p.1 + 1 : ℕ) ω (p.2 : ℝ)) μ where
  hasGaussianLaw I := by
    classical
    let J : Finset ℝ≥0 := I.image Prod.snd
    have hrow (n : Fin N) : HasGaussianLaw (fun ω (s : J) => W (n + 1 : ℕ) ω (s : ℝ)) μ :=
      (hW (n + 1 : ℕ)).1.isGaussianProcess.hasGaussianLaw J
    have hindN : iIndepFun (fun (n : Fin N) ω (s : J) => W (n + 1 : ℕ) ω ((s : ℝ≥0) : ℝ)) μ := by
      have h1 : iIndepFun (fun n : Fin N => W ((n : ℕ) + 1 : ℕ)) μ :=
        hind.precomp (g := fun n : Fin N => (((n : ℕ) + 1 : ℕ) : ℤ)) fun a b hab => by
          apply Fin.ext
          simpa using hab
      exact h1.comp (fun _ (w : C(ℝ, ℝ)) (s : J) => w ((s : ℝ≥0) : ℝ)) fun _ =>
        measurable_pi_iff.mpr fun s => (continuous_eval_const _).measurable
    have hjoint := iIndepFun.hasGaussianLaw hrow hindN
    let L : (Fin N → J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun p =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ)
        ⟨p.val.2, Finset.mem_image_of_mem _ p.property⟩).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => J → ℝ) p.val.1)
    exact hjoint.map L

omit [IsProbabilityMeasure μ] in
private theorem aemeasurable_row (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) (j : ℤ)
    (s : ℝ≥0) : AEMeasurable (fun ω => W j ω (s : ℝ)) μ :=
  (hW j).1.aemeasurable s

omit [IsProbabilityMeasure μ] in
private theorem memLp_row (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) (j : ℤ)
    (s : ℝ≥0) : MemLp (fun ω => W j ω (s : ℝ)) 2 μ :=
  ((hW j).1.isGaussianProcess.hasGaussianLaw_eval s).memLp_two

omit [IsProbabilityMeasure μ] in
private theorem covariance_rows (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) (i j : ℤ) (s r : ℝ≥0) :
    cov[fun ω => W i ω (s : ℝ), fun ω => W j ω (r : ℝ); μ] =
      if i = j then ((min s r : ℝ≥0) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    exact (hW i).1.covariance_fun_eval s r
  · have h1 : IndepFun (fun ω => W i ω (s : ℝ)) (fun ω => W j ω (r : ℝ)) μ :=
      (hind.indepFun h).comp (φ := fun w : C(ℝ, ℝ) => w (s : ℝ)) (ψ := fun w : C(ℝ, ℝ) => w (r : ℝ))
        (continuous_eval_const _).measurable (continuous_eval_const _).measurable
    exact h1.covariance_eq_zero (memLp_row hW i s) (memLp_row hW j r)

omit [IsProbabilityMeasure μ] in
private theorem memLp_rowAverage (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) (N : ℕ)
    (t : ℝ≥0) : MemLp (rowAverage W N t) 2 μ :=
  (memLp_finsetSum _ fun _ _ => memLp_row hW _ t).const_mul _

private theorem covariance_row_rowAverage (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) {N : ℕ} (n : Fin N) {t : ℝ≥0} (s : ℝ≥0) :
    cov[fun ω => W (n + 1 : ℕ) ω (s : ℝ), rowAverage W N t; μ] = (N : ℝ)⁻¹ * (min s t : ℝ≥0) := by
  unfold rowAverage
  rw [covariance_const_mul_right, covariance_fun_sum_right fun _ => memLp_row hW _ t]
  · congr 1
    rw [Finset.sum_eq_single n]
    · rw [covariance_rows hW hind, ite_eq_left rfl]
    · intro k _ hk
      have hne : ((n + 1 : ℕ) : ℤ) ≠ (k + 1 : ℕ) := fun h => hk (Fin.ext (by omega))
      rw [covariance_rows hW hind, ite_eq_right hne]
    · simp
  · exact memLp_row hW _ s

private theorem covariance_rowAverage_self (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) {N : ℕ} (hN : 0 < N) (t : ℝ≥0) :
    cov[rowAverage W N t, rowAverage W N t; μ] = (N : ℝ)⁻¹ * t := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : cov[fun ω => (N : ℝ)⁻¹ * ∑ k : Fin N, W (k + 1 : ℕ) ω t, rowAverage W N t; μ] =
      (N : ℝ)⁻¹ * t := by
    rw [covariance_const_mul_left, covariance_fun_sum_left (fun k => memLp_row hW _ t)
      (memLp_rowAverage hW N t)]
    simp_rw [covariance_row_rowAverage hW hind, min_self]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel_left₀ hN']
  exact h1

/-- The law of the common drift has no atoms. -/
theorem map_rowAverage_singleton (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) {N : ℕ} (hN : 0 < N) {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    μ.map (rowAverage W N t) {x} = 0 := by
  have hrow (k : Fin N) : HasGaussianLaw (fun ω => W (k + 1 : ℕ) ω (t : ℝ)) μ :=
    (hW (k + 1 : ℕ)).1.isGaussianProcess.hasGaussianLaw_eval t
  have hindN : iIndepFun (fun (k : Fin N) ω => W (k + 1 : ℕ) ω (t : ℝ)) μ := by
    have h1 : iIndepFun (fun n : Fin N => W ((n : ℕ) + 1 : ℕ)) μ :=
      hind.precomp (g := fun n : Fin N => (((n : ℕ) + 1 : ℕ) : ℤ)) fun a b hab => by
        apply Fin.ext
        simpa using hab
    exact h1.comp (fun _ (w : C(ℝ, ℝ)) => w (t : ℝ)) fun _ =>
      (continuous_eval_const _).measurable
  have hg : HasGaussianLaw (rowAverage W N t) μ :=
    (iIndepFun.hasGaussianLaw_fun_sum hrow hindN).fun_smul (N : ℝ)⁻¹
  have hvar : Var[rowAverage W N t; μ].toNNReal ≠ 0 := by
    rw [← covariance_self hg.aemeasurable, covariance_rowAverage_self hW hind hN]
    have ht' : (0 : ℝ) < t := ht
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    exact (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [hg.map_eq_gaussianReal]
  have := nullSingletonClass_gaussianReal (μ := μ[rowAverage W N t]) hvar
  exact measure_singleton x

/-- The common drift is independent of the centred rows. -/
theorem indepFun_centeredRow_rowAverage (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) {N : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    IndepFun (fun ω p => centeredRow W N t p ω) (rowAverage W N t) μ := by
  classical
  have hbase := isGaussianProcess_rows hW hind N
  have hcent (p : Fin N × Set.Iic t) : MemLp (centeredRow W N t p) 2 μ :=
    (memLp_row hW _ p.2).sub ((memLp_rowAverage hW N t).const_mul _)
  have hsum : IsGaussianProcess
      (Sum.elim (fun p => centeredRow W N t p) (fun _ : Unit => rowAverage W N t)) μ := by
    let A : Finset (Fin N × ℝ≥0) := Finset.univ.image fun k => (k, t)
    have hA (k : Fin N) : (k, t) ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    refine hbase.of_isGaussianProcess ?_
    rintro (p | _)
    · let p' : Fin N × ℝ≥0 := (p.1, p.2)
      refine ⟨insert p' A, ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : (insert p' A : Finset _) => ℝ) ⟨p', Finset.mem_insert_self _ _⟩ -
          (((p.2 : ℝ≥0) / t * (N : ℝ)⁻¹ : ℝ)) • ∑ k : Fin N, ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : (insert p' A : Finset _) => ℝ)
              ⟨(k, t), Finset.mem_insert_of_mem (hA k)⟩, fun ω => ?_⟩
      simp [centeredRow, rowAverage, mul_assoc, Finset.restrict_def, p']
    · refine ⟨A, (N : ℝ)⁻¹ • ∑ k : Fin N, ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : A => ℝ) ⟨(k, t), hA k⟩, fun ω => ?_⟩
      simp [rowAverage, Finset.restrict_def]
  have hunit := hsum.indepFun_of_covariance_eq_zero
    (fun p => (hcent p).aestronglyMeasurable.aemeasurable)
    (fun _ => (memLp_rowAverage hW N t).aestronglyMeasurable.aemeasurable) ?_
  · exact hunit.comp (φ := id) (ψ := fun v : Unit → ℝ => v ()) measurable_id (measurable_pi_apply _)
  · rintro p -
    have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    have h1 : cov[fun ω => W (p.1 + 1 : ℕ) ω ((p.2 : ℝ≥0) : ℝ) -
        (p.2 : ℝ≥0) / t * rowAverage W N t ω, rowAverage W N t; μ] = 0 := by
      rw [covariance_fun_sub_left (memLp_row hW _ _) ((memLp_rowAverage hW N t).const_mul _)
        (memLp_rowAverage hW N t), covariance_const_mul_left,
        covariance_row_rowAverage hW hind, covariance_rowAverage_self hW hind p.1.pos,
        min_eq_left (show (p.2 : ℝ≥0) ≤ t from p.2.property)]
      field_simp
      ring
    exact h1

end KPZIdentification.RBM.TasepToRbm

end
