/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149NativeBlockSum
public import LeanPool.C149.C149.DRE43UniversalRankSupport
public import LeanPool.C149.C149RepeatedPhysicalAllocation

/-!
Reindexing and direct-sum identities for native generators, densities and physical rate
output.
-/

@[expose] public section


noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.NativeSumTransport
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralOperatorDensity
open C149.RateOperatorFrameIndependence C149.GeneralRateOperators C149.GeneralRateProfile
open C149.NativeBlockSum C149.DRE41.SortedOutputLog

variable {H K I : Type*} [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem rateMatrix_reindex (e : H ≃ K) (F : Matrix.unitaryGroup H ℂ) (g : H → ℝ) :
    rateMatrix (reindexUnitary e F) (g ∘ e.symm)=Matrix.reindex e e (rateMatrix F g) := by
  let phi := Matrix.reindexAlgEquiv ℂ ℂ e
  have hd : diagonal (fun i => ((g ∘ e.symm) i : ℂ))=
      phi (diagonal (fun i => (g i : ℂ))) := by
    ext i j
    by_cases hij : i=j <;> simp [phi,Matrix.reindex_apply,hij]
  change phi (F : Matrix H H ℂ)*_*(phi (F : Matrix H H ℂ))ᴴ=phi _
  rw [hd]
  simp only [rateMatrix,map_mul]
  rfl

theorem cutProjector_reindex (e : H ≃ K) (F : Matrix.unitaryGroup H ℂ) (g : H → ℝ) (t : ℝ) :
    cutFrame (reindexUnitary e F) (rateCut (g ∘ e.symm) t)*
      (cutFrame (reindexUnitary e F) (rateCut (g ∘ e.symm) t))ᴴ=
      Matrix.reindex e e (cutFrame F (rateCut g t)*(cutFrame F (rateCut g t))ᴴ) := by
  simp_rw [cutProjector_eq_rateMatrix]
  exact rateMatrix_reindex e F (fun i => if t<g i then 1 else 0)

theorem ambientDensity_reindex (e : H ≃ K) (c : ℝ) (P Q : Matrix H H ℂ) :
    ambientDensity c (Matrix.reindex e e P) (Matrix.reindex e e Q)=
      Matrix.reindex e e (ambientDensity c P Q) := by
  let phi := Matrix.reindexAlgEquiv ℂ ℂ e
  have hi (A : Matrix H H ℂ) : (phi A)⁻¹=phi A⁻¹ :=
    Matrix.inv_submatrix_equiv A e.symm e.symm
  have hs (s : ℝ) (A : Matrix H H ℂ) : phi (s • A)=s • phi A := rfl
  change ambientDensity c (phi P) (phi Q)=phi (ambientDensity c P Q)
  unfold ambientDensity
  simp only [hs,map_add,map_sub,map_one,map_mul,←hi]

theorem density_reindex (e : H ≃ K) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) (t : ℝ) :
    labelDensity0 c
      (cutFrame (reindexUnitary e F0) (rateCut (g0 ∘ e.symm) t))
      (cutFrame (reindexUnitary e F1) (rateCut (g1 ∘ e.symm) t))=
      Matrix.reindex e e (labelDensity0 c (cutFrame F0 (rateCut g0 t)) (cutFrame F1
        (rateCut g1 t))) ∧
    labelDensity1 c
      (cutFrame (reindexUnitary e F0) (rateCut (g0 ∘ e.symm) t))
      (cutFrame (reindexUnitary e F1) (rateCut (g1 ∘ e.symm) t))=
      Matrix.reindex e e (labelDensity1 c (cutFrame F0 (rateCut g0 t)) (cutFrame F1
        (rateCut g1 t))) := by
  constructor
  · simp_rw [density0_eq_ambient c hc hc1 _ _ (cutFrame_isometry _ _) (cutFrame_isometry _ _)]
    change ambientDensity c _ _=Matrix.reindex e e (ambientDensity c _ _)
    rw [cutProjector_reindex,cutProjector_reindex,ambientDensity_reindex]
  · simp_rw [density1_eq_ambient c hc hc1 _ _ (cutFrame_isometry _ _) (cutFrame_isometry _ _)]
    change ambientDensity c _ _=Matrix.reindex e e (ambientDensity c _ _)
    rw [cutProjector_reindex,cutProjector_reindex,ambientDensity_reindex]

omit [DecidableEq H] [DecidableEq K] in
theorem rTr_reindex (e : H ≃ K) (A : Matrix H H ℂ) :
    rTr (Matrix.reindex e e A)=rTr A := by
  unfold rTr Matrix.trace
  exact congrArg Complex.re (e.symm.sum_comp (fun i => A i i))

theorem physicalRateOutput_reindex (e : H ≃ K) (C0 C1 : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) :
    physicalRateOutput (Matrix.reindex e e C0) (Matrix.reindex e e C1) c beta
      (reindexUnitary e F0) (reindexUnitary e F1) (g0 ∘ e.symm) (g1 ∘ e.symm)=
      physicalRateOutput C0 C1 c beta F0 F1 g0 g1 := by
  rw [physicalRateOutput_eq_comparison_integral _ _ c beta hc hc1,
    physicalRateOutput_eq_comparison_integral _ _ c beta hc hc1]
  apply intervalIntegral.integral_congr
  intro t _
  simp_rw [comparisonMass_eq_traced_densities]
  obtain ⟨h0,h1⟩ := density_reindex e c hc hc1 F0 F1 g0 g1 t
  rw [h0,h1]
  have hm (A B : Matrix H H ℂ) : Matrix.reindex e e A*Matrix.reindex e e B=
      Matrix.reindex e e (A*B) := ((Matrix.reindexAlgEquiv ℂ ℂ e).map_mul A B).symm
  rw [hm,hm,rTr_reindex,rTr_reindex]

theorem physicalRateOutput_smul (C0 C1 : Matrix H H ℂ) (s c beta : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) :
    physicalRateOutput (s • C0) (s • C1) c beta F0 F1 g0 g1=
      s*physicalRateOutput C0 C1 c beta F0 F1 g0 g1 := by
  rw [physicalRateOutput_eq_trace_B _ _ c beta hc hc1,
    physicalRateOutput_eq_trace_B _ _ c beta hc hc1]
  simp only [Matrix.smul_mul,rTr_smul]
  ring

theorem rank_blockUnitary (F : I → Matrix.unitaryGroup H ℂ) (g : I → H → ℝ)
    (hg : ∀ i a, 0 ≤ g i a) :
    (rateMatrix (blockUnitary F) (fun x => g x.2 x.1)).rank=
      ∑ i, (rateMatrix (F i) (g i)).rank := by
  rw [C149.DRE43UniversalRankSupport.rateMatrix_rank_eq_positive_cut _ _
    (fun x : H×I => hg x.2 x.1)]
  simp_rw [C149.DRE43UniversalRankSupport.rateMatrix_rank_eq_positive_cut _ _ (hg _)]
  simp only [rateCut,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
  exact Finset.sum_comm

end C149.NativeSumTransport
