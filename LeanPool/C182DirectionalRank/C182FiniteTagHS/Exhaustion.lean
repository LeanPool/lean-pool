/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagJoin.FiniteBlocks
public import LeanPool.C182DirectionalRank.C182FiniteTagExcess.SectionLimit
public import LeanPool.C182DirectionalRank.C182Infinite.HSTop
import all LeanPool.C182DirectionalRank.C182FiniteTagJoin.FiniteBlocks
import LeanPool.C182DirectionalRank.C182FiniteTagLaw.Coefficients
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Actual finite aperture covariance exhaustion and one common sequence
for the physical probability limit and the CFC operator-side limit. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace Matrix Topology
namespace C182FiniteTag
open C182TriadOp C182Infinite
open C182Joint (Config)
variable {d m k : ℕ} {I J : Type*} {A : Set (Site d)}

/-- The checked finite native covariance, on the input measured probe space. -/
def actualCutCovariance (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ)
    (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A))) (F : Finset I) :
    H2 (probeMeasure S Ω) →L[ℂ] H2 (probeMeasure S Ω) :=
  let T := actualSectionAdjoint u unit S Ω A bound hA R b F
  T.comp T.adjoint

private theorem actual_aperture_projection_tendsto
    (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A)))
    (v : H2 (spinMeasure (k := k) A)) :
    Tendsto (fun F : Finset I => (actualSectionSpace b F).starProjection v)
      atTop (𝓝 v) := by
  classical
  have eq (F : Finset I) : (actualSectionSpace b F).starProjection v =
      ∑ i ∈ F, ⟪b i,v⟫_ℂ • b i := by
    let q := actualSectionBasis b F
    rw [q.starProjection_eq_sum_rankOne,sum_apply]
    simp only [InnerProductSpace.rankOne_apply,q,actualSectionBasis_coe]
    exact Finset.sum_coe_sort F (fun i : I => ⟪b i,v⟫_ℂ • b i)
  have h := b.hasSum_repr v
  change Tendsto (fun F : Finset I => ∑ i ∈ F, b.repr v i • b i) atTop (𝓝 v) at h
  simpa only [eq,b.repr_apply_apply] using h

private theorem actual_aperture_projection_residual_le
    (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A))) (F : Finset I)
    (v : H2 (spinMeasure (k := k) A)) :
    ‖(actualSectionSpace b F).starProjection v - v‖ ≤ ‖v‖ := by
  let V := actualSectionSpace b F
  change ‖V.starProjection v - v‖ ≤ _
  rw [norm_sub_rev,← V.starProjection_orthogonal_val]
  exact (Vᗮ.starProjection.le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right Vᗮ.starProjection_norm_le (norm_nonneg _)).trans_eq (one_mul _))

/-- One actual shared masked Slater witness, finite HS norms, a directed
native covariance HS limit, and one sequence of the very same finite
aperture sections realizing both that limit and the physical log ratio.
No separability or trace-class hypothesis. -/
theorem actual_common_sections_hs_and_excess [DecidableEq I]
    (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A)))
    (e : HilbertBasis J ℂ (H2 (probeMeasure S Ω))) :
    let K := actualModeCovariance u unit S Ω A bound hA R
    let Kf := actualCutCovariance u unit S Ω A bound hA R b
    let L (F : Finset I) := -Real.log
      ((1-actualApertureSection u unit S Ω A bound hA R b F).det.re /
        ∏ i ∈ S, (1-actualApertureSection u unit {i} Ω A bound hA R b F).det.re)
    ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
      (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
        commonMaskedHole P U = ∑' n, (-1:ℝ)^n * modeCoefficient u U Ω A R n) ∧
      hsEnergy e K ≠ ⊤ ∧ (∀ F, hsEnergy e (Kf F) ≠ ⊤) ∧
      Tendsto (fun F => hsEnergy e (Kf F-K)) atTop (𝓝 0) ∧
      ∃ sections : ℕ → Finset I, HSConverges e (fun n => Kf (sections n)) K ∧
        Tendsto (fun n => L (sections n)) atTop (𝓝 (commonMaskedExcess P)) := by
  classical
  dsimp only
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  let Kf := actualCutCovariance u unit S Ω A bound hA R b
  let Q (F : Finset I) := (actualSectionSpace b F).starProjection
  let L (F : Finset I) := -Real.log
    ((1-actualApertureSection u unit S Ω A bound hA R b F).det.re /
      ∏ i ∈ S, (1-actualApertureSection u unit {i} Ω A bound hA R b F).det.re)
  have cut (F : Finset I) : Kf F = X.adjoint.comp ((Q F).comp X) :=
    (actual_section_covariance_joint_and_blocks u unit S Ω A meas bound hA R b F).1
  have hs : Summable (fun j : J => ‖X (e j)‖^2) :=
    summable_of_sum_le (fun _ => sq_nonneg _)
      (actual_finite_HS_trace_bound u unit S Ω A bound hA R hR e e.orthonormal)
  have hX : hsEnergy e X ≠ ⊤ := hs.tsum_ofReal_ne_top
  have Kfinite : hsEnergy e K ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX)
      (hsEnergy_comp_left e X.adjoint X)
  have Kffinite (F : Finset I) : hsEnergy e (Kf F) ≠ ⊤ := by
    rw [cut,← ContinuousLinearMap.comp_assoc]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX)
      (hsEnergy_comp_left e (X.adjoint.comp (Q F)) X)
  let err (F : Finset I) (j : J) := ‖(Kf F-K) (e j)‖^2
  let maj (j : J) := ‖X‖^2 * ‖X (e j)‖^2
  have eqn (F : Finset I) (j : J) :
      (Kf F-K) (e j) = X.adjoint (Q F (X (e j)) - X (e j)) := by
    rw [cut]
    change X.adjoint (Q F (X (e j))) - X.adjoint (X (e j)) = _
    rw [map_sub]
  have domination (F : Finset I) (j : J) : err F j ≤ maj j := by
    change ‖(Kf F-K) (e j)‖^2 ≤ ‖X‖^2 * ‖X (e j)‖^2
    rw [eqn,← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((X.adjoint.le_opNorm _).trans ?_) 2
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (actual_aperture_projection_residual_le b F _) (norm_nonneg _)
  have hb : Summable maj := hs.mul_left _
  have herr (F : Finset I) : Summable (err F) :=
    hb.of_nonneg_of_le (fun _ => sq_nonneg _) (domination F)
  have point (j : J) : Tendsto (fun F => err F j) atTop (𝓝 0) := by
    have hpoint := actual_aperture_projection_tendsto b (X (e j))
    have t := (X.adjoint.continuous.continuousAt.tendsto.comp
      (hpoint.sub (tendsto_const_nhds (x:=X (e j))))).norm.pow 2
    simpa only [err,eqn,Function.comp_def,sub_self,map_zero,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0)] using t
  have realTail : Tendsto (fun F => ∑' j, err F j) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (g:=fun _ : J => (0:ℝ)) hb point
      (Eventually.of_forall fun F j => by
        rw [Real.norm_of_nonneg (by exact sq_nonneg _ : 0 ≤ err F j)]
        exact domination F j)
    simpa only [tsum_zero] using h
  have energyEq (F : Finset I) :
      hsEnergy e (Kf F-K) = ENNReal.ofReal (∑' j, err F j) :=
    hsEnergy_summable_toReal e _ (herr F)
  have hsdir : Tendsto (fun F => hsEnergy e (Kf F-K)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp realTail
    simpa only [Function.comp_def,ENNReal.ofReal_zero,← energyEq] using h
  obtain ⟨P,hP,hH,hL⟩ := actual_common_mask_section_excess_limit hd u unit S Ω A
    meas bound sep hA ma abound R hR b
  have hL' : Tendsto L atTop (𝓝 (commonMaskedExcess P)) := hL
  let val (F : Finset I) : ℝ≥0∞ × ℝ := (hsEnergy e (Kf F-K),L F)
  let g := Filter.comap val (𝓝 (0,commonMaskedExcess P))
  have hval : Tendsto val atTop (𝓝 (0,commonMaskedExcess P)) :=
    hsdir.prodMk_nhds hL'
  let _ : NeBot g := Filter.neBot_of_le hval.le_comap
  let _ : IsCountablyGenerated g := by
    change IsCountablyGenerated (Filter.comap val (𝓝 (0,commonMaskedExcess P)))
    infer_instance
  obtain ⟨sections,hseq⟩ := Filter.exists_seq_tendsto g
  have hv : Tendsto val g (𝓝 (0,commonMaskedExcess P)) :=
    tendsto_iff_comap.mpr le_rfl
  have both : Tendsto (val ∘ sections) atTop (𝓝 (0,commonMaskedExcess P)) :=
    hv.comp hseq
  refine ⟨P,hP,fun U hU => ⟨(hH U hU).1,(hH U hU).2.1⟩,Kfinite,Kffinite,hsdir,
    sections,?_,?_⟩
  · exact continuous_fst.continuousAt.tendsto.comp both
  · exact continuous_snd.continuousAt.tendsto.comp both

end C182FiniteTag
