/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.SincFrameJoin
public import LeanPool.C182DirectionalRank.U22P.CommonTargetMap
public import LeanPool.C182DirectionalRank.C182Rank.TransverseTensorRate

/-! Quantitative all-dimensional join to the checked orthonormal tensor
sinc spaces. For each large R there is an actual frame of the lower-bounded
cardinality, compact Fourier box certificates, and pure exponential global
L² concentration of every superposition with no unfixed prefactor. -/

@[expose] public section
noncomputable section
namespace U22P
open C182Rank MeasureTheory Set Filter
open scoped Topology FourierTransform

theorem cubeTail_measurable (a : ℝ) (d : ℕ) : MeasurableSet (transverseCubeTail a d) := by
  have e : transverseCubeTail a d = ⋃ i : Fin d, {x : TensorSpace d | 1/a ≤ |x i|} := by
    ext x; simp [transverseCubeTail,transverseTail]
  rw [e]; exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const
    (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).measurable

theorem actual_tensor_frame {w A : ℝ} (hw : 0 < w) (hA : 0 < A) (d : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∃ M : ℕ,
      (A*w*R/10)^(d+1) ≤ ((M:ℝ)+1)^(d+1) ∧
      let u := tensorOrthonormalFamily (inv_pos.mpr hw) M (M+1) (d+1)
      (∀ i, ∃ f : TensorSpace (d+1) → ℂ, Integrable f ∧ MemLp f 2 ∧
        (∀ x, (∃ j, x j ∉ Icc (-(A*R)) (A*R)) → f x=0) ∧
        (⇑(u i) =ᵐ[volume] (𝓕⁻ f : TensorSpace (d+1) → ℂ))) ∧
      ∀ q, massOn volume (transverseCubeTail w⁻¹ (d+1)) (rowMix u q) ≤
        Real.exp (-(sincRate w A)*R)*∑ i, ‖q i‖^2 := by
  let a := w⁻¹
  have ha : 0<a := inv_pos.mpr hw
  let τ := sincRate w A
  have hτ : 0<τ := by dsimp [τ,sincRate]; positivity
  have hbig : Tendsto (fun R : ℝ => A*R) atTop atTop := tendsto_id.const_mul_atTop hA
  let C := ((d+1:ℕ):ℝ)*(16*a*transverseMass a)
  have hg := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hτ)).eventually_ge_atTop C
  filter_upwards [hbig.eventually_ge_atTop (20*a),hg] with R hB hpow
  obtain ⟨M,card,band,_,budget⟩ := actual_transverse_tensor_at_bandwidth ha hB d
  let u := tensorOrthonormalFamily ha M (M+1) (d+1)
  let V := tensorOrthonormalSpan ha M (M+1) (d+1)
  have hmem (i) : u i ∈ V := Submodule.subset_span (Set.mem_range_self i)
  refine ⟨M,?_,fun i => (budget _ (hmem i)).2,?_⟩
  · have e : A*w*R/10=A*R/(10*a) := by dsimp [a]; field_simp
    rwa [e]
  intro q
  let v : TensorL2 (d+1) := ∑ i, q i • u i
  have hv : v∈V := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  have rep : ⇑v =ᵐ[volume] rowMix u q := rowMix_rep u q
  have meq (D : Set _) : (∫ y in D, ‖v y‖^2) = massOn volume D (rowMix u q) := by
    apply integral_congr_ae; filter_upwards [ae_restrict_of_ae rep] with y hy; rw [hy]
  have hn : ‖v‖^2 = ∑ i, ‖q i‖^2 := by
    rw [normSq_of_rep v rep,←rowMix_energy _ (tensor_family_orthonormal ha M (M+1) (d+1)) q,
        massOn,setIntegral_univ]
  have res := (budget v hv).1
  rw [meq,hn] at res
  apply res.trans; apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq
  dsimp only [Function.comp_apply,id_eq]; rw [←Real.exp_add]; congr 1; dsimp [τ,sincRate,
      a]; field_simp; ring

end U22P
