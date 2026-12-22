/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3EndpointBase

public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # C.3 shorter analytic endgame using a complex discriminant zero -/

@[expose] public section

noncomputable section
open Matrix Filter Set Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.MovingC3
open C153.RegularTwoState

/-- The rank-one matrix supported at the first slow diagonal entry. -/
def endpointAxis : Mat := Matrix.single 0 0 (1:ℂ)
/-- Add a scalar to just the first slow diagonal entry. -/
def rankOneAdd (G : Mat) (b : ℂ) : Mat := G+b • endpointAxis

theorem rankOneAdd_offdiag (G : Mat) (b : ℂ) : rankOneAdd G b 0 1 = G 0 1 := by
  simp [rankOneAdd,endpointAxis,Matrix.add_apply]

theorem commute_affine_two (G M : Mat) (hG : G 0 1 ≠ 0) (h : Commute G M) :
    M = (M 0 0-(M 0 1/G 0 1)*G 0 0) • (1:Mat) + (M 0 1/G 0 1) • G := by
  let v := M 0 1/G 0 1
  let u := M 0 0-v*G 0 0
  have h00 := congrArg (fun A : Mat => A 0 0) h.eq
  have h01 := congrArg (fun A : Mat => A 0 1) h.eq
  change (G*M) 0 0 = (M*G) 0 0 at h00
  change (G*M) 0 1 = (M*G) 0 1 at h01
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h00 h01
  have l00 : M 0 0 = u+v*G 0 0 := by dsimp [u]; ring
  have l01 : M 0 1 = v*G 0 1 := by unfold v; field_simp
  have l10 : M 1 0 = v*G 1 0 := by
    unfold v
    field_simp
    linear_combination h00
  have l11 : M 1 1 = u+v*G 1 1 := by
    unfold u v
    field_simp
    linear_combination h01
  change M = u • 1+v • G
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,l00,l01,l10,l11]

private theorem affine_sq (G : Mat) (u v : ℂ) :
    (u • (1:Mat)+v • G)^2 = u^2 • (1:Mat)+(2*u*v) • G+v^2 • G^2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,
      Matrix.add_apply,Matrix.one_apply] <;> ring

/-- Scalar n=2 defect is the square of the affine exponential coefficient
times the exact generator variance. -/
theorem sample_second_defect_factor (G : Mat) (c w : Vec) (hcw : c ⬝ᵥ w = 1) (hG : G 0 1 ≠ 0) :
    sample c w G 2-(sample c w G 1)^2 =
      (((NormedSpace.exp G) 0 1/G 0 1)^2)*zeroSampleVariance c w G := by
  let M := NormedSpace.exp G
  let v := M 0 1/G 0 1
  let u := M 0 0-v*G 0 0
  have he : M = u • 1+v • G := commute_affine_two G M hG (Commute.refl G).exp_right
  rw [sample_eq_power c w G 2,sample_eq_power c w G 1,pow_one]
  change observe c w (M^2)-(observe c w M)^2 = v^2*zeroSampleVariance c w G
  conv_lhs => rw [he,affine_sq]
  simp only [observe_add,observe_smul,observe_one_eq,hcw,mul_one,zeroSampleVariance]
  ring

theorem centered_matrix_square (G : Mat) :
    (G-(G.trace/2) • (1:Mat))^2 = discriminant G • (1:Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply,Matrix.one_apply,Matrix.trace,Matrix.diag_apply,discriminant,
      Matrix.det_fin_two] <;> ring

private theorem exp_of_square_zero (N : Mat) (hn : N ^ 2 = 0) :
    NormedSpace.exp N = 1+N := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  change (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • N^n) = 1+N
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ,Nat.factorial]
  · intro n hn'
    have h : 2 ≤ n := Nat.le_of_not_lt (fun h => hn' (Finset.mem_range.mpr h))
    have hz' : N^n = 0 := by
      calc
        N^n = N^2*N^(n-2) := by rw [← pow_add,Nat.add_sub_of_le h]
        _ = 0 := by rw [hn,zero_mul]
    rw [hz',smul_zero]

private theorem exp_scalar_identity (a : ℂ) :
    NormedSpace.exp (a • (1:Mat)) = Complex.exp a • (1:Mat) := by
  rw [Matrix.smul_one_eq_diagonal,Matrix.exp_diagonal,Matrix.smul_one_eq_diagonal]
  congr 1
  funext i
  simp only [Pi.exp_def,← Complex.exp_eq_exp_ℂ]

/-- When the discriminant is zero, the offdiagonal exponential is the
nonzero original offdiagonal times exp(trace/2). -/
theorem exp_offdiag_nonzero_at_discriminant_zero (G : Mat)
    (hΔ : discriminant G = 0) (hG : G 0 1 ≠ 0) : (NormedSpace.exp G) 0 1 ≠ 0 := by
  let a := G.trace/2
  let N := G-a • (1:Mat)
  have hN : N^2 = 0 := by simpa only [N,a,hΔ,zero_smul] using centered_matrix_square G
  have h₁ : G = N+a • (1:Mat) := by simp [N]
  have hc : Commute N (a • (1:Mat)) := (Commute.one_right N).smul_right _
  have hExp : NormedSpace.exp G = Complex.exp a • (1+N) := by
    rw [h₁,Matrix.exp_add_of_commute N _ hc,exp_of_square_zero N hN,
      exp_scalar_identity,Matrix.mul_smul,mul_one]
  have hm : (NormedSpace.exp G) 0 1 = Complex.exp a * G 0 1 := by
    rw [hExp]
    norm_num [N,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul]
  rw [hm]
  exact mul_ne_zero (Complex.exp_ne_zero _) hG

theorem exists_rankOne_discriminant_zero (G : Mat) :
    ∃ b : ℂ, discriminant (rankOneAdd G b) = 0 := by
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (-(G 0 1*G 1 0)) (by norm_num : (0:ℕ)<2)
  let b := 2*q-G 0 0+G 1 1
  refine ⟨b,?_⟩
  rw [discriminant_by_entries]
  norm_num [rankOneAdd,endpointAxis,Matrix.single_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have he : G 0 0+b-G 1 1 = 2*q := by unfold b; ring
  rw [he]
  linear_combination hq

private def observeCLM (c w : Vec) : Mat →L[ℂ] ℂ :=
  ({ toFun := observe c w
     map_add' := observe_add c w
     map_smul' := fun a G => observe_smul c w a G } : Mat →ₗ[ℂ] ℂ).toContinuousLinearMap

private theorem observeCLM_apply (c w : Vec) (G : Mat) :
    observeCLM c w G = observe c w G := rfl

/-- Entire endgame: locally zero offdiagonal exponential would be
identically zero, but at a complex discriminant zero its exact
nilpotent formula is nonzero. No classification of divided-difference
zeros is needed. -/
theorem entire_rankOne_samples_impossible (G₀ : Mat) (c w : Vec) (P : ℂ → ℂ)
    (hP : ∀ z, AnalyticAt ℂ P z) (hSurj : Function.Surjective P) (hP₀ : P 0 = 0)
    (hcw : c ⬝ᵥ w = 1) (hG : G₀ 0 1 ≠ 0) (hv₀ : zeroSampleVariance c w G₀ ≠ 0)
    (h₂ : ∀ y : ℝ, sample c w (rankOneAdd G₀ (P y)) 2 = (sample c w (rankOneAdd G₀ (P y)) 1) ^ 2) :
    False := by
  let G := fun z => rankOneAdd G₀ (P z)
  let M := fun z => (NormedSpace.exp (G z)) 0 1
  let H := fun z => zeroSampleVariance c w (G z)
  have hGa (z : ℂ) : AnalyticAt ℂ G z :=
    analyticAt_const.fun_add ((hP z).fun_smul analyticAt_const)
  have hMa : AnalyticOnNhd ℂ M Set.univ := by
    intro z _
    have he (i j : Fin 2) : AnalyticAt ℂ (fun v => G v i j) z := by
      change AnalyticAt ℂ (fun v => G₀ i j + (P v)*(endpointAxis i j)) z
      exact analyticAt_const.fun_add ((hP z).fun_mul analyticAt_const)
    simpa only [one_nsmul, M] using exp_scaled_entry_analyticAt G z he 1 0 1
  have hHa : AnalyticAt ℂ H 0 := by
    have h₁ : AnalyticAt ℂ (fun z => observeCLM c w (G z)) 0 :=
      ((observeCLM c w).analyticAt (G 0)).comp (f := G) (hGa 0)
    have hG₂ : AnalyticAt ℂ (fun z => (G z)^2) 0 := (hGa 0).pow 2
    have h₂ : AnalyticAt ℂ (fun z => observeCLM c w ((G z)^2)) 0 :=
      ((observeCLM c w).analyticAt ((G 0)^2)).comp (f := fun z => (G z)^2) hG₂
    have h₁sq : AnalyticAt ℂ (fun z => (observeCLM c w (G z))^2) 0 := h₁.pow 2
    simpa only [observeCLM_apply,H,zeroSampleVariance] using h₂.fun_sub h₁sq
  have hH₀ : H 0 ≠ 0 := by simpa [H,G,rankOneAdd,hP₀] using hv₀
  let v : ℕ → ℂ := fun k => ((1/((k:ℝ)+1) : ℝ) : ℂ)
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def,v] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hne : ∀ᶠ k in atTop, H (v k) ≠ 0 :=
    ((hHa.continuousAt.tendsto).comp hv).eventually_ne hH₀
  have hM0 : ∀ᶠ k in atTop, v k ∈ ({z : ℂ | M z = 0} \ {(0:ℂ)}) := by
    filter_upwards [hne] with k hH
    have hrow : G (v k) 0 1 = G₀ 0 1 := rankOneAdd_offdiag _ _
    have hvk := sample_second_defect_factor (G (v k)) c w hcw (by rwa [hrow])
    have hval := h₂ (1/((k:ℝ)+1))
    change sample c w (G (v k)) 2 = (sample c w (G (v k)) 1)^2 at hval
    rw [hval,sub_self] at hvk
    have hh := (mul_eq_zero.mp hvk.symm).resolve_right hH
    have hdiv : (NormedSpace.exp (G (v k))) 0 1 / G (v k) 0 1 = 0 := by
      by_contra hnd
      exact (pow_ne_zero 2 hnd) hh
    have hM : M (v k) = 0 := (div_eq_zero_iff.mp hdiv).resolve_right (by rwa [hrow])
    exact ⟨hM,Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity : 0 < 1/((k:ℝ)+1)))⟩
  have hcl : (0:ℂ) ∈ closure ({z : ℂ | M z = 0} \ {(0:ℂ)}) :=
    mem_closure_of_tendsto hv hM0
  have hall := hMa.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ 0) hcl
  obtain ⟨b,hb⟩ := exists_rankOne_discriminant_zero G₀
  obtain ⟨z,hz⟩ := hSurj b
  have hDz : discriminant (G z) = 0 := by simpa only [G,hz] using hb
  have hGz : G z 0 1 ≠ 0 := by simpa only [G,rankOneAdd_offdiag] using hG
  exact (exp_offdiag_nonzero_at_discriminant_zero (G z) hDz hGz) (hall (mem_univ z))

end C153.MovingC3
