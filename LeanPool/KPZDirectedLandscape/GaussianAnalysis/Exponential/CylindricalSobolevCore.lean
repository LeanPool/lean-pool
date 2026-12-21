/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.CylindricalSobolevAux

/-! # Cylindrical sobolev core -/

@[expose] public section

/-!
# Gaussian Sobolev duality and uniqueness

Gaussian duality on the cylindrical core and its graph closure, and uniqueness
of the derivative; Z, `lem:Gaussian-IBP` and pinned ZH-E6 §7.5.
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff Convolution

namespace GaussianAnalysis.GaussianSobolev

/-- The `L²` pairing is the integral of the pointwise pairing, independently
of the representatives; used in Z, `lem:Gaussian-IBP`. -/
theorem inner_toLp_eq_integral {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → H} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ s, inner ℝ (f s) (g s) ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with s hfs hgs
  rw [hfs, hgs]

/-- Gaussian duality on its printed Sobolev domain;
Z, `lem:Gaussian-IBP`, `eq:Gaussian-IBP`. -/
theorem gaussian_ibp_provider
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (F : Ω → ℝ) (DF : Ω → H)
    (hF : has_malliavin_derivative P W F DF) (h : H) :
    Integrable (fun sample => F sample * W h sample) P ∧
      Integrable (fun sample => inner ℝ (DF sample) h) P ∧
      (∫ sample, F sample * W h sample ∂P) =
        ∫ sample, inner ℝ (DF sample) h ∂P := by
  have := hW.2.1.isProbabilityMeasure
  have hWh := (hW.2.1.hasGaussianLaw_eval h).memLp_two
  have hh : MemLp (fun _ : Ω => h) 2 P := memLp_const h
  refine ⟨hF.1.integrable_mul hWh, (hF.2.1.inner_const h).integrable (by norm_num), ?_⟩
  obtain ⟨C, hC, hv, hd⟩ := hF.2.2
  -- The defining approximation converges in the two actual L² spaces.
  have hv' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => (C n).value W) (fun n => (hC n).1) F hF.1).mpr hv
  have hd' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => (C n).gradient W) (fun n => (hC n).2) DF hF.2.1).mpr hd
  -- Both expectations are continuous L² pairings, so core duality passes to the limit.
  have hleft := hv'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hWh.toLp (W h)))
  have hright := hd'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hh.toLp (fun _ => h)))
  have heq (n : ℕ) :
      inner ℝ ((hC n).1.toLp ((C n).value W)) (hWh.toLp (W h)) =
        inner ℝ ((hC n).2.toLp ((C n).gradient W)) (hh.toLp (fun _ => h)) := by
    rw [inner_toLp_eq_integral, inner_toLp_eq_integral]
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      ((C n).gaussian_ibp P W hW (hC n).1 (hC n).2 h).2.2
  have hlim := tendsto_nhds_unique (hleft.congr heq) hright
  rw [inner_toLp_eq_integral, inner_toLp_eq_integral] at hlim
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hlim

/-- The derivative of an isonormal coordinate; pinned ZH-E6 §7.5, (12). -/
theorem isonormal_coordinate_provider {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W) (h : H) :
    has_malliavin_derivative P W (W h) (fun _ => h) := by
  have := hW.2.1.isProbabilityMeasure
  -- Compact smooth coordinate approximations are supplied by the finite-chart lemma.
  apply has_derivative_finite_chart P W hW.1 (fun _ : Unit => h)
    (fun x => x ()) (contDiff_pi.mp contDiff_id ()) (fun _ => h)
    (hW.2.1.hasGaussianLaw_eval h).memLp_two (memLp_const h)
  intro s g
  change inner ℝ h g = fderiv ℝ (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)
    (fun _ => W h s) (fun _ => inner ℝ h g)
  rw [(ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt.fderiv]
  rfl

/-- Product differentiation on the smooth cylindrical core; Z, pinned ZH-E6
§7.5, the weighted Gaussian tests used to prove closability. -/
theorem Cylinder.product_derivative {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (W : H → Ω → ℝ) (hW : ∀ h, Measurable (W h)) (C E : Cylinder H) :
    has_malliavin_derivative P W (fun s => C.value W s * E.value W s)
      (fun s => E.value W s • C.gradient W s + C.value W s • E.gradient W s) := by
  have hC := C.memLp_top P W hW
  have hE := E.memLp_top P W hW
  have hf : MemLp (fun s => C.value W s * E.value W s) 2 P :=
    hC.1.mul (hE.1.mono_exponent (p := 2) (by simp))
  have hD : MemLp (fun s => E.value W s • C.gradient W s + C.value W s • E.gradient W s) 2 P :=
    (hE.1.smul (hC.2.mono_exponent (p := 2) (by simp))).add
      (hC.1.smul (hE.2.mono_exponent (p := 2) (by simp)))
  let g (x : Fin 2 → ℝ) := x 0 * x 1
  have hg : ContDiff ℝ ∞ g := (contDiff_pi.mp contDiff_id 0).mul (contDiff_pi.mp contDiff_id 1)
  have hdg (x v : Fin 2 → ℝ) : fderiv ℝ g x v = x 0 * v 1 + x 1 * v 0 := by
    have ht : HasFDerivAt g
        (x 0 • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          x 1 • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) x :=
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.fun_mul
        (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    rw [ht.fderiv]
    rfl
  have hgrad : (fun s => ∑ j : Fin 2, (fderiv ℝ g (fun i => (![C, E] i).value W s)
      (Pi.single j 1)) • (![C, E] j).gradient W s) =
      fun s => E.value W s • C.gradient W s + C.value W s • E.gradient W s := by
    funext s
    simp only [Fin.sum_univ_two, hdg, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_one, zero_add, add_zero]
  have hi := has_derivative_smooth_cylinders P W hW ![C, E] g hg
    (by exact hf) (by rw [hgrad]; exact hD)
  rw [hgrad] at hi
  exact hi

/-- Gaussian duality against a compact cylindrical multiplier; Z,
`lem:Gaussian-IBP`, the standard closability test in pinned ZH-E6 §7.5. -/
theorem gaussian_weighted_ibp {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (F : Ω → ℝ) (DF : Ω → H)
    (hF : has_malliavin_derivative P W F DF) (G : Cylinder H) (h : H) :
    Integrable (fun s => G.value W s * inner ℝ (DF s) h) P ∧
    Integrable (fun s => F s * (G.value W s * W h s - inner ℝ (G.gradient W s) h)) P ∧
    (∫ s, G.value W s * inner ℝ (DF s) h ∂P) =
      ∫ s, F s * (G.value W s * W h s - inner ℝ (G.gradient W s) h) ∂P := by
  have := hW.2.1.isProbabilityMeasure
  have hG := G.memLp_top P W hW.1
  have hWh := (hW.2.1.hasGaussianLaw_eval h).memLp_two
  let A (s : Ω) := G.value W s * W h s - inner ℝ (G.gradient W s) h
  let U (s : Ω) := G.value W s • h
  have hA : MemLp A 2 P := (hG.1.mul hWh).sub
    ((hG.2.mono_exponent (p := 2) (by simp)).inner_const h)
  have hU : MemLp U 2 P := hG.1.smul (memLp_const h : MemLp (fun _ : Ω => h) 2 P)
  refine ⟨(hG.1.mul (r := 2) (hF.2.1.inner_const h)).integrable (by norm_num),
    hF.1.integrable_mul hA, ?_⟩
  -- Product differentiation gives the weighted identity on every core test.
  have hcore (C : Cylinder H) :
      (∫ s, G.value W s * inner ℝ (C.gradient W s) h ∂P) = ∫ s, C.value W s * A s ∂P := by
    have hC := C.memLp_top P W hW.1
    have hC2 := hC.1.mono_exponent (p := 2) (by simp)
    have hDC2 := hC.2.mono_exponent (p := 2) (by simp)
    have hli := (hG.1.mul (hDC2.inner_const h)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hri := hC2.integrable_mul ((hG.2.mono_exponent (p := 2) (by simp)).inner_const h)
    have hpi := hC2.integrable_mul (hG.1.mul (r := 2) hWh)
    change Integrable (fun s => G.value W s * inner ℝ (C.gradient W s) h) P at hli
    change Integrable (fun s => C.value W s * inner ℝ (G.gradient W s) h) P at hri
    change Integrable (fun s => C.value W s * (G.value W s * W h s)) P at hpi
    have hi := (gaussian_ibp_provider P W hW _ _ (C.product_derivative P W hW.1 G) h).2.2
    simp only [inner_add_left, inner_smul_left, conj_trivial] at hi
    rw [integral_add hli hri] at hi
    have hr : (fun s => C.value W s * A s) =
        fun s => C.value W s * (G.value W s * W h s) - C.value W s * inner ℝ (G.gradient W s) h
          := by
      funext s
      exact mul_sub _ _ _
    rw [hr, integral_sub hpi hri]
    simp only [mul_assoc] at hi
    linarith only [hi]
  -- The two sides are continuous L² pairings along the defining approximations.
  obtain ⟨C, hC, hv, hd⟩ := hF.2.2
  have hv' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => (C n).value W) (fun n => (hC n).1) F hF.1).mpr hv
  have hd' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => (C n).gradient W) (fun n => (hC n).2) DF hF.2.1).mpr hd
  have hl := hd'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hU.toLp U))
  have hr := hv'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hA.toLp A))
  have heq (n : ℕ) : inner ℝ ((hC n).2.toLp ((C n).gradient W)) (hU.toLp U) =
      inner ℝ ((hC n).1.toLp ((C n).value W)) (hA.toLp A) := by
    rw [inner_toLp_eq_integral, inner_toLp_eq_integral]
    simpa only [U, inner_smul_right, RCLike.inner_apply, conj_trivial, mul_comm] using hcore (C n)
  have he := tendsto_nhds_unique (hl.congr heq) hr
  rw [inner_toLp_eq_integral, inner_toLp_eq_integral] at he
  simpa only [U, A, inner_smul_right, RCLike.inner_apply, conj_trivial, mul_comm] using he

/-- The closed cylindrical gradient is single valued; pinned ZH-E6 §7.5,
the closedness argument used in (15)–(17). -/
theorem derivative_unique_provider {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (f : Ω → ℝ) (D E : Ω → H)
    (hD : has_malliavin_derivative P W f D) (hE : has_malliavin_derivative P W f E) :
    D =ᵐ[P] E := by
  classical
  have := hW.2.1.isProbabilityMeasure
  let u := hD.2.1.toLp D - hE.2.1.toLp E
  -- Weighted duality makes the difference orthogonal to every core gradient.
  have htest (Q : Cylinder H) (hQ : MemLp (Q.gradient W) 2 P) :
      inner ℝ u (hQ.toLp (Q.gradient W)) = 0 := by
    change inner ℝ (hD.2.1.toLp D - hE.2.1.toLp E) (hQ.toLp (Q.gradient W)) = 0
    rw [inner_sub_left, inner_toLp_eq_integral, inner_toLp_eq_integral, sub_eq_zero]
    simp only [Cylinder.gradient, inner_sum, inner_smul_right]
    have hiD (i : Fin Q.dimension) : Integrable (fun s =>
        (fderiv ℝ Q.test (fun j => W (Q.directions j) s) (Pi.single i 1)) *
          inner ℝ (D s) (Q.directions i)) P :=
      (gaussian_weighted_ibp P W hW f D hD (Q.coordinateDerivative i) (Q.directions i)).1
    have hiE (i : Fin Q.dimension) : Integrable (fun s =>
        (fderiv ℝ Q.test (fun j => W (Q.directions j) s) (Pi.single i 1)) *
          inner ℝ (E s) (Q.directions i)) P :=
      (gaussian_weighted_ibp P W hW f E hE (Q.coordinateDerivative i) (Q.directions i)).1
    rw [integral_finsetSum _ (fun i _ => hiD i), integral_finsetSum _ (fun i _ => hiE i)]
    apply Finset.sum_congr rfl
    intro i _
    exact (gaussian_weighted_ibp P W hW f D hD (Q.coordinateDerivative i) (Q.directions
      i)).2.2.trans
      (gaussian_weighted_ibp P W hW f E hE (Q.coordinateDerivative i) (Q.directions i)).2.2.symm
  -- Each candidate derivative is an L² limit of these core gradients.
  have hz (V : Ω → H) (hV : has_malliavin_derivative P W f V) :
      inner ℝ u (hV.2.1.toLp V) = 0 := by
    obtain ⟨C, hC, _hv, hd⟩ := hV.2.2
    have hd' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n => (C n).gradient W) (fun n => (hC n).2) V hV.2.1).mpr hd
    have hl := (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) hd'
    exact tendsto_nhds_unique (hl.congr fun n => htest (C n) (hC n).2) tendsto_const_nhds
  have hu : u = 0 := inner_self_eq_zero.mp (by
    change inner ℝ u (hD.2.1.toLp D - hE.2.1.toLp E) = 0
    rw [inner_sub_right, hz D hD, hz E hE, sub_self])
  exact (hD.2.1.toLp_eq_toLp_iff hE.2.1).mp (sub_eq_zero.mp hu)

end GaussianAnalysis.GaussianSobolev
