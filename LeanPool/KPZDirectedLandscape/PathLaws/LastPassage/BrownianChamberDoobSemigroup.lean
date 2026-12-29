/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoob
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSemigroup

/-! # Brownian chamber Doob transitions -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

/-- The Doob transition is the Vandermonde tilt of the standard Wiener killed
kernel, by `brownianChamberDoobKernel_map_eq_killed_tilt` and
`brownianChamberKernel_apply`. -/
theorem brownianChamberDoobKernel_map_eq_standard_killed_tilt {n : ℕ}
    (t : ℝ≥0) (ht : 0 < t) (x : BrownianChamber n) :
    (brownianChamberDoobKernel t x).map (Subtype.val : BrownianChamber n → (Fin n → ℝ)) =
      (brownianChamberKernel n t x.val).withDensity (fun y => ENNReal.ofReal
        ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det)) := by
  -- Specialize the endpoint tilt to the same standard Wiener law as the killed kernel.
  rw [brownianChamberDoobKernel_map_eq_killed_tilt
    (fun _ => DL.standardWienerPathLaw) (fun _ => DL.standardWienerPathLaw_isBrownian)
    t ht x, brownianChamberKernel_apply]
  rfl

/-- The killed endpoint stays in the chamber because survival in
`brownianChamberKernel_apply` includes the terminal time. -/
theorem brownianChamberKernel_ae_strictMono {n : ℕ} (t : ℝ≥0) (x : Fin n → ℝ) :
    ∀ᵐ y ∂brownianChamberKernel n t x, StrictMono y := by
  -- Transfer the survival event through terminal evaluation.
  rw [brownianChamberKernel_apply]
  have he : Measurable (brownianChamberEndpoint (n := n) t) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  rw [ae_map_iff he.aemeasurable (measurableSet_brownian_chamber n)]
  filter_upwards [ae_restrict_mem (measurableSet_ordered_paths (n := n) (a := 0) (b := t))] with X
    hX
  exact hX ⟨t, t.val_nonneg, le_rfl⟩

/-- The Vandermonde weights in `brownianChamberDoobKernel_map_eq_standard_killed_tilt`
cancel at a chamber intermediate point. -/
theorem brownianChamber_vandermonde_ratio_mul {n : ℕ} (x y z : BrownianChamber n) :
    ENNReal.ofReal ((Matrix.vandermonde y.val).det / (Matrix.vandermonde x.val).det) *
      ENNReal.ofReal ((Matrix.vandermonde z.val).det / (Matrix.vandermonde y.val).det) =
    ENNReal.ofReal ((Matrix.vandermonde z.val).det / (Matrix.vandermonde x.val).det) := by
  -- Cancel the strictly positive middle Vandermonde in the real ratios.
  have hx := vandermonde_det_pos_of_strictMono x.val x.property
  have hy := vandermonde_det_pos_of_strictMono y.val y.property
  rw [← ENNReal.ofReal_mul (div_nonneg hy.le hx.le)]
  congr 1
  field_simp

/-- The zero-time cases of composition use the identity in
`brownianChamberDoobKernel_zero`. -/
theorem brownianChamberDoobKernel_comp_zero {n : ℕ} (t : ℝ≥0) :
    (brownianChamberDoobKernel (n := n) t) ∘ₖ (brownianChamberDoobKernel 0) =
        brownianChamberDoobKernel t ∧
      (brownianChamberDoobKernel (n := n) 0) ∘ₖ (brownianChamberDoobKernel t) =
        brownianChamberDoobKernel t := by
  -- Both compositions reduce to the kernel identity laws.
  rw [brownianChamberDoobKernel_zero]
  exact ⟨Kernel.comp_id _, Kernel.id_comp _⟩


private theorem measurable_vandermonde_ratio {n : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ENNReal.ofReal
      ((Matrix.vandermonde p.2).det / (Matrix.vandermonde p.1).det)) := by
  -- Polynomial determinant and the total real division are measurable.
  have hv : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  exact ((hv.measurable.comp measurable_snd).div
    (hv.measurable.comp measurable_fst)).ennreal_ofReal

/-- The Doob integral is the killed integral with the endpoint weight, by
`brownianChamberDoobKernel_map_eq_standard_killed_tilt`. -/
theorem brownianChamberDoobKernel_lintegral {n : ℕ} (t : ℝ≥0) (ht : 0 < t)
    (x : BrownianChamber n) (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y.val ∂brownianChamberDoobKernel t x =
      ∫⁻ y, ENNReal.ofReal ((Matrix.vandermonde y).det /
        (Matrix.vandermonde x.val).det) * f y ∂brownianChamberKernel n t x.val := by
  -- Push forward along the chamber embedding and apply the endpoint tilt.
  have hv : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal
      ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det)) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  rw [← lintegral_map hf measurable_subtypeVal,
    brownianChamberDoobKernel_map_eq_standard_killed_tilt t ht x,
    lintegral_withDensity_eq_lintegral_mul _ hv hf]
  rfl


/-- For positive times, the composed Doob transitions have the same ambient
nonnegative integrals as the transition at the sum, by
`brownianChamberKernel_semigroup` and the endpoint tilt. -/
theorem brownianChamberDoobKernel_lintegral_comp {n : ℕ} (s q : ℝ≥0)
    (hs : 0 < s) (hq : 0 < q) (x : BrownianChamber n)
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z.val ∂((brownianChamberDoobKernel q) ∘ₖ (brownianChamberDoobKernel s)) x =
      ∫⁻ z, f z.val ∂brownianChamberDoobKernel (s + q) x := by
  -- Subprobability gives the finite kernel needed for measurable integration.
  let : IsFiniteKernel (brownianChamberKernel n q) :=
    ⟨⟨1, ENNReal.one_lt_top, brownianChamberKernel_subprobability n q⟩⟩
  let R : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal ((Matrix.vandermonde b).det / (Matrix.vandermonde a).det)
  have hR : Measurable (Function.uncurry R) := measurable_vandermonde_ratio
  let G : (Fin n → ℝ) → ℝ≥0∞ := fun y =>
    ∫⁻ z, R y z * f z ∂brownianChamberKernel n q y
  have hG : Measurable G := by
    apply Measurable.lintegral_kernel_prod_right
    exact hR.mul (hf.comp measurable_snd)
  have hRx : Measurable (fun z => R x.val z) := by
    exact hR.comp ((measurable_const : Measurable (fun _ : Fin n →
        ℝ => x.val)).prodMk measurable_id)
  have hinner (y : BrownianChamber n) :
      ∫⁻ z, f z.val ∂brownianChamberDoobKernel q y = G y.val :=
    brownianChamberDoobKernel_lintegral q hq y f hf
  -- Expand each Doob transition and transfer the outer integral to the killed law.
  calc
    ∫⁻ z, f z.val ∂((brownianChamberDoobKernel q) ∘ₖ (brownianChamberDoobKernel s)) x =
        ∫⁻ y, G y.val ∂brownianChamberDoobKernel s x := by
          rw [Kernel.lintegral_comp _ _ _ (show Measurable (fun z : BrownianChamber n => f z.val)
              from
            hf.comp measurable_subtypeVal)]
          exact lintegral_congr fun y => hinner y
    _ = ∫⁻ y, R x.val y * G y ∂brownianChamberKernel n s x.val :=
        brownianChamberDoobKernel_lintegral s hs x G hG
    _ = ∫⁻ y, ∫⁻ z, R x.val z * f z ∂brownianChamberKernel n q y
        ∂brownianChamberKernel n s x.val := by
          -- Survival places both endpoints in the chamber, where the weights cancel.
          apply lintegral_congr_ae
          filter_upwards [brownianChamberKernel_ae_strictMono s x.val] with y hy
          rw [show R x.val y * G y = ∫⁻ z, R x.val y * (R y z * f z)
              ∂brownianChamberKernel n q y by
                exact (lintegral_const_mul _ ((hR.comp
                  ((measurable_const : Measurable (fun _ : Fin n → ℝ => y)).prodMk
                    measurable_id)).mul hf)).symm]
          -- Survival places both endpoints in the chamber, where the weights cancel.
          apply lintegral_congr_ae
          filter_upwards [brownianChamberKernel_ae_strictMono q y] with z hz
          rw [← mul_assoc]
          congr 1
          exact brownianChamber_vandermonde_ratio_mul x ⟨y, hy⟩ ⟨z, hz⟩
    _ = ∫⁻ z, R x.val z * f z ∂brownianChamberKernel n (s + q) x.val := by
          -- Reassemble the killed iterated integral with its semigroup law.
          rw [brownianChamberKernel_semigroup, Kernel.lintegral_comp _ _ _ (show Measurable (fun z
            => R x.val z * f z) from hRx.mul hf)]
    _ = ∫⁻ z, f z.val ∂brownianChamberDoobKernel (s + q) x :=
        (brownianChamberDoobKernel_lintegral (s + q) (add_pos hs hq) x f hf).symm


/-- Chapman–Kolmogorov for the Vandermonde Doob transition, using
`brownianChamberKernel_semigroup` and the exact endpoint tilt. -/
theorem brownianChamberDoobKernel_semigroup (n : ℕ) (s q : ℝ≥0) :
    brownianChamberDoobKernel (n := n) (s + q) =
      (brownianChamberDoobKernel q) ∘ₖ (brownianChamberDoobKernel s) := by
  -- Zero elapsed time is represented by the identity kernel.
  by_cases hs : s = 0
  · subst s
    simpa only [zero_add] using (brownianChamberDoobKernel_comp_zero (n := n) q).1.symm
  by_cases hq : q = 0
  · subst q
    simpa only [add_zero] using (brownianChamberDoobKernel_comp_zero (n := n) s).2.symm
  -- At positive times, ambient test integrals identify the subtype laws.
  ext x : 1
  apply (MeasurableEmbedding.subtypeVal (measurableSet_brownian_chamber n)).map_injective
  ext A hA
  let f : (Fin n → ℝ) → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  calc
    (brownianChamberDoobKernel (s + q) x).map Subtype.val A =
        ∫⁻ z, f z.val ∂brownianChamberDoobKernel (s + q) x := by
          rw [← lintegral_map hf measurable_subtypeVal]
          exact (lintegral_indicator_one hA).symm
    _ = ∫⁻ z, f z.val ∂((brownianChamberDoobKernel q) ∘ₖ (brownianChamberDoobKernel s)) x :=
        (brownianChamberDoobKernel_lintegral_comp s q (pos_iff_ne_zero.mpr hs)
          (pos_iff_ne_zero.mpr hq) x f hf).symm
    _ = (((brownianChamberDoobKernel q) ∘ₖ (brownianChamberDoobKernel s)) x).map
        Subtype.val A := by
          rw [← lintegral_map hf measurable_subtypeVal]
          exact lintegral_indicator_one hA

end PathLaws
