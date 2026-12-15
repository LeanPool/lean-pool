/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Kernel

/-!
# Integration by parts for the cosine transform

`cosT K'' = −K'(0) − z² cosT K`, for admissible `K`, `K'`, and `K''`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DBN

lemma hasDerivAt_cos_mul (z : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cos (z * y)) (-Complex.sin (z * x) * z) x := by
  have h1 := (Complex.hasDerivAt_cos (z * x)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul z)
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.cos (z * w)) (-Complex.sin (z * x) * z) (x : ℂ) :=
    h1.congr_deriv (by simp)
  exact h2.comp_ofReal

lemma hasDerivAt_sin_mul (z : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sin (z * y)) (Complex.cos (z * x) * z) x := by
  have h1 := (Complex.hasDerivAt_sin (z * x)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul z)
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.sin (z * w)) (Complex.cos (z * x) * z) (x : ℂ) :=
    h1.congr_deriv (by simp)
  exact h2.comp_ofReal

lemma integrableOn_cos_mul {K : ℝ → ℝ} (hK : Admissible K) (z : ℂ) :
    IntegrableOn (fun x : ℝ ↦ Complex.cos (z * x) * (K x : ℂ)) (Ioi 0) :=
  (integrableOn_cos_kernel hK z).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

lemma integrableOn_sin_mul {K : ℝ → ℝ} (hK : Admissible K) (z : ℂ) :
    IntegrableOn (fun x : ℝ ↦ Complex.sin (z * x) * (K x : ℂ)) (Ioi 0) :=
  (integrableOn_kernel hK Complex.continuous_sin norm_sin_le_exp z).congr_fun
    (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

/-- **Integration by parts, twice.** -/
theorem cosT_of_hasDerivAt_two {K K₁ K₂ : ℝ → ℝ} (hK : Admissible K) (hK₁ : Admissible K₁)
    (hK₂ : Admissible K₂) (hd : ∀ u, HasDerivAt K (K₁ u) u) (hd₁ : ∀ u, HasDerivAt K₁ (K₂ u) u)
    (z : ℂ) : cosT K₂ z = -(K₁ 0 : ℂ) - z ^ 2 * cosT K z := by
  have hKc : ∀ x, HasDerivAt (fun y : ℝ ↦ (K y : ℂ)) (K₁ x : ℂ) x := fun x ↦ (hd x).ofReal_comp
  have hK₁c : ∀ x, HasDerivAt (fun y : ℝ ↦ (K₁ y : ℂ)) (K₂ x : ℂ) x :=
    fun x ↦ (hd₁ x).ofReal_comp
  have hK₁cont : Continuous K₁ := continuous_iff_continuousAt.mpr fun x ↦ (hd₁ x).continuousAt
  have hKcont : Continuous K := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  -- Step A: `∫ cos·K₂ = −K₁(0) − ∫ (−z sin)·K₁`.
  have iA : IntegrableOn (fun x : ℝ ↦ (-Complex.sin (z * x) * z) * (K₁ x : ℂ)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_sin_mul hK₁ z).const_mul (-z)) (fun x _ ↦ by ring)
      measurableSet_Ioi
  have stepA : ∫ x in Ioi (0 : ℝ), Complex.cos (z * x) * (K₂ x : ℂ) =
      0 - (K₁ 0 : ℂ) - ∫ x in Ioi (0 : ℝ), (-Complex.sin (z * x) * z) * (K₁ x : ℂ) := by
    refine integral_Ioi_mul_deriv_eq_deriv_mul (u := fun y : ℝ ↦ Complex.cos (z * y))
      (v := fun y : ℝ ↦ (K₁ y : ℂ)) (fun x _ ↦ hasDerivAt_cos_mul z x) (fun x _ ↦ hK₁c x)
      (integrableOn_cos_mul hK₂ z) iA ?_ ?_
    · have hc : Continuous (fun x : ℝ ↦ Complex.cos (z * x) * (K₁ x : ℂ)) := by
        have := Complex.continuous_ofReal.comp hK₁cont
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simp only [ofReal_zero, mul_zero, Complex.cos_zero, one_mul] at this
      exact this
    · exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
        (fun x _ ↦ (hasDerivAt_cos_mul z x).mul (hK₁c x)) (iA.add (integrableOn_cos_mul hK₂ z))
        (integrableOn_cos_mul hK₁ z)
  -- Step B: `∫ sin·K₁ = −∫ (z cos)·K`.
  have iB : IntegrableOn (fun x : ℝ ↦ (Complex.cos (z * x) * z) * (K x : ℂ)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_cos_mul hK z).const_mul z) (fun x _ ↦ by ring)
      measurableSet_Ioi
  have stepB : ∫ x in Ioi (0 : ℝ), Complex.sin (z * x) * (K₁ x : ℂ) =
      0 - 0 - ∫ x in Ioi (0 : ℝ), (Complex.cos (z * x) * z) * (K x : ℂ) := by
    refine integral_Ioi_mul_deriv_eq_deriv_mul (u := fun y : ℝ ↦ Complex.sin (z * y))
      (v := fun y : ℝ ↦ (K y : ℂ)) (fun x _ ↦ hasDerivAt_sin_mul z x) (fun x _ ↦ hKc x)
      (integrableOn_sin_mul hK₁ z) iB ?_ ?_
    · have hc : Continuous (fun x : ℝ ↦ Complex.sin (z * x) * (K x : ℂ)) := by
        have := Complex.continuous_ofReal.comp hKcont
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simp only [ofReal_zero, mul_zero, Complex.sin_zero, zero_mul] at this
      exact this
    · exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
        (fun x _ ↦ (hasDerivAt_sin_mul z x).mul (hKc x)) (iB.add (integrableOn_sin_mul hK₁ z))
        (integrableOn_sin_mul hK z)
  -- Assembly.
  have e1 : cosT K₂ z = ∫ x in Ioi (0 : ℝ), Complex.cos (z * x) * (K₂ x : ℂ) := by
    rw [cosT]
    congr! 1
    funext x
    ring
  have e2 : ∫ x in Ioi (0 : ℝ), (-Complex.sin (z * x) * z) * (K₁ x : ℂ) =
      -z * ∫ x in Ioi (0 : ℝ), Complex.sin (z * x) * (K₁ x : ℂ) := by
    rw [← integral_const_mul]
    congr! 1
    funext x
    ring
  have e3 : ∫ x in Ioi (0 : ℝ), (Complex.cos (z * x) * z) * (K x : ℂ) = z * cosT K z := by
    rw [cosT, ← integral_const_mul]
    congr! 1
    funext x
    ring
  rw [e1, stepA, e2, stepB, e3]
  ring

end DBN
