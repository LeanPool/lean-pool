/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.FormShift

/-! # Covariance of the energy density of bounded generator elements -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L
variable {w : Lp ℝ 2 μ}

section
variable (Z : LeftForm D)
omit K L
include Z

theorem form_translate_gamma_test (z : X) (l : D.HasOperator (D.j a) w)
    (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M) {q : Lp ℝ 2 μ} (j : ∀ᵐ x ∂μ, 0 ≤ q x ∧ q x ≤ 1) :
    (∫ x, h.formGamma d (Z.shift z a) x * leftL2 z q x ∂μ) =
      ∫ x, h.formGamma d a x * q x ∂μ := by
  obtain ⟨b,e⟩ := h.bounded_product a a i i
  simp_rw [← sq] at e
  have y : MemLp (fun x => D.j a x * q x) 2 μ := by
    refine (Lp.memLp (D.j a)).of_le
      ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [j] with x hx
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  let v := y.toLp _
  have g : ⇑v =ᵐ[μ] fun x => D.j a x * q x := y.coeFn_toLp
  have u := h.jump_ambient_limit d i j g e l
  have f := (measurePreserving_mul_left μ z).quasiMeasurePreserving
  have i' : ∀ᵐ x ∂μ, |D.j (Z.shift z a) x| ≤ M := by
    filter_upwards [Z.shift_rep z (a:=a) EventuallyEq.rfl,f.ae i] with x hx hy
    rwa [hx]
  have j' : ∀ᵐ x ∂μ, 0 ≤ leftL2 z q x ∧ leftL2 z q x ≤ 1 := by
    filter_upwards [leftL2_rep z q,f.ae j] with x hx hy
    rwa [hx]
  have g' : ⇑(leftL2 z v) =ᵐ[μ] fun x => D.j (Z.shift z a) x * leftL2 z q x := by
    filter_upwards [leftL2_rep z v,f.ae g,leftL2_rep z q,
      Z.shift_rep z (a:=a) EventuallyEq.rfl] with x hx hy hz hi
    rw [hx,hy,hz,hi]
  have e' : ∀ᵐ x ∂μ, D.j (Z.shift z b) x = D.j (Z.shift z a) x ^ 2 := by
    filter_upwards [Z.shift_rep z (a:=a) EventuallyEq.rfl,
      Z.shift_rep z (a:=b) EventuallyEq.rfl,f.ae e] with x hx hy hz
    rw [hx,hy,hz]
  have shiftedOperator : D.HasOperator (D.j (Z.shift z a)) (leftL2 z w) := by
    rw [Z.j_shift]
    exact Z.operator (h := h) z l
  have u' := h.jump_ambient_limit d i' j' g' e' shiftedOperator
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  apply tendsto_nhds_unique_of_eventuallyEq u' u
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Z.j_shift,Z.j_shift,Z.shift_increment z ht]

theorem form_translate_gamma (z : X) (l : D.HasOperator (D.j a) w)
    (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M) :
    h.formGamma d (Z.shift z a) =ᵐ[μ] fun x => h.formGamma d a (z*x) := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (h.formGamma_integrable d _).integrableOn)
    (fun _ _ _ => ((h.formGamma_integrable d a).comp_mul_left z).integrableOn) ?_
  intro S s k
  let u := indicatorConstLp 2 s k.ne (1:ℝ)
  let q := leftL2 z⁻¹ u
  have g : ⇑u =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have b : ∀ᵐ x ∂μ, 0 ≤ u x ∧ u x ≤ 1 := by
    filter_upwards [g] with x hx
    rw [hx]
    by_cases h : x ∈ S <;> simp [h]
  have j : ∀ᵐ x ∂μ, 0 ≤ q x ∧ q x ≤ 1 := by
    filter_upwards [leftL2_rep z⁻¹ u,(measurePreserving_mul_left μ z⁻¹).quasiMeasurePreserving.ae b]
      with x hx hy
    unfold q
    rwa [hx]
  have t := form_translate_gamma_test d Z z l i j
  have e : leftL2 z q = u := leftL2_inverse _ _
  rw [e,← integral_mul_left_eq_self (μ:=μ) (fun x => h.formGamma d a x * q x) z] at t
  rw [← integral_indicator s,← integral_indicator s]
  refine Eq.trans ?_ (t.trans ?_)
  · apply integral_congr_ae
    filter_upwards [g] with x hx
    rw [hx]
    by_cases h : x ∈ S <;> simp [h]
  apply integral_congr_ae
  filter_upwards [g,leftL2_rep z q] with x hx he
  rw [← he,e,hx]
  by_cases h : x ∈ S <;> simp [h]

end

theorem translate_gamma_test (z : X) (l : D.HasOperator (D.j a) w)
    (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M) {q : Lp ℝ 2 μ} (j : ∀ᵐ x ∂μ, 0 ≤ q x ∧ q x ≤ 1) :
    (∫ x, h.formGamma d (K.translate L z a) x * leftL2 z q x ∂μ) =
      ∫ x, h.formGamma d a x * q x ∂μ := by
  rw [K.translate_eq_shift]
  exact form_translate_gamma_test d (K.leftForm L) z l i j

theorem translate_gamma (z : X) (l : D.HasOperator (D.j a) w)
    (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M) :
    h.formGamma d (K.translate L z a) =ᵐ[μ] fun x => h.formGamma d a (z*x) := by
  rw [K.translate_eq_shift]
  exact form_translate_gamma d (K.leftForm L) z l i

end Kernel
end
end LiYau.FormData.IsDirichlet
