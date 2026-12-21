/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Finite products of probability measures and kernels -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.ProductKernel

/-- The nonnegative integral of a product of measurable coordinate functions
under the finite product law is the product of their marginal integrals,
by `ProbabilityTheory.iIndepFun_pi` and
`ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun`. -/
theorem lintegral_product_coordinates {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ p, ∏ i, f i (p i) ∂Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂μ i := by
  -- The coordinate functions are independent under the product measure.
  have hind : iIndepFun (fun i p => f i (p i)) (Measure.pi μ) :=
    iIndepFun_pi (fun i => (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => (hf i).comp (measurable_pi_apply i))]
  -- Each coordinate projection has its specified marginal law.
  apply Finset.prod_congr rfl
  intro i _
  rw [← MeasureTheory.lintegral_map (hf i) (measurable_pi_apply i)]
  rw [Measure.pi_map_eval]
  simp only [measure_univ, Finset.prod_const_one, one_smul]

/-- The pushforward that collects the input and output coordinates into
separate vectors turns a finite product of composition-products into the
composition-product of the input measure and the coordinatewise product kernel.
The proof uses `MeasureTheory.Measure.pi_eq_generateFrom` and
`MeasureTheory.Measure.compProd_apply_prod`. -/
theorem regroup_compProd {n : ℕ} {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (κ : Fin n → Kernel A B) [∀ i, IsMarkovKernel (κ i)]
    (K : Kernel (Fin n → A) (Fin n → B)) [IsMarkovKernel K]
    (hK : ∀ p, K p = Measure.pi (fun i => κ i (p i))) :
    (Measure.pi fun i => μ i ⊗ₘ κ i).map
      (fun p => (fun i => (p i).1, fun i => (p i).2)) = (Measure.pi μ) ⊗ₘ K := by
  classical
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B (Fin n)
  -- Rectangles generate the scalar pair spaces, with univ as a finite cover.
  have hr : ((Measure.pi μ) ⊗ₘ K).map e.symm =
      Measure.pi (fun i => μ i ⊗ₘ κ i) := by
    symm
    apply Measure.pi_eq_generateFrom (fun _ => generateFrom_prod)
      (fun _ => isPiSystem_prod)
      (fun i => ⟨fun _ => univ,
        fun _ => ⟨univ, .univ, univ, .univ, univ_prod_univ⟩,
        fun _ => measure_lt_top _ _, by simp only [iUnion_const]⟩)
    intro c hc
    choose a ha b hb hab using hc
    change ∀ i, a i ×ˢ b i = c i at hab
    rw [Measure.map_apply e.symm.measurable (.univ_pi fun i =>
      hab i ▸ (ha i).prod (hb i))]
    have he : e.symm ⁻¹' (univ.pi c) = (univ.pi a) ×ˢ (univ.pi b) := by
      change (fun p : (Fin n → A) × (Fin n → B) =>
        fun i => (p.1 i, p.2 i)) ⁻¹' (univ.pi c) = _
      ext p
      simp only [mem_preimage, ← hab, mem_prod, mem_pi, mem_univ,
        forall_const, forall_and]
    rw [he, Measure.compProd_apply_prod (.univ_pi ha) (.univ_pi hb)]
    simp_rw [hK, Measure.pi_pi]
    -- The rectangle indicator is a product of coordinate indicators.
    rw [← lintegral_indicator (.univ_pi ha)]
    have hi : (univ.pi a).indicator (fun p => ∏ i, κ i (p i) (b i)) =
        (fun p => ∏ i, (a i).indicator (fun v => κ i v (b i)) (p i)) := by
      funext p
      simp only [Set.indicator_apply, mem_pi, mem_univ, forall_const,
        Finset.prod_ite_zero, Finset.mem_univ, forall_const]
    rw [hi, lintegral_product_coordinates μ _ (fun i =>
      ((κ i).measurable_coe (hb i)).indicator (ha i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [lintegral_indicator (ha i), ← Measure.compProd_apply_prod (ha i) (hb i), hab i]
  -- Undo the measurable regrouping to obtain the joint vector law.
  change (Measure.pi fun i => μ i ⊗ₘ κ i).map e = _
  rw [← hr, e.map_map_symm]

end PathLaws.ProductKernel
