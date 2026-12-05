/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Integral.Pi

/-! # Pair insertion Fubini -/

@[expose] public section

open MeasureTheory

namespace C187.PassB

noncomputable section

private def regroup {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] :
    ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D)) :=
  { toEquiv := Equiv.prodProdProdComm A B C D
    measurable_toFun := ((measurable_fst.fst).prodMk measurable_snd.fst).prodMk
      ((measurable_fst.snd).prodMk measurable_snd.snd)
    measurable_invFun := ((measurable_fst.fst).prodMk measurable_snd.fst).prodMk
      ((measurable_fst.snd).prodMk measurable_snd.snd) }

private theorem measurePreserving_regroup {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] [SigmaFinite μd] :
    MeasurePreserving (regroup : ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  let e1 : ((A × B) × (C × D)) ≃ᵐ A × B × (C × D) := MeasurableEquiv.prodAssoc
  let e2 : B × C × D ≃ᵐ (B × C) × D := MeasurableEquiv.prodAssoc.symm
  let e3 : (B × C) × D ≃ᵐ (C × B) × D :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl D)
  let e4 : (C × B) × D ≃ᵐ C × B × D := MeasurableEquiv.prodAssoc
  let e5 : A × C × B × D ≃ᵐ (A × C) × (B × D) := MeasurableEquiv.prodAssoc.symm
  have h1 : MeasurePreserving e1 _ _ := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 : MeasurePreserving e2 _ _ := (measurePreserving_prodAssoc μb μc μd).symm _
  have h3 : MeasurePreserving e3 _ _ :=
    (Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd)
  have h4 : MeasurePreserving e4 _ _ := measurePreserving_prodAssoc μc μb μd
  have h5 : MeasurePreserving e5 _ _ := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm _
  exact h5.comp (((MeasurePreserving.id μa).prod (h4.comp (h3.comp h2))).comp h1)

/-- Contract a pair insertion by integrating the untouched slots in both populations first. -/
theorem integral_pairInsertion_marginals {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (τ : Measure C)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite τ]
    (f : A × B → ℝ) (g : A × C → ℝ) (v : A → A → ℝ)
    (h : Integrable (fun x : (A × B) × (A × C) =>
      v x.1.1 x.2.1 * (f x.1 * g x.2)) ((μ.prod ν).prod (μ.prod τ))) :
    let G (a : A × A) := v a.1 a.2 * ((∫ b, f (a.1, b) ∂ν) * (∫ c, g (a.2, c) ∂τ))
    Integrable G (μ.prod μ) ∧
    (∫ x : (A × B) × (A × C), v x.1.1 x.2.1 * (f x.1 * g x.2)
      ∂((μ.prod ν).prod (μ.prod τ))) = ∫ a, G a ∂(μ.prod μ) := by
  intro G
  let e : ((A × B) × (A × C)) ≃ᵐ ((A × A) × (B × C)) := regroup
  have he := measurePreserving_regroup μ ν μ τ
  let F (x : (A × A) × (B × C)) :=
    v x.1.1 x.1.2 * (f (x.1.1, x.2.1) * g (x.1.2, x.2.2))
  have hF : Integrable F ((μ.prod μ).prod (ν.prod τ)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mp h
  have hinner (a : A × A) : (∫ b : B × C, F (a,b) ∂(ν.prod τ)) = G a := by
    change (∫ b : B × C, v a.1 a.2 * (f (a.1, b.1) * g (a.2, b.2)) ∂(ν.prod τ)) = _
    rw [integral_const_mul, integral_prod_mul (fun b => f (a.1, b)) (fun c => g (a.2, c))]
  refine ⟨hF.integral_prod_left.congr (ae_of_all _ hinner), ?_⟩
  rw [show (∫ x : (A × B) × (A × C), v x.1.1 x.2.1 * (f x.1 * g x.2)
      ∂((μ.prod ν).prod (μ.prod τ))) =
      (∫ x, F x ∂((μ.prod μ).prod (ν.prod τ))) from he.integral_comp' F]
  rw [integral_prod F hF]
  exact integral_congr_ae (ae_of_all _ hinner)

end

end C187.PassB
