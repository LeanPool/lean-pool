/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Queue gaussian cancellation -/

@[expose] public section

/-! # Gaussian cancellation for joint laws -/

open MeasureTheory ProbabilityTheory

namespace PathLaws

/-- Gaussian convolution cancellation for a joint law, using
`IndepFun.charFunDual_map_add_eq_mul` and `Measure.ext_of_charFunDual`. -/
theorem identDistrib_pair_of_gaussian_add
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ι κ : Type*} [Finite ι] [Finite κ]
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (S V : Ω → (ι → ℝ)) (Q : Ω → (κ → ℝ))
    (S' V' : Ω' → (ι → ℝ)) (Q' : Ω' → (κ → ℝ))
    (hS : HasGaussianLaw S P) (hSS : IdentDistrib S S' P P')
    (hV : AEMeasurable V P) (hQ : AEMeasurable Q P)
    (hV' : AEMeasurable V' P') (hQ' : AEMeasurable Q' P')
    (hInd : IndepFun S (fun ω => (V ω, Q ω)) P)
    (hInd' : IndepFun S' (fun ω => (V' ω, Q' ω)) P')
    (hSum : IdentDistrib (fun ω => (S ω + V ω, Q ω))
      (fun ω => (S' ω + V' ω, Q' ω)) P P') :
    IdentDistrib (fun ω => (V ω, Q ω)) (fun ω => (V' ω, Q' ω)) P P' := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  -- Embed the Gaussian noise into the first coordinate of the product.
  let L : (ι → ℝ) →L[ℝ] ((ι → ℝ) × (κ → ℝ)) := ContinuousLinearMap.inl ℝ _ _
  have hg : HasGaussianLaw (fun ω => (S ω, (0 : κ → ℝ))) P := hS.map_fun L
  have hi := hInd.comp L.measurable measurable_id
  have hi' := hInd'.comp L.measurable measurable_id
  have hs : IdentDistrib (fun ω => (S ω, (0 : κ → ℝ)))
      (fun ω => (S' ω, (0 : κ → ℝ))) P P' := hSS.comp L.measurable
  refine ⟨hV.prodMk hQ, hV'.prodMk hQ', Measure.ext_of_charFunDual (funext fun t => ?_)⟩
  -- Factor both characteristic functions and cancel the nonzero Gaussian factor.
  have he := congrArg (fun μ => charFunDual μ t) hSum.map_eq
  have he' : charFunDual (P.map (fun ω => (S ω, (0 : κ → ℝ)) + (V ω, Q ω))) t =
    charFunDual (P'.map (fun ω => (S' ω, (0 : κ → ℝ)) + (V' ω, Q' ω))) t := by simpa using he
  rw [hi.charFunDual_map_fun_add_eq_mul hg.aemeasurable (hV.prodMk hQ),
    hi'.charFunDual_map_fun_add_eq_mul hs.aemeasurable_snd (hV'.prodMk hQ'),
    Pi.mul_apply, Pi.mul_apply, ← hs.map_eq] at he'
  apply mul_left_cancel₀ (a := charFunDual (P.map (fun ω => (S ω, (0 : κ → ℝ)))) t) ?_ he'
  rw [hg.charFunDual_map_eq t]
  exact Complex.exp_ne_zero _

/-- Independence survives cancellation of an independent Gaussian summand, by
`indepFun_iff_charFunDual_prod`. -/
theorem indepFun_of_gaussian_add
    {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type*} [Finite ι] [Finite κ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S V : Ω → (ι → ℝ)) (Q : Ω → (κ → ℝ))
    (hS : HasGaussianLaw S P) (hV : AEMeasurable V P) (hQ : AEMeasurable Q P)
    (hInd : IndepFun S (fun ω => (V ω, Q ω)) P)
    (hOut : IndepFun (fun ω => S ω + V ω) Q P) : IndepFun V Q P := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  let A : (ι → ℝ) →L[ℝ] ((ι → ℝ) × (κ → ℝ)) := ContinuousLinearMap.inl ℝ _ _
  have hg : HasGaussianLaw (fun ω => (S ω, (0 : κ → ℝ))) P := hS.map_fun A
  have hi := hInd.comp A.measurable measurable_id
  have hv : IndepFun S V P := hInd.comp measurable_id measurable_fst
  apply (indepFun_iff_charFunDual_prod hV hQ).2
  intro t
  -- Factor the joint law and the first marginal of the output.
  have hout := (indepFun_iff_charFunDual_prod (hS.aemeasurable.add hV) hQ).1 hOut t
  have hj := hi.charFunDual_map_fun_add_eq_mul hg.aemeasurable (hV.prodMk hQ)
  have hm := hv.charFunDual_map_fun_add_eq_mul hS.aemeasurable hV
  have hn : charFunDual (P.map (fun ω => (S ω, (0 : κ → ℝ)))) t ≠ 0 := by
    rw [hg.charFunDual_map_eq t]
    exact Complex.exp_ne_zero _
  -- Identify the embedded noise factor and cancel its nonzero exponential.
  apply mul_left_cancel₀ hn
  have hf : charFunDual (P.map (fun ω => (S ω, (0 : κ → ℝ)))) t =
      charFunDual (P.map S) (t.comp A) := by
    rw [← charFunDual_map A t, AEMeasurable.map_map_of_aemeasurable A.measurable.aemeasurable
      hS.aemeasurable]
    rfl
  have hj' := congrFun hj t
  have hm' := congrFun hm (t.comp A)
  simp only [Pi.mul_apply] at hj' hm'
  simp only [Prod.mk_add_mk, zero_add] at hj'
  simp only [Pi.add_apply] at hout
  change charFunDual (P.map (S + V)) (t.comp A) = _ at hm'
  rw [hj', hm', ← hf] at hout
  simpa [mul_assoc] using hout

end PathLaws
