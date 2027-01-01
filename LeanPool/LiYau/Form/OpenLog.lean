/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import LeanPool.LiYau.Form.GammaChain

/-! # Exact logarithmic chain rule on open sets -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (hd₀ : D.IsDirichlet) (d₀ : hd₀.EnergyDominant)

theorem IsDirichlet.log_open {U : Set X} {f : X → ℝ} (o : IsOpen U)
    (l : D.LocalDomain U f) (c : ContinuousOn f U) (p : ∀ x ∈ U, 0 < f x) :
    ∀ᵐ y ∂μ.restrict U, hd₀.localGamma d₀ (fun x => Real.log (f x)) y =
      hd₀.localGamma d₀ f y / f y ^ 2 := by
  obtain ⟨a,b⟩ := hd₀.localGamma_chain_on d₀ o (S := Ioi (0:ℝ)) isOpen_Ioi p
    (φ := Real.log) (φ' := fun z => z⁻¹)
    (fun z hz => Real.hasDerivAt_log (ne_of_gt hz))
    (continuousOn_id.inv₀ (fun _ hz => ne_of_gt hz)) c l
  have t := (hd₀.localGamma_chain_on d₀ o isOpen_univ (fun _ _ => mem_univ _)
    (fun z _ => Real.hasDerivAt_exp z) Real.continuous_exp.continuousOn
    (c.log (fun x hx => (p x hx).ne')) a).2
  have e : hd₀.localGamma d₀ (Real.exp ∘ fun x => Real.log
    (f x)) =ᵐ[μ.restrict U] hd₀.localGamma d₀ f :=
    hd₀.localGamma_local d₀ o (c := 0)
      (ae_of_all _ fun x hx => by simp [Real.exp_log (p x hx)])
  filter_upwards [b,t,e,ae_restrict_mem o.measurableSet] with x hx hy he hm
  rw [he] at hy
  simp only [Function.comp_def,Real.exp_log (p x hm)] at hx hy
  rw [inv_pow,mul_comm,← div_eq_mul_inv] at hx
  exact le_antisymm hx ((div_le_iff₀ (sq_pos_of_pos (p x hm))).mpr (by rwa [mul_comm]))

end
end LiYau.FormData
