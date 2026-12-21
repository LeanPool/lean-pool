/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.OperatorChain
public import LeanPool.LiYau.Form.PartDuhamel

/-! # Cutoff calculus for arbitrary representatives in the generator domain -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
open Metric
variable {φ φ' : ℝ → ℝ} {M N : ℝ}
variable {φ'' : ℝ → ℝ} {C E : ℝ} {w : F}

theorem generator_chain [NeZero μ] (l : D.GeneratorBound f C)
    (j : ∀ᵐ x ∂μ, h.localGamma d f x ≤ E)
    (z : φ 0 = 0) (z' : φ' 0 = 0)
    (k : ∀ r, HasDerivAt φ (φ' r) r) (r : ∀ x, HasDerivAt φ' (φ'' x) x)
    (c : Continuous φ'') (m : ∀ x, |φ' x| ≤ M) (n : ∀ x, |φ'' x| ≤ N) :
    D.GeneratorBound (φ ∘ f) (M*C + N*E) ∧
      ∀ᵐ x ∂μ, h.localGamma d (φ ∘ f) x ≤ M^2 * E := by
  obtain ⟨hc,_,u,e,⟨a,rfl,o⟩,b⟩ := l
  obtain ⟨y,i⟩ := h.lift_bounded_deriv e z k m
  obtain ⟨w,p⟩ := h.lift_bounded_deriv e z' r n
  have cp := continuous_iff_continuousAt.mpr fun x => (r x).continuousAt
  have fm := (Lp.memLp (D.j a)).aestronglyMeasurable.congr e
  have q := mul_mem_L2 (cp.comp_aestronglyMeasurable fm)
    (ae_of_all μ fun x => m (f x)) (Lp.memLp u)
  have s := mul_mem_L2 (c.comp_aestronglyMeasurable fm)
    (ae_of_all μ fun x => n (f x)) (h.gamma_mem_L2 d e j)
  let v := (q.sub s).toLp _
  have g : ⇑v =ᵐ[μ] fun x => φ' (f x)*u x - φ'' (f x)*h.localGamma d f x :=
    (q.sub s).coeFn_toLp
  have hm := (abs_nonneg _).trans (m 0)
  have hn := (abs_nonneg _).trans (n 0)
  obtain ⟨x,hx⟩ := j.exists
  have he := (h.localGamma_nonneg d f x).trans hx
  constructor
  · refine ⟨by positivity,_,v,i,h.operator_chain d e ⟨a,rfl,o⟩ i p k r c m g,?_⟩
    filter_upwards [g,b,j] with x hx hy hz
    rw [hx]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (h.localGamma_nonneg d f x)]
    exact add_le_add (mul_le_mul (m _) hy (abs_nonneg _) hm)
      (mul_le_mul (n _) hz (h.localGamma_nonneg d f x) hn)
  filter_upwards [h.gamma_values_chain d (LocalDomain.of_global e) (LocalDomain.of_global i) k cp,
    j] with t ht he
  apply ht.trans
  have a := pow_le_pow_left₀ (abs_nonneg _) (m (f t)) 2
  rw [sq_abs] at a
  exact mul_le_mul a he (h.localGamma_nonneg d f t) (sq_nonneg _)

end
end LiYau.FormData.IsDirichlet
