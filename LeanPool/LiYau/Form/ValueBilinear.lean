/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ValueChain

/-! # Exact chain rule for a C¹ transform of an arbitrary form element -/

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

theorem bilin_values_remainder (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (p : D.LocalDomain univ (φ ∘ g)) (a : ∀ r, HasDerivAt φ (φ' r) r) (b : Continuous φ')
    (r : ℝ) :
    ∀ᵐ x ∂μ, |h.localBilin d f (φ ∘ g) x - r * h.localBilin d f g x| ≤
      √(h.localGamma d f x) * (|φ' (g x) - r| * √(h.localGamma d g x)) := by
  let ψ := fun z => φ z - r*z
  have t (z) : HasDerivAt ψ (φ' z - r) z := by
    simpa [ψ,Pi.sub_def] using (a z).sub ((hasDerivAt_id' z).const_mul r)
  have w : D.LocalDomain univ (ψ ∘ g) := by
    simpa [ψ,Function.comp_def,sub_eq_add_neg] using p.linear hg 1 (-r)
  have k := h.gamma_values_chain d hg w t (b.sub continuous_const)
  have j := h.localBilin_linear d hf p hg 1 (-r)
  simp only [one_mul,neg_mul,← sub_eq_add_neg,Function.comp_def] at j
  filter_upwards [h.localBilin_cs d f (ψ ∘ g),k,j] with x hx he hi
  have y := sqrt_le_sqrt he
  rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs] at y
  have z := hx.trans (mul_le_mul_of_nonneg_left y (sqrt_nonneg _))
  simp only [Function.comp_def,ψ] at z
  rw [hi] at z
  exact z

theorem bilin_values_chain (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (p : D.LocalDomain univ (φ ∘ g)) (a : ∀ r, HasDerivAt φ (φ' r) r) (b : Continuous φ') :
    ∀ᵐ x ∂μ, h.localBilin d f (φ ∘ g) x = φ' (g x) * h.localBilin d f g x := by
  let s := TopologicalSpace.denseSeq ℝ
  filter_upwards [ae_all_iff.mpr (fun n => h.bilin_values_remainder d hf hg p a b (s n))]
    with x hx
  let V := {r : ℝ | |h.localBilin d f (φ ∘ g) x - r * h.localBilin d f g x| ≤
    √(h.localGamma d f x) * (|φ' (g x) - r| * √(h.localGamma d g x))}
  have j : IsClosed V := isClosed_le (by fun_prop) (by fun_prop)
  have q : φ' (g x) ∈ V := closure_minimal (show range s ⊆ V by
    rintro _ ⟨n,rfl⟩; exact hx n) j (TopologicalSpace.denseRange_denseSeq ℝ _)
  simpa [V,sub_eq_zero] using q

omit [SigmaFinite μ] in
include h in
theorem lift_bounded_deriv (e : ⇑(D.j a) =ᵐ[μ] f) (z : φ 0 = 0)
    (i : ∀ r, HasDerivAt φ (φ' r) r) (b : ∀ r, |φ' r| ≤ M) :
    ∃ w : F, ⇑(D.j w) =ᵐ[μ] φ ∘ f := by
  let k : NNReal := ⟨|M|+1,by positivity⟩
  have p : 0 < (k:ℝ) := by change 0 < |M|+1; positivity
  have l : LipschitzOnWith k φ univ := by
    apply (convex_univ).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r _ => (i r).hasDerivWithinAt)
    intro r _
    change |φ' r| ≤ |M|+1
    linarith [b r,le_abs_self M]
  let ψ := fun x => φ x / (k:ℝ)
  have j : LipschitzWith 1 ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [ψ,Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos p,
      div_le_iff₀ p]
    simpa [Real.dist_eq,mul_comm] using l.dist_le_mul x (mem_univ _) y (mem_univ _)
  obtain ⟨v,q,_⟩ := h.normal_contraction ψ (by simp [ψ,z]) j a
  refine ⟨(k:ℝ) • v,?_⟩
  filter_upwards [rep_smul q (k:ℝ),e] with x hx he
  rw [hx,Function.comp_apply,he,Function.comp_apply]
  unfold ψ
  field_simp

end
end LiYau.FormData.IsDirichlet
