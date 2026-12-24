/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatIteration

/-! # Cutoff errors for a sequence of local Laplacians -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace LiYau.LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : LinkKernel X)

omit [BorelSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma square_cross {f χ : X → ℝ} (hi : Integrable (G.Γ f) G.μ)
    {C : ℝ} (hb : ∀ᵐ x ∂G.μ, G.Γ χ x ≤ C) :
    G.SquareData (fun x => 2 * G.Γb χ f x) := by
  have hm : Measurable (fun x => 2 * G.Γb χ f x) := measurable_const.mul (G.Γb_meas χ f)
  refine ⟨hm,(hi.const_mul (4*C)).mono' (hm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards [hb,G.cs χ f] with x hx h
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (G.Γ_nonneg _ _),Real.sq_sqrt (G.Γ_nonneg _ _)] at he
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
  linarith [he.trans (mul_le_mul_of_nonneg_right hx (G.Γ_nonneg f x))]

variable {o : X} {ρ : ℝ} {A Λ δ : ℝ}

/-- One cutoff for all the iterates. The error need only be in L² since it
vanishes on the half ball and the Davies–Gaffney argument applies. -/
theorem localize_chain (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    (hρ : 0 < ρ) (hρR : ρ ≤ 1) {f : ℕ → X → ℝ}
    (hf : ∀ k, G.SquareData (f k)) (hi : ∀ k, Integrable (G.Γ (f k)) G.μ)
    (hp : ∀ k, G.S.Poisson (ball o ρ) (f k) (f (k + 1))) :
    ∃ u e : ℕ → X → ℝ, (∀ k, G.SquareData (u k)) ∧ (∀ k, G.SquareData (e k)) ∧
      (∀ k, G.Growth o (ρ/4) (e k) 0) ∧
      (∀ k, G.LDom (u k) (fun x => u (k+1) x + e k x)) ∧ EqOn (u 0) (f 0) (ball o (ρ/4)) := by
  have h : ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ G.LY a (a / 1^2) d :=
    ⟨A+Λ,δ,by linarith,hδ,G.toHeatKernelSpace.LY_mono hLY (by linarith) (by norm_num; linarith)⟩
  obtain ⟨c,Cw,hc,hCw,hD,hBE⟩ := (G.theoremC_i_iff_iii one_pos).mp h
  obtain ⟨r,C,_,hr,_,hC,_,hPHI,_⟩ := G.i_to_PHI_PE one_pos h
  obtain ⟨χ,hχc,hχ01,hχ1,hχcs,hχsupp,hχLb,_,hΓχ⟩ :=
    G.toCutKernel.rev_cut (fun y x t ht => geo_step y x t ht) hc hD hCw hBE one_pos o ρ hρ hρR
  obtain ⟨l,hl,hlm,hlb⟩ := G.Lb_LDom χ _ hχLb
  let u := fun k x => χ x * f k x
  let e := fun k x => f k x * l x + 2 * G.Γb χ (f k) x
  have he (k : ℕ) : G.SquareData (e k) := by
    have hh := ((hf k).mul hlm hlb).add (G.square_cross (hi k) hΓχ)
    simpa only [e,mul_comm] using hh
  have hz : ∀ᵐ x ∂G.μ, x ∈ ball o (ρ/2) → l x = 0 :=
    (ae_restrict_iff' measurableSet_ball).mp (G.L_local χ l hl _ isOpen_ball 1 hχ1)
  have hcst := (ae_restrict_iff' measurableSet_ball).mp
    (G.Γ_local χ (fun _ => 1) _ isOpen_ball hχ1)
  refine ⟨u,e,fun k => (hf k).mul hχc.measurable (C := 1) (ae_of_all _ fun x => by
    rw [abs_of_nonneg (hχ01 x).1]; exact (hχ01 x).2),he,?_,?_,?_⟩
  · intro k
    have h0 : ∀ᵐ x ∂G.μ, x ∈ ball o (ρ/2) → e k x = 0 := by
      filter_upwards [hz,hcst,G.toPEKernel.Γ_const 1,G.cs χ (f k)] with x hx hx' h1 h2 hxo
      rw [hx' hxo,h1,Real.sqrt_zero,zero_mul] at h2
      simp [e,hx hxo,abs_nonpos_iff.mp h2]
    obtain ⟨T,hT,hb⟩ := G.F_vanish hc hD hr hC hPHI hρ hρR (he k).1 (he k).fin h0 one_pos
    refine ⟨T/2,1,by positivity,zero_le_one,fun t ht x hx => ?_⟩
    rw [pow_zero,div_one]
    exact hb t ⟨ht.1,by linarith [ht.2]⟩ x hx
  · intro k
    simpa only [u,e,add_assoc] using
      G.Poisson_product _ _ _ (hp k) isOpen_ball χ l hl hχc hχcs hχsupp
  intro x hx
  simp [u,hχ1 x (ball_subset_ball (by linarith : ρ/4 ≤ ρ/2) hx)]

end LiYau.LinkKernel
