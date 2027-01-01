/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.DaviesWeight

/-! # Weighted gradient energy with an explicit generator term -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real

variable {φ : X → ℝ} {M l : ℝ} {T : F →L[ℝ] F}

theorem weighted_scalar (b c u l : ℝ) (hc : 0 ≤ c) (hb : |b| ≤ Real.sqrt c)
    (w : ℝ) (hw : 0 ≤ w) :
    w*c ≤ 2*(w*c + u*(2*l*w*b)) + 4*l^2 * (u*(w*u)) := by
  have j := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,Real.sq_sqrt hc] at j
  nlinarith only [mul_le_mul_of_nonneg_left j hw,mul_nonneg hw (sq_nonneg (b+2*l*u))]

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
include m in
theorem weighted_gradient (a : LipschitzWith 1 φ)
    (e : ∀ v, ∀ᵐ x ∂μ, D.j (T v) x = daviesWeight l φ x * D.j v x)
    {u : F} (c : Continuous f) (r : ⇑(D.j u) =ᵐ[μ] f) :
    Integrable (fun x => daviesWeight l φ x * h.localGamma d f x) μ ∧
    (∫ x, daviesWeight l φ x * h.localGamma d f x ∂μ) ≤
      2 * D.energy u (T u) + 4*l^2 * D.mass (T u) u := by
  obtain ⟨_,i,j⟩ := h.intrinsic_unit d m a
  let ψ := fun z : ℝ => exp (2*l*z)
  let ψ' := fun z : ℝ => 2*l*exp (2*l*z)
  have t (z : ℝ) (_ : z ∈ univ) : HasDerivAt ψ (ψ' z) z := by
    simpa [ψ,ψ',mul_comm] using ((hasDerivAt_id' z).const_mul (2*l)).exp
  have k : ContinuousOn ψ' univ := by unfold ψ'; fun_prop
  have b := (h.localGamma_chain d isOpen_univ (fun _ => mem_univ _) t k a.continuous i).1
  have u' := LocalDomain.of_global (U := univ) r
  have q := (h.localBilin_product d u' b u' (by unfold ψ; fun_prop) c).2
  have y := h.localBilin_chain d u' i isOpen_univ (fun _ => mem_univ _) t k a.continuous
  have z : ⇑(D.j (T u)) =ᵐ[μ] fun x => (ψ ∘ φ) x * f x := by
    filter_upwards [e u,r] with x hx he
    rw [hx,he]
    rfl
  obtain ⟨I,E⟩ := h.localBilin_mass d r z
  have Z := L2.integrable_inner (𝕜 := ℝ) (D.j (T u)) (D.j u)
  have B := (I.const_mul 2).add (Z.const_mul (4*l^2))
  have g : ∀ᵐ x ∂μ, daviesWeight l φ x * h.localGamma d f x ≤
      2*h.localBilin d f (fun y => (ψ ∘ φ) y * f y) x +
      4*l^2 * inner ℝ (D.j (T u) x) (D.j u x) := by
    filter_upwards [q,y,h.localBilin_self d u',h.localBilin_cs d f φ,j,z,r]
      with x hq hy hs hc hj hz hr
    rw [hq,hy,hs,hz,hr]
    have A := hc.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr hj))
    exact weighted_scalar _ _ _ _ (h.localGamma_nonneg d _ _) A _ (exp_pos _).le
  have J : Integrable (fun x => daviesWeight l φ x * h.localGamma d f x) μ := by
    refine B.mono' ?_ ?_
    · have h₀ := h.localGamma_measurable d f
      have h₁ := a.continuous
      unfold daviesWeight
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards [g] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (daviesWeight_pos _ _ _).le
      (h.localGamma_nonneg d _ _))]
    exact hx
  refine ⟨J,(integral_mono_ae J B g).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (I.const_mul _) (Z.const_mul _),integral_const_mul,
    integral_const_mul,E,D.mass_eq]
  rfl

end
end LiYau.FormData.IsDirichlet
