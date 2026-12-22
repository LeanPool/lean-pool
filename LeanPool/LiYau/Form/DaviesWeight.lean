/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BridgeKernel

/-! # Exponential weights and the weighted energy bound -/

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

/-- The exponential multiplier for the weighted heat estimate. -/
def daviesWeight (l : ℝ) (φ : X → ℝ) (x : X) := exp (2*l*φ x)

omit [MetricSpace X] [MeasurableSpace X] in
theorem daviesWeight_pos (l : ℝ) (φ : X → ℝ) (x : X) : 0 < daviesWeight l φ x :=
  exp_pos _

variable {φ : X → ℝ} {M l : ℝ} {T : F →L[ℝ] F}

omit [MeasurableSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [CompleteSpace X] in
theorem daviesWeight_lip (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ M) (p : 0 ≤ l) :
    ∃ k, LipschitzWith k (daviesWeight l φ) := by
  let C := exp (2*l*M)
  have hc : 0 ≤ C := (exp_pos _).le
  have t : LipschitzOnWith ⟨C,hc⟩ exp (Iic (2*l*M)) := by
    apply (convex_Iic _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_exp z).hasDerivWithinAt)
    intro z hz
    change |exp z| ≤ C
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr hz
  refine ⟨⟨C*(2*l),by positivity⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have r (z : X) : 2*l*φ z ∈ Iic (2*l*M) := mul_le_mul_of_nonneg_left (b z) (by positivity)
  have w := t.dist_le_mul _ (r x) _ (r y)
  rw [Real.dist_eq (2*l*φ x),← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*l)] at w
  refine w.trans ?_
  change C * (2*l * |φ x - φ y|) ≤ C*(2*l)*dist x y
  rw [mul_assoc C,← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by simpa using a.dist_le_mul x y) (show 0 ≤ 2*l by positivity)) hc

omit [CompleteSpace X] in
include m in
theorem davies_multiplier (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ M) (p : 0 ≤ l) :
    ∃ T : F →L[ℝ] F, ∀ v, ∀ᵐ x ∂μ, D.j (T v) x = daviesWeight l φ x * D.j v x := by
  obtain ⟨_,i⟩ := daviesWeight_lip a b p
  have j (x) : |daviesWeight l φ x| ≤ exp (2*l*M) := by
    rw [abs_of_pos (daviesWeight_pos _ _ _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (b x) (by positivity))
  obtain ⟨L,e,_⟩ := (h.intrinsic_compatible d m).multiplier h i j
  exact ⟨L,e⟩

theorem davies_scalar (b c u l : ℝ) (hc : 0 ≤ c) (hb : |b| ≤ Real.sqrt c)
    (w : ℝ) (hw : 0 ≤ w) :
    -(l^2 * (w*u^2)) ≤ w*c + u*(2*l*w*b) := by
  have j := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,Real.sq_sqrt hc] at j
  nlinarith only [mul_le_mul_of_nonneg_left j hw,mul_nonneg hw (sq_nonneg (b+l*u))]

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
include m in
theorem davies_energy (a : LipschitzWith 1 φ)
    (e : ∀ v, ∀ᵐ x ∂μ, D.j (T v) x = daviesWeight l φ x * D.j v x)
    {u : F} (c : Continuous f) (r : ⇑(D.j u) =ᵐ[μ] f) :
    -(l^2 * D.mass (T u) u) ≤ D.energy u (T u) := by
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
  rw [← E,D.mass_eq,← integral_const_mul,← integral_neg]
  refine integral_mono_ae (((L2.integrable_inner (𝕜 := ℝ) (D.j (T u)) (D.j u)).const_mul
    (l^2)).neg) I ?_
  filter_upwards [q,y,h.localBilin_self d u',h.localBilin_cs d f φ,j,z,r]
    with x hq hy hs hc hj hz hr
  change -(l^2*(D.j u x * D.j (T u) x)) ≤ _
  rw [hq,hy,hs,hz,hr,show f x * ((ψ ∘ φ) x * f x) = (ψ ∘ φ) x * (f x)^2 by ring]
  have A := hc.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr hj))
  exact davies_scalar _ _ _ _ (h.localGamma_nonneg d _ _) A _ (exp_pos _).le

end
end LiYau.FormData.IsDirichlet
