/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Sobolev
public import LeanPool.LiYau.Vector.Gamma
public import LeanPool.LiYau.Vector.SumAccess

/-! # The real Gaussian Dirichlet form and its full Sobolev graph -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped Manifold ContDiff
namespace LiYau.OU
noncomputable section
open VectorForm

/-- The constant unit field generating the diffusion on the real Gaussian space. -/
def V : Unit → Field 𝓘(ℝ,ℝ) ℝ := constantFrame (fun _ => 1)

theorem horizontal_eq (f : ℝ → ℝ) : horizontal (V ()) f = deriv f := by
  ext x
  rw [horizontal,mvfderiv_eq_fderiv]
  rfl

theorem adjoint : Adjoint γ (V ()) id := by
  refine ⟨continuous_id,fun f c k => ?_⟩
  have C : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp c
  let w := gaussianPDFReal 0 1
  have H (x : ℝ) : HasDerivAt w (-(x*w x)) x := by
    unfold w gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero]
    convert ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.const_mul (√(2*π))⁻¹) using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  have b : Continuous w := continuous_iff_continuousAt.mpr fun x => (H x).continuousAt
  have d := C.continuous_deriv (by simp)
  have e : Integrable (w * deriv f) volume :=
    (b.mul d).integrable_of_hasCompactSupport k.deriv.mul_left
  have g : Integrable ((fun x => -(x*w x))*f) volume :=
    ((continuous_id.mul b).neg.mul C.continuous).integrable_of_hasCompactSupport k.mul_left
  have l : Integrable (w * f) volume :=
    (b.mul C.continuous).integrable_of_hasCompactSupport k.mul_left
  have L := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => H x)
    (fun x _ => (C.differentiable (by simp) x).hasDerivAt) e g l
  unfold γ
  rw [horizontal_eq,integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul,id_eq]
  rw [L,← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp [w];ring)

theorem adjoints : HasAdjoints γ V := fun _ => ⟨id,adjoint⟩

/-- The form domain of the Ornstein–Uhlenbeck diffusion. -/
abbrev Domain := Space γ V
/-- The horizontal Dirichlet form for the real Gaussian measure. -/
abbrev D := form γ V
theorem dir : D.IsDirichlet := dirichlet γ V adjoints

/-- The weak derivative of an Ornstein–Uhlenbeck form-domain element. -/
def grad (u : Domain) := read γ V (some ()) u

theorem energy_density (u : Domain) :
    ∀ᵐ x ∂γ, dir.formGamma (dominant adjoints) u x = (grad u x)^2 := by
  simpa [grad] using VectorForm.gamma adjoints u

theorem graph_limit {u : ℕ → Lp ℝ 2 γ} {f : Lp ℝ 2 γ} {w : ℕ → ℝ → ℝ}
    (b : ∀ n, ⇑(u n) =ᵐ[γ] w n) (l : Tendsto u atTop (𝓝 f)) :
    Approx w f := by
  refine ⟨Lp.memLp _,fun n => (Lp.memLp _).ae_eq (b n),?_⟩
  have T := (l.sub (tendsto_const_nhds (x:=f))).norm.pow 2
  simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at T
  apply T.congr'
  filter_upwards with n
  exact (FormData.sq_L2 (u n - f) ((Lp.coeFn_sub _ _).trans ((b n).sub (ae_eq_refl f)))).2.symm

theorem sobolev (f : Domain) : Sobolev (D.j f) (grad f) := by
  obtain ⟨u,h,t⟩ := seq f
  choose w c k r using h
  refine ⟨w,fun n => (contMDiff_iff_contDiff.mp (c n)).of_le (by simp),k,?_,?_⟩
  · exact graph_limit (fun n => r n none) ((read γ V none).continuous.continuousAt.tendsto.comp t)
  · apply graph_limit (u:=fun n => read γ V (some ()) (u n))
    · intro n
      rw [← horizontal_eq]
      exact r n (some ())
    exact (read γ V (some ())).continuous.continuousAt.tendsto.comp t
end
end LiYau.OU
