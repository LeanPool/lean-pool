/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Lift
public import LeanPool.LiYau.Vector.Generator

/-! # The OU generator on smooth functions with square-integrable derivatives -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped Manifold ContDiff
namespace LiYau.OU
noncomputable section
open VectorForm

/-- The one-dimensional Ornstein–Uhlenbeck operator with unit drift. -/
def generator (f : ℝ → ℝ) (x : ℝ) := deriv (deriv f) x - x * deriv f x

theorem operator {f : ℝ → ℝ} (c : ContDiff ℝ ∞ f) (m : MemLp f 2 γ)
    (b : MemLp (deriv f) 2 γ) (d : MemLp (deriv (deriv f)) 2 γ)
    {u w : H} (e : ⇑u =ᵐ[γ] f) (p : ⇑w =ᵐ[γ] generator f) : D.HasOperator u (-w) := by
  obtain ⟨U,E,F⟩ := lift c m b
  obtain ⟨Y,G,R⟩ := lift (contDiff_infty_iff_deriv.mp c).2 b d
  refine ⟨U,Lp.ext (E.trans e.symm),fun z => ?_⟩
  obtain ⟨a,h,l⟩ := seq z
  apply tendsto_nhds_unique_of_eventuallyEq (((D.energy U).continuous.tendsto z).comp l)
    (tendsto_const_nhds.inner (𝕜:=ℝ) (D.j.continuous.continuousAt.tendsto.comp l))
  filter_upwards with n
  obtain ⟨φ,j,k,S⟩ := h n
  have P : ⇑(D.j (a n)) =ᵐ[γ] φ := S none
  have Q : ⇑(grad (a n)) =ᵐ[γ] deriv φ := by rw [← horizontal_eq];exact S (some ())
  have T := distribution Y () j k adjoint
  rw [horizontal_eq] at T
  have M : MemLp φ 2 γ := j.continuous.memLp_of_hasCompactSupport k
  have I : Integrable (fun x => φ x * grad Y x) γ := M.integrable_mul (Lp.memLp _)
  have weightedTest : MemLp (fun x => x * φ x) 2 γ :=
    (continuous_id.mul j.continuous).memLp_of_hasCompactSupport k.mul_left
  have J : Integrable (fun x => x * φ x * D.j Y x) γ :=
    weightedTest.integrable_mul (Lp.memLp _)
  change D.energy U (a n) = inner ℝ (-w) (D.j (a n))
  rw [inner_neg_left,pairing P]
  have L : (∫ x, φ x * w x ∂γ) = (∫ x, φ x * grad Y x ∂γ) - ∫ x, x * φ x * D.j Y x ∂γ := by
    rw [← integral_sub I J]
    apply integral_congr_ae
    filter_upwards [p,R,G] with x hx hy hz
    rw [hx,hy,hz,generator]
    ring
  rw [L]
  have B : D.energy U (a n) = ∫ x, deriv φ x * D.j Y x ∂γ := by
    have X : grad U = D.j Y := Lp.ext (F.trans G.symm)
    have A : D.energy U (a n) = inner ℝ (grad U) (grad (a n)) := by
      simp [D,energy,grad]
    rw [A,X,pairing Q]
  rw [B]
  change (∫ x, φ x * grad Y x ∂γ) + (∫ x, deriv φ x * D.j Y x ∂γ) =
    ∫ x, x * φ x * D.j Y x ∂γ at T
  linarith
end
end LiYau.OU
