/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.DaviesWeight

/-! # Monotonicity of the weighted heat norm -/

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

variable {φ : X → ℝ} {M l : ℝ} {T : F →L[ℝ] F} (v : Lp ℝ 2 μ)
  (e : ∀ a, ∀ᵐ x ∂μ, D.j (T a) x = daviesWeight l φ x * D.j a x)

/-- The weighted mass of the form-domain heat evolution at time r. -/
def heatWeight (h : D.IsDirichlet) (T : F →L[ℝ] F) (v : Lp ℝ 2 μ) (r : ℝ) :=
  D.mass (T (h.heatLift v r)) (h.heatLift v r)

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
include e in
theorem heatWeight_deriv (ht : 0 < t) :
    HasDerivAt (h.heatWeight T v)
      (-2*D.energy (h.heatLift v t) (T (h.heatLift v t))) t := by
  have a := ((h.heatLift_smooth v).differentiableOn (by simp) t ht).differentiableAt
    (Ioi_mem_nhds ht)
  have i := (D.j.comp T).hasFDerivAt.comp_hasDerivAt t a.hasDerivAt
  have j := D.j.hasFDerivAt.comp_hasDerivAt t a.hasDerivAt
  apply (i.inner ℝ j).congr_deriv
  change D.mass (T (h.heatLift v t)) (deriv (h.heatLift v) t) +
    D.mass (T (deriv (h.heatLift v) t)) (h.heatLift v t) = _
  rw [multiplier_symm T e (deriv (h.heatLift v) t)]
  linarith [h.heatLift_slice v ht (T (h.heatLift v t))]

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
include m e in
theorem heatWeight_antitone (a : LipschitzWith 1 φ) :
    AntitoneOn (fun r => exp (-(2*l^2)*r) * h.heatWeight T v r) (Ioi 0) := by
  let G := fun r => exp (-(2*l^2)*r) * h.heatWeight T v r
  have R (r : ℝ) (hr : 0 < r) := (((hasDerivAt_id' r).const_mul (-(2*l^2))).exp).fun_mul
    (h.heatWeight_deriv v e hr)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun r hr => (R r hr).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun r hr => (R r hr).differentiableAt.differentiableWithinAt
  intro r hr
  rw [interior_Ioi] at hr
  change deriv G r ≤ 0
  rw [(R r hr).deriv]
  have j : -(l^2 * h.heatWeight T v r) ≤ D.energy (h.heatLift v r) (T (h.heatLift v r)) := by
    obtain ⟨u,t⟩ := h.coreLift_seq (h.heatLift v r)
    have A : Continuous (fun w => -(l^2 * inner ℝ (D.j (T w)) (D.j w))) :=
      (continuous_const.mul ((D.j.continuous.comp T.continuous).inner D.j.continuous)).neg
    have B : Continuous (fun w => D.energy w (T w)) :=
      D.energy.continuous.clm_apply T.continuous
    exact (isClosed_le A B).mem_of_tendsto t (Eventually.of_forall fun n =>
      h.davies_energy d m a e (u n).val.continuous (h.coreLift_ae (u n)))
  nlinarith only [mul_le_mul_of_nonneg_left j (exp_pos (-(2*l^2)*r)).le]

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
include e in
theorem heatWeight_integral (ht : 0 < t) :
    Integrable (fun x => daviesWeight l φ x * (h.heat t v x)^2) μ ∧
    h.heatWeight T v t = ∫ x, daviesWeight l φ x * (h.heat t v x)^2 ∂μ := by
  let u := h.heatLift v t
  have q : (fun x => inner ℝ (D.j (T u) x) (D.j u x)) =ᵐ[μ]
      fun x => daviesWeight l φ x * (h.heat t v x)^2 := by
    filter_upwards [e u] with x hx
    change D.j u x * D.j (T u) x = _
    rw [hx,show D.j u = _ from h.j_heatLift v ht]
    ring
  exact ⟨(L2.integrable_inner (D.j (T u)) (D.j u)).congr q,
    (L2.inner_def _ _).trans (integral_congr_ae q)⟩

end
end LiYau.FormData.IsDirichlet
