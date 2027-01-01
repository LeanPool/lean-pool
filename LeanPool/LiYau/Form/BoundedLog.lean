/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UniformII

/-! # Recovering the gradient of a bounded positive local function from its logarithm -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}

variable {U : Set X} {f : X → ℝ}

theorem bounded_log (i : IsOpen U) (l : D.LocalDomain U f) (p : 0 < M)
    (b : ∀ x ∈ U, f x ∈ Icc M (3 * M)) :
    ∀ᵐ x ∂μ.restrict U, √(h.localGamma d f x) ≤ 3*M*√(h.localGamma d (log ∘ f) x) := by
  let k : NNReal := ⟨M⁻¹,by positivity⟩
  have t : LipschitzOnWith k log (Icc M (3*M)) := by
    apply (convex_Icc M (3*M)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun z (hz : z ∈ Icc M (3*M)) => (hasDerivAt_log (p.trans_le hz.1).ne').hasDerivWithinAt)
    intro z hz
    change |z⁻¹| ≤ M⁻¹
    rw [abs_of_pos (inv_pos.mpr (p.trans_le hz.1))]
    exact (inv_le_inv₀ (p.trans_le hz.1) p).mpr hz.1
  have g : D.LocalDomain U (log ∘ f) :=
    (h.localGamma_lipschitz d i l (M:=3*M) (fun x hx =>
      (abs_of_pos (p.trans_le (b x hx).1)).trans_le (b x hx).2) t
      (show 0 < M⁻¹ by positivity) b).1
  let n : NNReal := ⟨3*M,by positivity⟩
  have u : LipschitzOnWith n exp (Icc (log M) (log (3*M))) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_exp z).hasDerivWithinAt)
    intro z hz
    change |exp z| ≤ 3*M
    rw [abs_of_pos (exp_pos z)]
    exact (exp_le_exp.mpr hz.2).trans_eq (exp_log (by positivity))
  have a : MapsTo (log ∘ f) U (Icc (log M) (log (3*M))) := fun x hx =>
    ⟨log_le_log p (b x hx).1,log_le_log (p.trans_le (b x hx).1) (b x hx).2⟩
  have e : ∀ᵐ x ∂μ, x ∈ U → (exp ∘ (log ∘ f)) x = f x + 0 :=
    Eventually.of_forall fun x hx => by simp [exp_log (p.trans_le (b x hx).1)]
  have q := (h.localGamma_lipschitz d i g (M:=|log M| + |log (3*M)|) (by
    intro x hx
    rw [abs_le]
    constructor <;> linarith [(a hx).1,(a hx).2,neg_le_abs (log M),le_abs_self (log (3*M)),
      abs_nonneg (log M),abs_nonneg (log (3*M))]) u (show 0 < 3*M by positivity) a).2
  filter_upwards [q,h.localGamma_local d i e] with x hx hy
  rw [← hy]
  refine (sqrt_le_sqrt hx).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _),sqrt_sq n.coe_nonneg]
  rfl

end
end LiYau.FormData.IsDirichlet
