/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.BG.Split

/-! # Passing the differential estimate to a point source in the form norm -/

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

variable {a : F} {C : ℝ}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric


namespace Kernel
variable {v : Lp ℝ 2 μ} {r α β : ℝ} {o : X}
include K



theorem density_limit (ht : 0 < t) {u : ℕ → Lp ℝ 2 μ} {g : ℕ → X → ℝ}
    (i : ∀ n, ⇑(u n) =ᵐ[μ] g n)
    (l : Tendsto (fun n => h.heat t (u n)) atTop (𝓝 (K.row t o)))
    (e : ∀ n, DensityEstimate h d p (t + t) α β (g n)) :
    ∀ᵐ x ∂μ, h.localGamma d (fun y => log (p (t+t) o y)) x ≤
      α * (deriv (fun s => p s o x) (t+t) / p (t+t) o x) + β := by
  let a := h.heatLift (K.row t o) t
  have b : ⇑(D.j a) =ᵐ[μ] p (t+t) o := by
    unfold a
    rw [h.j_heatLift _ ht,K.heat_row ht ht]
    exact K.row_ae (add_pos ht ht) o
  have j := (((h.formSlope_lipschitz d).continuous.comp
    (h.heatLift_continuous ht)).tendsto _).comp l
  obtain ⟨k,hk,y⟩ := (tendstoInMeasure_of_tendsto_Lp j).exists_seq_tendsto_ae
  have w := add_pos ht ht
  have c : Continuous (p (t+t) o) := (K.spatial _ w).comp (continuous_const.prodMk continuous_id)
  filter_upwards [y,ae_all_iff.mpr (fun n => K.estimate_split h d ht (i n) (e n)),
    h.localGamma_global d b,h.localGamma_log d (.of_global b) c (K.pos _ w o)]
    with x hx m q z
  have f := l.comp hk.tendsto_atTop
  have g₁ := f.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=K.row t x))
  have g₂ := f.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=K.rowD 1 t x))
  have u₁ := le_of_tendsto_of_tendsto (hx.pow 2)
    (((g₁.const_mul α).mul g₂).add ((g₁.pow 2).const_mul β))
    (Eventually.of_forall fun n => m (k n))
  have v : inner ℝ (K.row t o) (K.rowD 1 t x) = deriv (fun s => p s o x) (t+t) := by
    rw [real_inner_comm,← iteratedDeriv_one,K.point_symm 1 w,
      K.point_formula 1 ht (lt_add_of_pos_right _ ht),add_sub_cancel_right]
  change h.formGamma d a x ≤ _ at u₁
  rw [← q,z,K.row_inner ht ht,v] at u₁
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (K.pos _ w o x))
  have alg (a b : ℝ) (j : 0 < a) :
      α * a * b + β * a^2 = a^2 * (α * (b/a) + β) := by field_simp
  exact u₁.trans_eq (alg _ _ (K.pos _ w o x))

end Kernel
end
end LiYau.FormData.IsDirichlet
