/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CYAverage

/-! # A direct gradient estimate for bounded elements of the generator domain -/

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
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel
variable {v : Lp ℝ 2 μ} (l : D.HasOperator (D.j a) v)
include l
variable (Y : h.HasCYBound d R C)
include Y

theorem cy_generator (hr : 0 < r) (j : 3 * r ≤ R) (p : 0 ≤ M) (q : 0 < N)
    (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M) (k : ∀ᵐ x ∂μ, |v x| ≤ N) :
    ∀ᵐ x ∂μ, √(h.formGamma d a x) ≤ cyEnd (correctionCost hc hC) C M N r := by
  let : ProperSpace X := h.intrinsic_proper d m
  let : IsUnifLocDoublingMeasure μ := unifLocDoubling_of_doubling
    (show 0 < R by linarith) (zero_le_one.trans hc) Dbl
  let H := correctionCost hc hC
  let L := cyEnd H C M N r
  let s := cyScale r
  have t : Tendsto s atTop (𝓝 0) := by
    unfold s cyScale
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul r
  have e : Tendsto (fun n => s n/8) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using t.div_const 8,Eventually.of_forall fun n => ?_⟩
    exact div_pos (cyScale_bounds hr n).1 (by norm_num : (0:ℝ) < 8)
  have f := (h.gradExcess_integrable d a (cyEnd_nonneg hc hC hr p q)).locallyIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ:=μ) f 1] with x hx
  have b := hx (fun _ => x) _ e (Eventually.of_forall fun n => by
    rw [mem_closedBall,dist_self,one_mul]
    exact (div_pos (cyScale_bounds hr n).1 (by norm_num)).le)
  have z : Tendsto (fun n => H*(s n)^2*N^2*c^4) atTop (𝓝 0) := by
    simpa using (((t.pow 2).const_mul H).mul_const (N^2)).mul_const (c^4)
  have u : h.gradExcess d a L x ≤ 0 := le_of_tendsto_of_tendsto' b z
    (K.cy_average h d m hc Dbl hC P l Y hr j x p q i k)
  have g : max (√(h.formGamma d a x) - L) 0 ≤ 0 := by
    apply le_of_sq_le_sq _ le_rfl
    norm_num only [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact u
  exact sub_nonpos.mp ((le_max_left _ _).trans g)

end Kernel
end
end LiYau.FormData.IsDirichlet
