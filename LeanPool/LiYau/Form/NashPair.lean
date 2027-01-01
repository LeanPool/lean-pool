/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashTime
public import LeanPool.LiYau.Nash.Center
public import LeanPool.LiYau.Form.ClassKernel

/-! # A scale-invariant bound on the derivative of bounded heat evolution -/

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

/-- The Nash constant for the paired kernel estimate after including volume growth and radial
decay. -/
def nashPair (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  nashTime hc hC * (1+growthCost c) * radialCost c

omit K m Dbl P in
theorem nashPair_nonneg : 0 ≤ nashPair hc hC := by
  have := nashTime_pos hc hC
  exact mul_nonneg (by unfold growthCost; positivity) (radialCost_nonneg c)

theorem nash_pair_aux (hr : 0 < r) (j : r ≤ R) {v : Lp ℝ 2 μ}
    (hM : 0 ≤ M) (b : ∀ᵐ y ∂μ, |v y| ≤ M) (x : X) :
    |inner ℝ v (K.rowD 1 (r^2+r^2) x)| ≤ nashPair hc hC * M / (r^2+r^2) := by
  let : ProperSpace X := h.intrinsic_proper d m
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  let t := r^2+r^2
  have ht : 0 < t := by unfold t; positivity
  have a := nashTime_pos hc hC
  have g : 0 ≤ growthCost c := by unfold growthCost; positivity
  have hp := G.V_pos x hr
  let B := nashTime hc hC / t * ((1+growthCost c)*(G.V x r)⁻¹) * M
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨i,u⟩ := G.radial_integral hc Dbl hr j x
  rw [L2.inner_def,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i.const_mul B) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left u hB).trans_eq ?_
    change B * (radialCost c * G.V x r) = nashPair hc hC * M / t
    unfold B nashPair
    field_simp
  have e := K.point_version 1 ht x
  rw [K.j_formRow 1 ht] at e
  filter_upwards [e,b] with y ey byv
  rw [Real.inner_apply,Real.norm_eq_abs,abs_mul,ey,mul_comm |v y|]
  have z := (K.nash_time h d m hc Dbl hC P hr j x y)
  rw [mul_assoc] at z
  have q := z.trans (mul_le_mul_of_nonneg_left (G.radial_center hc Dbl hr j x y)
    (div_nonneg a.le ht.le))
  refine (mul_le_mul q byv (abs_nonneg _) ((abs_nonneg _).trans q)).trans_eq ?_
  unfold B
  ring

theorem nash_pair (hR : 0 < R) (ht : 0 < t) (j : t ≤ R ^ 2) {v : Lp ℝ 2 μ}
    (hM : 0 ≤ M) (b : ∀ᵐ y ∂μ, |v y| ≤ M) (x : X) :
    |inner ℝ v (K.rowD 1 t x)| ≤ nashPair hc hC * M / t := by
  have a := half_pos ht
  have q := (sqrt_le_sqrt ((half_le_self ht.le).trans j)).trans_eq (sqrt_sq hR.le)
  simpa only [sq_sqrt a.le,add_halves] using
    K.nash_pair_aux h d m hc Dbl hC P (sqrt_pos.mpr a) q hM b x

end Kernel
end
end LiYau.FormData.IsDirichlet
