/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Distortion
public import LeanPool.LiYau.Group.Nash

/-! # Absorbing the modular factor in the weighted energy estimate -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L
variable {w : Lp ℝ 2 μ} {U : Set X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
include m
variable [IsIsometricSMul X X] (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
include hc Dbl
open ShortTimeKernel

omit K L m hc Dbl in
theorem distortion_young {v u a : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (ha : 0 ≤ a) (hc : 1 ≤ c) :
    exp (4*log c*a) * √u ≤ v * (exp (2*(growthRate (c^2)*a))*u) +
      exp (-(growthRate c*a))/v := by
  have k : exp (4*log c*a) = exp (growthRate (c^2)*a) * exp (-(growthRate c*a)) := by
    unfold growthRate
    rw [← exp_add,log_pow]
    congr 1
    push_cast
    ring
  rw [k,two_mul,exp_add,mul_right_comm (exp (growthRate (c^2)*a))]
  let x := exp (growthRate (c^2)*a) * √u
  let y := exp (-(growthRate c*a))
  have l : y ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (zero_le_one.trans (growthRate_one hc)) ha))
  have e : exp (growthRate (c^2)*a) * exp (growthRate (c^2)*a)*u = x^2 := by
    unfold x
    rw [mul_pow,sq_sqrt hu,← sq]
  rw [e]
  change x*y ≤ v*x^2 + y/v
  rw [← sub_le_iff_le_add',le_div_iff₀ hv]
  nlinarith [sq_nonneg (v*x-y),mul_nonneg (exp_pos (-(growthRate c*a))).le
    (sub_nonneg.mpr l),show 0 ≤ v*x*y by unfold x y;positivity]

/-- The combined volume-growth and gradient cost in the weighted L¹ estimate. -/
def modularCost (hc : 1 ≤ c) :=
  growthCost c * (gradRowCost (one_le_pow₀ hc (n:=2)) + radialCost c)

omit K L Dbl m in
theorem modularCost_pos : 0 < modularCost hc := by
  have := gradRowCost_pos (one_le_pow₀ hc (n:=2))
  have := radialCost_nonneg c
  unfold modularCost growthCost
  positivity

theorem group_row_inv (hr : 0 < r) (j : r ≤ R) :
    Integrable (fun x => √(h.localGamma d (p (r^2) 1) x⁻¹)) μ ∧
    (∫ x, √(h.localGamma d (p (r^2) 1) x⁻¹) ∂μ) ≤ modularCost hc / r := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  have b := one_le_pow₀ hc (n:=2)
  have D' := Dbl.mono (show c ≤ c^2 by nlinarith)
  obtain ⟨i,u⟩ := K.gradient_weight h d m b D' (K.group_local_nash d L m b D') hr j 1
  obtain ⟨k,q⟩ := G.radial_integral hc Dbl hr j 1
  let V := (μ (ball 1 r)).toReal
  have v : 0 < V := G.V_pos 1 hr
  let W := fun x => exp (2*(growthRate (c^2)/r)*dist x 1) * h.localGamma d (p (r^2) 1) x
  let f := fun x : X => exp (-(growthRate c*(dist 1 x/r)))
  have k' : Integrable f μ := k
  have B := (i.const_mul (r*V)).add (k'.div_const (r*V))
  let S := fun x => √(h.localGamma d (p (r^2) 1) x)
  have e (x) : distortion c r x * S x ≤ r*V*W x + f x/(r*V) := by
    unfold W f S distortion
    rw [dist_comm 1 x,show 2*(growthRate (c^2)/r)*dist x 1 =
      2*(growthRate (c^2)*(dist x 1/r)) by ring]
    exact distortion_young (h.localGamma_nonneg d _ _) (by positivity) (by positivity) hc
  have g : Measurable S := (h.localGamma_measurable d _).sqrt
  have I : Integrable (fun x => distortion c r x * S x) μ := by
    apply B.mono' (Measurable.aestronglyMeasurable (by unfold distortion;fun_prop))
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ distortion c r x * S x
      by unfold distortion S; positivity)]
    exact e x
  obtain ⟨a,z⟩ := inversion_integral hc Dbl hr j (h.intrinsic_ball_finite d m _ _)
    (measure_ball_pos μ _ hr) g (fun _ => sqrt_nonneg _) I
  have m' : 0 ≤ growthCost c := by unfold growthCost;positivity
  refine ⟨a,z.trans ((mul_le_mul_of_nonneg_left (integral_mono I B e) m').trans ?_)⟩
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul _) (k'.div_const _),integral_const_mul,integral_div]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left u (mul_pos hr v).le)
    (div_le_div_of_nonneg_right q (mul_pos hr v).le)) m').trans_eq ?_
  change growthCost c * (r*V*(gradRowCost b/(r^2*V)) + radialCost c*V/(r*V)) = _
  unfold modularCost
  field_simp

end Kernel
end
end LiYau.FormData.IsDirichlet
