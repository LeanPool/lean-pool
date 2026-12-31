/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.DaviesKernel
public import LeanPool.LiYau.GaussianUpper
public import LeanPool.LiYau.DeltaLower

/-! # Averaged bounds from exponential weights on the form heat flow -/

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

namespace Kernel
open Real

omit [CompleteSpace X] in
include K m in
theorem dg_short (E A : Set X) (a : MeasurableSet E) (i : MeasurableSet A)
    (b : μ E < ⊤) (j : μ A < ⊤) (s : ℝ) (hs : 0 < s) (R : ℝ) (r : 0 ≤ R)
    (sep : ∀ z ∈ E, ∀ w ∈ A, R ≤ dist z w)
    (c : ℝ) (l : ∀ w ∈ A, c ≤ ∫ z in E, p s z w ∂μ) :
    c * (μ A).toReal ≤ sqrt ((μ E).toReal * (μ A).toReal) * exp (-R^2 / (4*s)) := by
  rcases le_total c 0 with k|k
  · exact (mul_nonpos_of_nonpos_of_nonneg k (by positivity)).trans (by positivity)
  let v := indicatorConstLp 2 a b.ne (1:ℝ)
  have e : ⇑v =ᵐ[μ] E.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have g : ∀ᵐ x ∂μ, x ∉ E → v x = 0 := by
    filter_upwards [e] with x hx h'
    simp [hx,h']
  have q : ‖v‖^2 = (μ E).toReal := by
    rw [← (sq_L2 v e).2,← show (∫ x, E.indicator (1:X → ℝ) x ∂μ) =
      (μ E).toReal from integral_indicator_one a]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ E <;> simp [hx]
  have z := h.davies_L2 d m g i r (fun x hx y hy => dist_comm y x ▸ sep y hy x hx) hs
  rw [q] at z
  have w : (∫ _ in A, c^2 ∂μ) ≤ ∫ x in A, (h.heat s v x)^2 ∂μ := by
    apply integral_mono_ae (integrableOn_const j.ne)
      (sq_L2 (h.heat s v) EventuallyEq.rfl).1.integrableOn
    filter_upwards [ae_restrict_of_ae (K.heat_indicator h a b hs),ae_restrict_mem i] with x hx hi
    exact pow_le_pow_left₀ k ((l x hi).trans_eq hx.symm) _
  rw [setIntegral_const,smul_eq_mul,Measure.real] at w
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← Real.exp_natCast_mul,
    show (↑(2:ℕ):ℝ) * (-R^2/(4*s)) = -R^2/(2*s) by push_cast; ring]
  convert mul_le_mul_of_nonneg_right (w.trans z) (μ A).toReal_nonneg using 1 <;> ring

omit [CompleteSpace X] in
include K m in
theorem dg_avg (E A : Set X) (a : MeasurableSet E) (i : MeasurableSet A)
    (b : μ E < ⊤) (j : μ A < ⊤) (s : ℝ) (hs : 0 < s) (R : ℝ) (r : 0 ≤ R)
    (sep : ∀ z ∈ E, ∀ w ∈ A, R ≤ dist z w)
    (c : ℝ) (l : ∀ z ∈ E, ∀ w ∈ A, c ≤ p s z w) :
    c * (μ E).toReal * (μ A).toReal ≤ sqrt ((μ E).toReal * (μ A).toReal) * exp (-R^2 / (4*s)) := by
  apply K.dg_short h d m E A a i b j s hs R r sep
  intro w hw
  have eq : (fun z => p s z w) = p s w := funext fun z => K.symm s hs z w
  rw [eq, mul_comm c,← smul_eq_mul,← Measure.real,← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const b.ne) (K.integrable hs w).integrableOn a
    (fun z hz => (l z hz w hw).trans_eq (K.symm s hs z w))

/-- The form heat kernel equipped with the intrinsic-distance Gaussian-kernel interface. -/
def intrinsicGaussian (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d) :
    GaussianKernel X where
  toGradientKernel := K.intrinsicGradient h d m
  davies_gaffney := (K.intrinsicHeat_kernel h d m).dg_avg h d m

/-- The short-time kernel interface obtained from an energy-dominant intrinsic form. -/
def intrinsicShort (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d) :
    ShortTimeKernel X where
  toHeatKernelSpace := K.intrinsicHeat h d m
  davies_gaffney_avg := (K.intrinsicHeat_kernel h d m).dg_short h d m
  inner_tendsto _ := (K.intrinsicHeat_kernel h d m).inner_tendsto h

end Kernel
end
end LiYau.FormData.IsDirichlet
