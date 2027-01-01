/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JumpOperator

/-! # Lower semicontinuity of the killed jump integral -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] {h : D.IsDirichlet}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable {p : ℝ → X → X → ℝ} {K : h.Kernel p}
namespace Kernel
namespace KilledRows
variable (R : KilledRows h K o)
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {w z : Lp ℝ 2 μ}


/-- The integral of squared differences weighted by the killed heat kernel. -/
def jumpIntegral (t : ℝ) (f : X → ℝ) :=
  ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (R.kernel t x y) *
      ENNReal.ofReal ((f x-f y)^2) ∂μ ∂μ

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem jump_congr (e : f =ᵐ[μ.restrict U] g) : R.jumpIntegral t f = R.jumpIntegral t g := by
  apply lintegral_congr_ae
  filter_upwards [e] with x hx
  apply lintegral_congr_ae
  filter_upwards [e] with y hy
  rw [hx,hy]

omit [μ.IsOpenPosMeasure] in
theorem jump_fatou {a : ℕ → X → ℝ} (m : ∀ n, Measurable (a n))
    (l : ∀ᵐ x ∂μ.restrict U, Tendsto (fun n => a n x) atTop (𝓝 (f x))) :
    R.jumpIntegral t f ≤ liminf (fun n => R.jumpIntegral t (a n)) atTop := by
  let g (n : ℕ) (z : X × X) := ENNReal.ofReal (R.kernel t z.1 z.2) *
    ENNReal.ofReal ((a n z.1 - a n z.2)^2)
  have i (n : ℕ) : Measurable (g n) := (R.spatial t).ennreal_ofReal.mul
    ((((m n).comp measurable_fst).sub ((m n).comp measurable_snd)).pow_const 2).ennreal_ofReal
  apply le_trans _ (lintegral_liminf_le (μ := μ.restrict U)
    (fun n => (i n).lintegral_prod_right' (ν := μ.restrict U)))
  apply lintegral_mono_ae
  filter_upwards [l] with x hx
  have slice : Measurable (fun z : X => (x, z)) := measurable_const.prodMk measurable_id
  apply le_trans _ (lintegral_liminf_le (μ := μ.restrict U) (fun n => (i n).comp slice))
  apply lintegral_mono_ae
  filter_upwards [l] with y hy
  have q := (ENNReal.continuous_ofReal.tendsto _).comp
    ((tendsto_const_nhds (x := R.kernel t x y)).mul ((hx.sub hy).pow 2))
  simp only [Function.comp_def, ENNReal.ofReal_mul (R.nonneg _ _ _)] at q
  exact q.liminf_eq.symm.le

end KilledRows
end Kernel
end IsDirichlet
end
end LiYau.FormData
