/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashIterate

/-! # Concentrating a ball indicator at one endpoint of the kernel -/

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
  {l : ℝ} {φ : X → ℝ} {v : Lp ℝ 2 μ}
namespace Kernel
variable (K : h.Kernel p)
include K m

omit m [CompleteSpace X] [LocallyCompactSpace X] [μ.Regular] [SecondCountableTopology X] in
theorem row_average_limit (ht : 0 < t) (o x : X) {s : ℕ → ℝ}
    (i : ∀ n, 0 < s n) (k : ∀ n, μ (ball o (s n)) < ⊤)
    (j : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => (∫ y in ball o (s n), p t y x ∂μ) / (μ (ball o (s n))).toReal)
      atTop (𝓝 (p t o x)) := by
  have H : Continuous (fun y => p t y x) :=
    (K.spatial _ ht).comp (continuous_id.prodMk continuous_const)
  have f : Integrable (fun y => p t y x) μ :=
    (K.integrable ht x).congr (Eventually.of_forall fun y => K.symm _ ht x y)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,pδ,q⟩ := Metric.continuousAt_iff.mp (H.continuousAt (x:=o)) (ε/2) (by positivity)
  filter_upwards [j.eventually (gt_mem_nhds pδ)] with n hn
  let : IsFiniteMeasure (μ.restrict (ball o (s n))) := isFiniteMeasure_restrict.mpr (k n).ne
  have v := ENNReal.toReal_pos (measure_ball_pos μ o (i n)).ne' (k n).ne
  have Z (y : X) (hy : y ∈ ball o (s n)) : |p t y x - p t o x| ≤ ε/2 :=
    (Real.dist_eq _ _).symm.le.trans (q ((mem_ball.mp hy).trans hn)).le
  have u := setIntegral_mono_on (μ:=μ) (g:=fun _ => p t o x + ε/2) f.integrableOn
    (integrable_const _) (measurableSet_ball (x:=o) (ε:=s n))
    (fun y hy => by linarith [(abs_le.mp (Z y hy)).2])
  have l := setIntegral_mono_on (μ:=μ) (f:=fun _ => p t o x - ε/2)
    (integrable_const _) f.integrableOn (measurableSet_ball (x:=o) (ε:=s n))
    (fun y hy => by linarith [(abs_le.mp (Z y hy)).1])
  rw [setIntegral_const,smul_eq_mul,Measure.real,mul_comm,← div_le_iff₀ v] at u
  rw [setIntegral_const,smul_eq_mul,Measure.real,mul_comm,← le_div_iff₀ v] at l
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem ballInput_limit (ht : 0 < t) (o : X) {s : ℕ → ℝ}
    (i : ∀ n, 0 < s n) (j : Tendsto s atTop (𝓝 0))
    :
    ∀ᵐ x ∂μ, Tendsto (fun n => h.heat t (ballInput h d m o (s n)) x /
      (μ (ball o (s n))).toReal) atTop (𝓝 (p t o x)) := by
  have k (n : ℕ) := h.intrinsic_ball_finite d m o (s n)
  filter_upwards [ae_all_iff.mpr (fun n => K.heat_indicator h measurableSet_ball (k n) ht)]
    with x hx
  exact (K.row_average_limit h ht o x i k j).congr fun n => by rw [← hx n]; rfl

end Kernel
end
end LiYau.FormData.IsDirichlet
