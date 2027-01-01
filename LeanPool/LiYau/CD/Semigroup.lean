/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.CD.Positive

/-! # Deriving the semigroup estimate from CD on compact smooth spaces -/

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


open scoped Manifold ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [IsManifold I ∞ X] [μ.IsOpenPosMeasure]

open Curvature
variable [CompactSpace X] {R ρ κ N : ℝ} {B : Calculus I X}
namespace BG


omit [μ.IsOpenPosMeasure] [SecondCountableTopology X] [SigmaFinite μ] [LocallyCompactSpace X] in
theorem test_positive (ht : 0 < t) (l : Continuous f) (i : ∀ x, 0 ≤ f x)
    (j : ∫ x, f x ∂μ = 1) (x : X) : 0 < ∫ y, p t x y * f y ∂μ := by
  have c : Continuous (p t x) := (K.spatial _ ht).comp (continuous_const.prodMk continuous_id)
  have a := (c.mul l).integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg
    (fun y => mul_nonneg (K.pos _ ht x y).le (i y)) a).mpr
  have w := (integral_pos_iff_support_of_nonneg i (l.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).mp (show 0 < ∫ x, f x ∂μ by rw [j];norm_num)
  exact w.trans_le (measure_mono (fun y hy => mul_ne_zero (K.pos _ ht x y).ne' hy))

omit K in
/-- Smoothness and evolution identities for heat applied to smooth data. -/
def SmoothEvolution (B : Calculus I X) (p : ℝ → X → X → ℝ) (μ : Measure X) : Prop :=
  ∀ f : X → ℝ, CMDiff ∞ f →
    let u := fun s x => ∫ y, p s x y * f y ∂μ
    Smooth I (Ioi 0) u ∧ ∀ t > 0, timeD u t = B.L (u t)

omit [FiniteDimensional ℝ E] [μ.IsOpenPosMeasure] in
theorem of_CD (w : SmoothEvolution B p μ)
    (q : ∀ f : X → ℝ, CMDiff ∞ f → h.localGamma d f =ᵐ[μ] B.G f f)
    (j : B.Commutes) (cd : B.CD R ρ κ N) (n : 0 < N) (y : 0 < ρ) :
    Semigroup h d I p (1 + 3*κ/(2*ρ)) N (max 0 R) := by
  intro t ht _ f l k i m
  let u := fun s x => ∫ z, p s x z * f z ∂μ
  have z : ∀ t > 0, ∀ x, 0 < u t x := fun t ht => test_positive h K ht l.continuous i m
  obtain ⟨a,e⟩ := w f l
  have b := Calculus.horizontal_bound a z e j
    (Calculus.lower_curvature cd (le_max_right 0 R)) n y ht
  have g : CMDiff ∞ (log ∘ u t) := (Calculus.log_heat a z e).1.slice (show t ∈ Ioi 0 from ht)
  have v : MemLp f 2 μ := l.continuous.memLp_of_hasCompactSupport k
  have r : ⇑(D.j (h.heatLift (v.toLp _) t)) =ᵐ[μ] u t := by
    rw [h.j_heatLift _ ht]
    exact (K.heat_version ht _).trans (Eventually.of_forall fun x =>
      (K.pair_eq ht x v.coeFn_toLp).symm)
  filter_upwards [q _ g,h.localGamma_log d (.of_global r) (a.slice ht).continuous (z t ht)]
    with x hx hy
  rw [hy]
  change (u t x)^2 * h.localGamma d (log ∘ u t) x ≤ _
  rw [hx]
  refine (mul_le_mul_of_nonneg_left (b x) (sq_nonneg (u t x))).trans_eq ?_
  have alg (a b c d : ℝ) (h : 0 < a) : a^2 * (b*(c/a)+d) = b*a*c + d*a^2 := by
    field_simp
  exact alg _ _ _ _ (z t ht x)

end BG
end Kernel
end
end LiYau.FormData.IsDirichlet
