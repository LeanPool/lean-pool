/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Average
public import LeanPool.LiYau.HilbertUltra
public import LeanPool.LiYau.SemigroupPI2

/-! # Evaluation at the identity obtained from the form by differentiation -/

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
variable [SigmaFinite μ] [μ.IsOpenPosMeasure] [IsIsometricSMul X X]
  {v : Lp ℝ 2 μ} (Z : LeftForm D)
variable [LocallyCompactSpace X] [μ.Regular] (d : h.EnergyDominant)
  (m : h.Intrinsic d) [CompleteSpace X]
open Kernel
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
include Z m hc Dbl

omit Z m hc Dbl [CompleteSpace X] [IsIsometricSMul X X] [μ.IsOpenPosMeasure]
    [μ.IsMulLeftInvariant] [LocallyCompactSpace X] [SigmaFinite μ]
    [SecondCountableTopology X] [Group X] [IsTopologicalGroup X] in
theorem average_pair [ProperSpace X] (x : X) (s : ℝ) (v : Lp ℝ 2 μ) :
    (⨍ y in closedBall x s, v y ∂μ) =
      inner ℝ v (indicatorConstLp 2 measurableSet_closedBall
        (isCompact_closedBall x s).measure_lt_top.ne (μ.real (closedBall x s))⁻¹) := by
  rw [average_eq,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
    ← integral_const_mul,← integral_indicator measurableSet_closedBall,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_closedBall)
    (hμs:=(isCompact_closedBall x s).measure_lt_top.ne) (c:=(μ.real (closedBall x s))⁻¹)]
    with y hy
  rw [hy]
  by_cases l : y ∈ closedBall x s
  · simp only [indicator_of_mem l];simp [Measure.real,RCLike.inner_apply]
  simp only [indicator_of_notMem l]; simp [RCLike.inner_apply]

omit m hc Dbl [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X] [μ.Regular]
    [SigmaFinite μ] [SecondCountableTopology X] in
include h in
theorem average_shift (ht : 0 ≤ t) (x : X) (s : ℝ) (v : Lp ℝ 2 μ) :
    (⨍ y in closedBall 1 s, h.heat t (leftL2 x v) y ∂μ) =
      ⨍ y in closedBall x s, h.heat t v y ∂μ := by
  have e : (x * ·) ⁻¹' closedBall x s = closedBall 1 s := by
    ext y
    have q := dist_mul_left x y 1
    rw [mul_one] at q
    simp only [mem_preimage,mem_closedBall,q]
  have j := (measurePreserving_mul_left μ x).measure_preimage
    (measurableSet_closedBall (x:=x) (ε:=s)).nullMeasurableSet
  rw [e] at j
  rw [← Z.heat (h:=h) x ht,average_eq,average_eq,Measure.real,Measure.real,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,j]
  congr 1
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall,
    ← integral_mul_left_eq_self (μ:=μ) ((closedBall x s).indicator (⇑(h.heat t v))) x]
  apply integral_congr_ae
  filter_upwards [leftL2_rep x (h.heat t v)] with y hy
  have b : x*y ∈ closedBall x s ↔ y ∈ closedBall 1 s := Set.ext_iff.mp e y
  by_cases l : y ∈ closedBall 1 s
  · rw [indicator_of_mem l,indicator_of_mem (b.mpr l),hy]
  rw [indicator_of_notMem l,indicator_of_notMem (mt b.mp l)]

theorem evaluate_small (hr : 0 < r) (j : r ≤ R) :
    ∃ w : Lp ℝ 2 μ, ∀ v, ⇑(h.heat (r^2) v) =ᵐ[μ] fun x => inner ℝ (leftL2 x v) w := by
  let : ProperSpace X := h.intrinsic_proper d m
  let : IsUnifLocDoublingMeasure μ :=
    unifLocDoubling_of_doubling (hr.trans_le j) (zero_le_one.trans hc) Dbl
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  have u : U.toFilter ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  let a (s : ℝ) := h.heat (r^2) (indicatorConstLp 2 measurableSet_closedBall
    (isCompact_closedBall (1:X) s).measure_lt_top.ne (μ.real (closedBall 1 s))⁻¹)
  have e (v : Lp ℝ 2 μ) (s : ℝ) :
      inner ℝ v (a s) = ⨍ y in closedBall 1 s, h.heat (r^2) v y ∂μ := by
    rw [average_pair, h.heat_symm (sq_nonneg _)]
  obtain ⟨w,l⟩ := weak_ultralimit (a:=a) (C:=2*c * √(4 / μ.real (ball 1 (r/(2*c))))) U
    (by
      intro v
      apply Filter.Eventually.filter_mono u
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hr.trans_le j))]
        with s hs hp
      rw [e]
      exact average_bound Z d m hc Dbl hr j hs hp.le v)
  refine ⟨w,fun v => ?_⟩
  have k := (Lp.memLp (h.heat (r^2) v)).locallyIntegrable (by norm_num)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ:=μ) k 1] with x hx
  have A := hx (fun _ : ℝ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [mem_closedBall,dist_self,one_mul]
    exact (show 0 < s from hs).le)
  apply tendsto_nhds_unique_of_eventuallyEq (A.mono_left u) (l (leftL2 x v))
  filter_upwards with s
  rw [e,average_shift Z (sq_nonneg _)]
  rfl

end
end LiYau.FormData.IsDirichlet
