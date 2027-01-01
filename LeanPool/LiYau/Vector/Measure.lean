/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ClosedForm
public import LeanPool.LiYau.Vector.Test
public import LeanPool.LiYau.Form.MeasureQuad

/-! # Energy measures of smooth functions for the closed vector field form -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] (D : HasAdjoints μ V)
local notation "hV" => dirichlet μ V D


theorem core_integral (u v : (form μ V).coreSpace)
    (c : CMDiff ∞ u.val) (d : CMDiff ∞ v.val) :
    (∫ x, v.val x ∂(hV).coreMeasure u) =
      ∫ x, v.val x * horizontalPair V u.val u.val x ∂μ := by
  have k := u.val.hasCompactSupport
  have l := v.val.hasCompactSupport
  rw [(hV).coreMeasure_test,
    smooth_energy D c k (c.mul d) k.mul_right ((hV).coreLift_ae u) ((hV).coreLift_ae _),
    smooth_energy D (c.mul c) k.mul_right d l ((hV).coreLift_ae _) ((hV).coreLift_ae v)]
  simp_rw [horizontalPair_test V c d]
  have A := (horizontalPair_continuous V c (c.mul d)).integrable_of_hasCompactSupport
    (μ:=μ) (horizontalPair_support V _ k)
  have C := (horizontalPair_continuous V (c.mul c) d).integrable_of_hasCompactSupport
    (μ:=μ) (horizontalPair_support V _ k.mul_right)
  rw [integral_sub A (C.const_mul _),integral_const_mul]
  ring

theorem measure_eq (u : (form μ V).coreSpace) (c : CMDiff ∞ u.val) :
    (hV).coreMeasure u = μ.withDensity
      (fun x => ENNReal.ofReal (horizontalPair V u.val u.val x)) := by
  have i := (horizontalPair_continuous V c c).integrable_of_hasCompactSupport
    (μ:=μ) (horizontalPair_support V _ u.val.hasCompactSupport)
  have := density_finite i
  apply smooth_ext I
  intro g d l
  obtain ⟨b,e⟩ := smooth_mem μ V d l
  let v : (form μ V).coreSpace := ⟨⟨⟨g,d.continuous⟩,l⟩,b,e none⟩
  change (∫ x, v.val x ∂(hV).coreMeasure u) = _
  rw [core_integral D u v c d,integral_withDensity_eq_integral_toReal_smul₀
    i.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (horizontalPair_nonneg _ _ _),smul_eq_mul,mul_comm]
  rfl

theorem dominant : (hV).EnergyDominant := by
  intro u
  let h := hV
  apply Measure.AbsolutelyContinuous.mk
  intro S _ j
  obtain ⟨w,m,t⟩ := seq (h.coreLift u)
  have z : (h.coreMeasure u).real S ≤ 0 := by
    have r := ((tendsto_const_nhds (x := h.coreLift u)).sub t).norm.pow 2
    have b := r.const_mul 2
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] at b
    apply ge_of_tendsto b
    filter_upwards with n
    obtain ⟨f,l,k,r⟩ := m n
    let v : (form μ V).coreSpace := ⟨⟨⟨f,l.continuous⟩,k⟩,w n,r none⟩
    have e : h.coreLift v = w n := h.rep_unique (h.coreLift_ae v) (r none)
    have p : h.coreMeasure v S = 0 := by
      rw [measure_eq D v l]
      exact withDensity_absolutelyContinuous _ _ j
    rw [← e]
    exact h.coreMeasure_small u v S p
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm z ENNReal.toReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)
end VectorForm
end
end LiYau
