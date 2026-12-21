/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Basic

/-! # Energy dominance for a Dirichlet form given as the closure of a smooth symbol -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {D : FormData μ F} {h : D.IsDirichlet}
open FormData FormData.IsDirichlet
variable {A}

/-- The defining properties of the closure in the manifold-form section:
the tests belong to the domain, give its energy on the core, and are dense
in the form norm. -/
structure IsClosure (A : DiffusionSymbol I X) (h : D.IsDirichlet) : Prop where
  mem : ∀ {g : X → ℝ}, CMDiff ∞ g → HasCompactSupport g → ∃ b, ⇑(D.j b) =ᵐ[μ] g
  energy : ∀ {f g : X → ℝ} {a b : F}, CMDiff ∞ f → HasCompactSupport f →
    CMDiff ∞ g → HasCompactSupport g → ⇑(D.j a) =ᵐ[μ] f → ⇑(D.j b) =ᵐ[μ] g →
      D.energy a b = ∫ x, A.pair f g x ∂μ
  seq : ∀ a : F, ∃ w : ℕ → D.coreSpace, (∀ n, CMDiff ∞ (w n).val) ∧
    Tendsto (fun n => h.coreLift (w n)) atTop (𝓝 a)

namespace IsClosure
variable (p : A.IsClosure h)
include p

omit [FiniteDimensional ℝ E] in
theorem core_integral (u v : D.coreSpace)
    (c : CMDiff ∞ u.val) (d : CMDiff ∞ v.val) :
    (∫ x, v.val x ∂h.coreMeasure u) =
      ∫ x, v.val x * A.pair u.val u.val x ∂μ := by
  have k := u.val.hasCompactSupport
  have l := v.val.hasCompactSupport
  rw [h.coreMeasure_test,
    p.energy c k (c.mul d) k.mul_right (h.coreLift_ae u) (h.coreLift_ae _),
    p.energy (c.mul c) k.mul_right d l (h.coreLift_ae _) (h.coreLift_ae v)]
  simp_rw [A.pair_mul c d]
  have a := (A.pair_continuous c (c.mul d)).integrable_of_hasCompactSupport
    (μ:=μ) (A.pair_support _ k)
  have C := (A.pair_continuous (c.mul c) d).integrable_of_hasCompactSupport
    (μ:=μ) (A.pair_support _ k.mul_right)
  rw [integral_sub a (C.const_mul _),integral_const_mul]
  ring

theorem measure_eq (u : D.coreSpace) (c : CMDiff ∞ u.val) :
    h.coreMeasure u = μ.withDensity
      (fun x => ENNReal.ofReal (A.pair u.val u.val x)) := by
  have i := (A.pair_continuous c c).integrable_of_hasCompactSupport
    (μ:=μ) (A.pair_support _ u.val.hasCompactSupport)
  have := density_finite i
  apply smooth_ext I
  intro g d l
  obtain ⟨b,e⟩ := p.mem d l
  let v : D.coreSpace := ⟨⟨⟨g,d.continuous⟩,l⟩,b,e⟩
  change (∫ x, v.val x ∂h.coreMeasure u) = _
  rw [core_integral p u v c d,integral_withDensity_eq_integral_toReal_smul₀
    i.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (A.pair_nonneg _ _),smul_eq_mul,mul_comm]
  rfl


theorem dominant : h.EnergyDominant := by
  intro u
  apply Measure.AbsolutelyContinuous.mk
  intro B _ j
  obtain ⟨w,m,t⟩ := p.seq (h.coreLift u)
  have z : (h.coreMeasure u).real B ≤ 0 := by
    have r := ((tendsto_const_nhds (x := h.coreLift u)).sub t).norm.pow 2
    have b := r.const_mul 2
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] at b
    apply ge_of_tendsto b
    filter_upwards with n
    have d : h.coreMeasure (w n) B = 0 := by
      rw [p.measure_eq (w n) (m n)]
      exact withDensity_absolutelyContinuous _ _ j
    exact h.coreMeasure_small u (w n) B d
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm z ENNReal.toReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)

end IsClosure
end DiffusionSymbol
end
end LiYau
