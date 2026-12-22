/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import LeanPool.LiYau.Form.Dirichlet

/-! # The Neumann energy form on [0,1]

Use the closed graph of the distributional derivative. Tests vanishing at both ends
leave both endpoint values free. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

noncomputable section

/-- The closed unit interval as a subtype of the real line. -/
abbrev X := ↥unitInterval
/-- The real L² space of the unit interval with its induced measure. -/
abbrev H := ↥(Lp ℝ 2 (volume : Measure X))
/-- Function and derivative coordinates with the L² product norm. -/
abbrev Pair := WithLp 2 (H × H)
/-- The continuous linear inclusion of continuous interval functions into L². -/
abbrev embed : C(X, ℝ) →L[ℝ] H := ContinuousMap.toLp (E := ℝ) 2 (volume : Measure X) ℝ

/-- Restrict a continuous real-line function to the unit interval. -/
def restrictFn (f : ℝ → ℝ) (hf : Continuous f) : C(X,ℝ) :=
  ⟨fun x => f x, hf.comp continuous_subtype_val⟩

/-- The integration-by-parts functional associated with a smooth interval test. -/
def test (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) : Pair →L[ℝ] ℝ :=
  (innerSL ℝ (embed (restrictFn (deriv φ) (hφ.continuous_deriv (by simp))))).comp
    (WithLp.fstL 2 ℝ H H) +
  (innerSL ℝ (embed (restrictFn φ hφ.continuous))).comp (WithLp.sndL 2 ℝ H H)

/-- The closed graph of the weak derivative defined by tests vanishing at the endpoints. -/
def graph : Submodule ℝ Pair :=
  ⨅ (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (_ : φ 0 = 0 ∧ φ 1 = 0),
    (test φ hφ).ker

lemma mem_graph (p : Pair) : p ∈ graph ↔ ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ),
    φ 0 = 0 ∧ φ 1 = 0 → test φ hφ p = 0 := by
  simp only [graph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

theorem closed_graph : IsClosed (graph : Set Pair) := by
  simp only [graph,Submodule.coe_iInf]
  exact isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun _ => (test φ hφ).isClosed_ker

/-- The Neumann form domain realized as the graph of the weak derivative. -/
abbrev F := ↥graph

instance : CompleteSpace F := closed_graph.completeSpace_coe

/-- The function coordinate of an element of the weak derivative graph. -/
def value : F →L[ℝ] H := (WithLp.fstL 2 ℝ H H).comp graph.subtypeL
/-- The derivative coordinate of an element of the weak derivative graph. -/
def grad : F →L[ℝ] H := (WithLp.sndL 2 ℝ H H).comp graph.subtypeL

/-- The Neumann energy form on the interval. -/
def form : FormData (volume : Measure X) F where
  j := value
  energy := (((innerSL ℝ).comp grad).flip.comp grad).flip

theorem energy_eq (u v : F) : form.energy u v = inner ℝ (grad u) (grad v) := rfl

theorem energy_self (u : F) : form.energy u u = ‖grad u‖^2 :=
  (energy_eq u u).trans (real_inner_self_eq_norm_sq (grad u))

theorem graph_norm (u : F) : ‖u‖^2 = ‖form.j u‖^2 + form.energy u u := by
  rw [energy_self]
  exact WithLp.prod_norm_sq_eq_of_L2 u.val

theorem energy_integral (u v : F) :
    form.energy u v = ∫ x, grad u x * grad v x := by
  rw [energy_eq,L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_comm (grad v x) (grad u x)

lemma pair_integral (f : C(X, ℝ)) (g : H) :
    inner ℝ (embed f) g = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume f] with x hx
  change embed f x = f x at hx
  rw [← hx]
  exact mul_comm (g x) (embed f x)

theorem by_parts (u : F) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hs : φ 0 = 0 ∧ φ 1 = 0) :
    (∫ x : X, deriv φ x * form.j u x) + (∫ x : X, φ x * grad u x) = 0 := by
  have h := (mem_graph u.val).mp u.property φ hφ hs
  change inner ℝ (embed (restrictFn (deriv φ) (hφ.continuous_deriv (by simp)))) (form.j u) +
    inner ℝ (embed (restrictFn φ hφ.continuous)) (grad u) = 0 at h
  rw [pair_integral,pair_integral] at h
  exact h

theorem weak_derivative (u : F) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (0 : ℝ) 1) :
    (∫ x : X, deriv φ x * form.j u x) + (∫ x : X, φ x * grad u x) = 0 :=
  by_parts u φ (hφ.of_le (by simp))
    ⟨image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _) (hs h).1),
     image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _) (hs h).2)⟩

lemma integral_interval (f : ℝ → ℝ) : (∫ x : X, f x) = ∫ x in (0:ℝ)..1, f x := by
  rw [integral_subtype measurableSet_Icc f,intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

lemma ac_parts {f φ : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hφ : ContDiff ℝ 1 φ) (hs : φ 0 = 0 ∧ φ 1 = 0) :
    (∫ x : X, deriv φ x * f x) + (∫ x : X, φ x * deriv f x) = 0 := by
  rw [integral_interval (fun x => deriv φ x * f x), integral_interval (fun x => φ x * deriv f x),
    hφ.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hf,
    hs.1,hs.2]
  ring

end
end LiYau.Interval
