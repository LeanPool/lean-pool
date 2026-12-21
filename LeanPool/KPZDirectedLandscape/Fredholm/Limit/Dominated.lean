/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.MinorBound
import LeanPool.KPZDirectedLandscape.Fredholm.Weights.Summability
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.Matrix

/-!
# Dominated convergence for the Fredholm series

A one-point conull set lifts to a conull set of tuples and gives convergence
of every sampled entry, including diagonal entries. The Hadamard envelope
dominates both the integral at each order and the full series (ls:705–707).
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace KPZDirectedLandscape.Fredholm

section Envelope

variable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
  {μ : Measure X} [SigmaFinite μ]

private theorem ae_tendsto_minor {I : Type*} {l : Filter I}
    {K : I → Kernel 𝕜 μ} {K₀ : Kernel 𝕜 μ} {s : Set X}
    (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hlim : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun i => (K i).val x y) l (𝓝 (K₀.val x y)))
    (k : ℕ) :
    ∀ᵐ z ∂tupleMeasure μ k, Tendsto (fun i => minor (K i).val z) l (𝓝 (minor K₀.val z)) := by
  have hall : ∀ᵐ z ∂tupleMeasure μ k, ∀ j : Fin k, z j ∈ s := by
    refine ae_all_iff.mpr fun j => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) j).ae hs
  filter_upwards [hall] with z hz
  have hmatrix :
      Tendsto (fun i => Matrix.of (fun j j' : Fin k => (K i).val (z j) (z j'))) l
        (𝓝 (Matrix.of (fun j j' : Fin k => K₀.val (z j) (z j')))) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun j' => ?_
    exact hlim (z j) (hz j) (z j') (hz j')
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hmatrix

private theorem tendsto_term_of_envelope {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {K : I → Kernel 𝕜 μ} {K₀ : Kernel 𝕜 μ} {a b : X → ℝ} {s : Set X}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hab : Integrable (fun x => a x * b x) μ)
    (hbound : ∀ᶠ i in l, ∀ x y, ‖(K i).val x y‖ ≤ a x * b y)
    (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hlim : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun i => (K i).val x y) l (𝓝 (K₀.val x y)))
    (k : ℕ) : Tendsto (fun i => term (K i) k) l (𝓝 (term K₀ k)) := by
  have hprod :
      Integrable (fun z : Fin k → X => ∏ j, a (z j) * b (z j)) (tupleMeasure μ k) :=
    Integrable.fintype_prod (f := fun _ x => a x * b x) fun _ => hab
  have hintegral :
      Tendsto (fun i => ∫ z, minor (K i).val z ∂tupleMeasure μ k) l
        (𝓝 (∫ z, minor K₀.val z ∂tupleMeasure μ k)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => Real.sqrt ((k : ℝ) ^ k) * (∏ j, a (z j) * b (z j)))
      (Eventually.of_forall fun i => ((K i).property.integrable_minor k).aestronglyMeasurable)
      ?_ (hprod.const_mul _) (ae_tendsto_minor hs hlim k)
    exact hbound.mono fun _ hi => Eventually.of_forall (norm_minor_le_hadamard_envelope ha hb hi)
  exact tendsto_const_nhds.mul hintegral

private theorem norm_term_le_abs_minor_integral (K : Kernel 𝕜 μ) (k : ℕ) :
    ‖term K k‖ ≤ (∫ z, ‖minor K.val z‖ ∂tupleMeasure μ k) / (k.factorial : ℝ) := by
  have hfactorial : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  have hnorm : ‖(k.factorial : 𝕜)‖ = (k.factorial : ℝ) := by
    rw [← RCLike.ofReal_natCast, RCLike.norm_ofReal, abs_of_nonneg hfactorial]
  simp only [term, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, hnorm,
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hfactorial

/-- Dominated convergence on the Fredholm series. The conull set is in the
one-point space and is used for both arguments, including the diagonal. -/
theorem tendsto_detOneSub_of_bound {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {K : I → Kernel 𝕜 μ} {K₀ : Kernel 𝕜 μ} {a b : X → ℝ} {s : Set X}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hab : Integrable (fun x => a x * b x) μ)
    (hbound : ∀ᶠ i in l, ∀ x y, ‖(K i).val x y‖ ≤ a x * b y)
    (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hlim : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun i => (K i).val x y) l (𝓝 (K₀.val x y))) :
    Tendsto (fun i => detOneSub (K i)) l (𝓝 (detOneSub K₀)) := by
  have hmass : 0 ≤ ∫ x, a x * b x ∂μ := integral_nonneg fun x => mul_nonneg (ha x) (hb x)
  exact tendsto_tsum_of_dominated_convergence (summable_hadamardMajorant _ hmass)
    (tendsto_term_of_envelope ha hb hab hbound hs hlim) (hbound.mono fun i hi k =>
      (norm_term_le_abs_minor_integral (K i) k).trans
        (abs_minor_integral_div_factorial_le ha hb hab hi k))

end Envelope

end KPZDirectedLandscape.Fredholm
