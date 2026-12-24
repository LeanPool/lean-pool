/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Weights.Summability
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.MinorBound
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Absolute Fredholm series certification

Joint strong measurability of the kernel gives strong measurability of every
sampled minor, including its diagonal entries. The paired weight gives an
integrable product bound on each tuple space and a summable bound over the orders
of the Fredholm series (ls:685–691, 705 and MQR Remark A.1).
-/

public section

open MeasureTheory
open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

section Envelope

variable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
  {μ : Measure X} [SigmaFinite μ]

private theorem envelope_stronglyMeasurable_minor {K : X → X → 𝕜}
    (hK : StronglyMeasurable (Function.uncurry K)) (k : ℕ) :
    StronglyMeasurable (minor (k := k) K) := by
  classical
  have hentry (i j : Fin k) : StronglyMeasurable (fun z : Fin k → X => K (z i) (z j)) := by
    have hpair : Measurable (fun z : Fin k → X => (z i, z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hK.comp_measurable hpair
  change StronglyMeasurable (fun z : Fin k → X => minor K z)
  simp only [minor, Matrix.det_apply', Matrix.of_apply]
  refine Finset.stronglyMeasurable_fun_sum _ fun σ _ => ?_
  exact (Finset.stronglyMeasurable_fun_prod _ fun i _ => hentry (σ i) i).const_mul _

private theorem envelope_integrable_prod {a b : X → ℝ}
    (hab : Integrable (fun x => a x * b x) μ) (k : ℕ) :
    Integrable (fun z : Fin k → X => ∏ i, a (z i) * b (z i)) (tupleMeasure μ k) :=
  Integrable.fintype_prod (f := fun _ x => a x * b x) fun _ => hab

private theorem envelope_integrable_minor {K : X → X → 𝕜} {a b : X → ℝ}
    (hK : StronglyMeasurable (Function.uncurry K))
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hab : Integrable (fun x => a x * b x) μ)
    (hbound : ∀ x y, ‖K x y‖ ≤ a x * b y) (k : ℕ) :
    Integrable (minor (k := k) K) (tupleMeasure μ k) :=
  ((envelope_integrable_prod hab k).const_mul (Real.sqrt ((k : ℝ) ^ k))).mono'
    (envelope_stronglyMeasurable_minor hK k).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_minor_le_hadamard_envelope ha hb hbound))

private theorem envelope_abs_minor_integral_div_factorial_le
    {K : X → X → 𝕜} {a b : X → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hab : Integrable (fun x => a x * b x) μ)
    (hbound : ∀ x y, ‖K x y‖ ≤ a x * b y) (k : ℕ)
    (hminor : Integrable (minor (k := k) K) (tupleMeasure μ k)) :
    (∫ z, ‖minor K z‖ ∂tupleMeasure μ k) / (k.factorial : ℝ) ≤
      hadamardMajorant (∫ x, a x * b x ∂μ) k := by
  have hprod :
      (∫ z, (∏ i, a (z i) * b (z i)) ∂tupleMeasure μ k) = (∫ x, a x * b x ∂μ) ^ k := by
    change (∫ z, (∏ i, a (z i) * b (z i)) ∂(Measure.pi fun _ : Fin k => μ)) = _
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin k) x => a x * b x),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle :
      (∫ z, ‖minor K z‖ ∂tupleMeasure μ k) ≤
        ∫ z, Real.sqrt ((k : ℝ) ^ k) * (∏ i, a (z i) * b (z i)) ∂tupleMeasure μ k :=
    integral_mono_ae hminor.norm
      ((envelope_integrable_prod hab k).const_mul (Real.sqrt ((k : ℝ) ^ k)))
      (Filter.Eventually.of_forall (norm_minor_le_hadamard_envelope ha hb hbound))
  rw [integral_const_mul, hprod] at hle
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg k.factorial)

/-- An integrable paired weight certifies the absolute Fredholm series. -/
theorem isAdmissible_of_bound {K : X → X → 𝕜} {a b : X → ℝ}
    (hK : StronglyMeasurable (Function.uncurry K))
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hab : Integrable (fun x => a x * b x) μ)
    (hbound : ∀ x y, ‖K x y‖ ≤ a x * b y) :
    IsAdmissible μ K := by
  have hminor : ∀ k, Integrable (minor (k := k) K) (tupleMeasure μ k) :=
    envelope_integrable_minor hK ha hb hab hbound
  refine ⟨hminor, Summable.of_nonneg_of_le
    (f := hadamardMajorant (∫ x, a x * b x ∂μ)) (fun k => ?_) (fun k => ?_) ?_⟩
  · exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (Nat.cast_nonneg k.factorial)
  · exact envelope_abs_minor_integral_div_factorial_le ha hb hab hbound k (hminor k)
  · exact summable_hadamardMajorant _ (integral_nonneg fun x => mul_nonneg (ha x) (hb x))

/-- The order-wise bound for the integrated absolute minors of a certified kernel. -/
theorem abs_minor_integral_div_factorial_le {K : Kernel 𝕜 μ} {a b : X → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hab : Integrable (fun x => a x * b x) μ)
    (hbound : ∀ x y, ‖K.val x y‖ ≤ a x * b y) (k : ℕ) :
    (∫ z, ‖minor K.val z‖ ∂tupleMeasure μ k) / (k.factorial : ℝ) ≤
      hadamardMajorant (∫ x, a x * b x ∂μ) k :=
  envelope_abs_minor_integral_div_factorial_le ha hb hab hbound k (K.property.integrable_minor k)

end Envelope

end KPZDirectedLandscape.Fredholm
