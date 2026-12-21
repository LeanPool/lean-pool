/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Domains.CommonEnvelope
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Domains.JointMeasurability
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible

/-!
# Admissibility on the literal threshold measure

The cut kernel satisfies the separated bound everywhere. Under the product of
restricted measures all sampled coordinates lie above their thresholds almost
everywhere, so even repeated-coordinate entries agree with the uncut kernel.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Fredholm

private theorem domain_admissible_of_threshold_bound {m : ℕ} (b : Fin m → ℝ)
    [SigmaFinite (fredholmMeasure b)] {K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ}
    (hK : Measurable (Function.uncurry K)) {a c : Fin m × ℝ → ℝ}
    (ha : ∀ u, 0 ≤ a u) (hc : ∀ v, 0 ≤ c v)
    (hInt : Integrable (fun u => a u * c u) (fredholmMeasure b))
    (hBound : ∀ u v, u ∈ thresholdSet b → v ∈ thresholdSet b → ‖K u v‖ ≤ a u * c v) :
    IsAdmissible (fredholmMeasure b) K := by
  classical
  let S := thresholdSet b ×ˢ thresholdSet b
  let F := S.indicator (Function.uncurry K)
  let K' (u v : Fin m × ℝ) := F (u, v)
  have hS := measurableSet_thresholdSet b
  have hF : Measurable F := hK.indicator (hS.prod hS)
  have hK' : IsAdmissible (fredholmMeasure b) K' := by
    refine isAdmissible_of_bound hF.stronglyMeasurable ha hc hInt (fun u v => ?_)
    change ‖S.indicator (Function.uncurry K) (u, v)‖ ≤ a u * c v
    by_cases hmem : (u, v) ∈ S
    · rw [indicator_of_mem hmem]
      exact hBound u v hmem.1 hmem.2
    · rw [indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (ha u) (hc v)
  have hrestrict : ∀ᵐ u ∂fredholmMeasure b, u ∈ thresholdSet b := ae_restrict_mem hS
  have hminor (k : ℕ) : minor (k := k) K' =ᵐ[tupleMeasure (fredholmMeasure b) k] minor K := by
    have hcoords : ∀ᵐ z ∂tupleMeasure (fredholmMeasure b) k, ∀ i, z i ∈ thresholdSet b :=
      ae_all_iff.mpr fun i =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => fredholmMeasure b) i).ae hrestrict
    filter_upwards [hcoords] with z hz
    refine congrArg Matrix.det ?_
    ext i j
    change S.indicator (Function.uncurry K) (z i, z j) = K (z i) (z j)
    exact indicator_of_mem (show (z i, z j) ∈ S from ⟨hz i, hz j⟩) _
  constructor
  · intro k
    exact (hK'.integrable_minor k).congr (hminor k)
  · refine hK'.summable_abs_integrals.congr (fun k => ?_)
    congr 1
    apply integral_congr_ae
    filter_upwards [hminor k] with z hz
    exact congrArg norm hz

theorem isAdmissible_mqrExtendedKernel {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    Fredholm.IsAdmissible (fredholmMeasure b) (mqrExtendedKernel h r ξ hξ) := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  let R := ∑ i : h.sites, |i.val|
  let M := ∑ i : h.sites, |h.height i|
  have hh (i : h.sites) : |i.val| ≤ R ∧ h.height i ≤ M := by
    refine ⟨Finset.single_le_sum (f := fun j : h.sites => |j.val|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i), (le_abs_self _).trans ?_⟩
    exact Finset.single_le_sum (f := fun j : h.sites => |h.height j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨d, a, c, hd, ha, hc, hInt, hBound⟩ :=
    exists_mqrExtendedKernel_measurable_envelope h.sites.card R M r ξ b hξ
  apply (isAdmissible_conjugate_iff d _).mp
  have hConj : Measurable (Function.uncurry (conjugate d (mqrExtendedKernel h r ξ hξ))) := by
    have he : Function.uncurry (conjugate d (mqrExtendedKernel h r ξ hξ)) =
        (fun p : (Fin m × ℝ) × (Fin m × ℝ) =>
          (d p.1 : ℝ) * mqrExtendedKernel h r ξ hξ p.1 p.2 * (d p.2 : ℝ)⁻¹) := by
      funext p
      cases p
      rfl
    rw [he]
    exact ((hd.comp measurable_fst).mul (measurable_mqrExtendedKernel h r ξ hξ)).mul
      (hd.comp measurable_snd).inv
  exact domain_admissible_of_threshold_bound b hConj ha hc hInt (hBound h le_rfl hh)

end KPZDirectedLandscape.KPZFixedPoint
