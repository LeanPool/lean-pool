/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.RightHit
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMeasure
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Domains.Admissibility
import Mathlib.Data.Fin.Tuple.Sort

/-! Sorting the observation tags preserves the measures on all Fredholm tuples. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private def packedTagEquiv {m : ℕ} (e : Equiv.Perm (Fin m)) :
    (Fin m × ℝ) ≃ᵐ (Fin m × ℝ) :=
  MeasurableEquiv.prodCongr
    { toEquiv := e
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
    (MeasurableEquiv.refl ℝ)

private theorem packedTagEquiv_preserving {m : ℕ} (e : Equiv.Perm (Fin m)) (b : Fin m → ℝ) :
    MeasurePreserving (packedTagEquiv e) (fredholmMeasure (b ∘ e)) (fredholmMeasure b) := by
  let e' : Fin m ≃ᵐ Fin m :=
    { toEquiv := e
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hc : MeasurePreserving e' Measure.count Measure.count := by
    refine ⟨e'.measurable, ?_⟩
    ext s hs
    rw [e'.map_apply, ← Measure.count_injective_image e'.injective]
    rw [e'.surjective.image_preimage]
  have hp : MeasurePreserving (packedTagEquiv e) (Measure.count.prod volume)
      (Measure.count.prod volume) := hc.prod (MeasurePreserving.id volume)
  exact hp.restrict_preimage_emb (packedTagEquiv e).measurableEmbedding {v | b v.1 < v.2}

private theorem packedAdmissible_of_reindex {m : ℕ} (e : Equiv.Perm (Fin m)) (b : Fin m → ℝ)
    (Q : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    letI : SigmaFinite (fredholmMeasure (b ∘ e)) := Fredholm.sigmaFinite_fredholmMeasure (b ∘ e)
    Fredholm.IsAdmissible (fredholmMeasure (b ∘ e))
      (fun u v => Q (packedTagEquiv e u) (packedTagEquiv e v)) →
    Fredholm.IsAdmissible (fredholmMeasure b) Q := by
  intro hQ
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  let : SigmaFinite (fredholmMeasure (b ∘ e)) := Fredholm.sigmaFinite_fredholmMeasure (b ∘ e)
  let E (n : ℕ) : (Fin n → Fin m × ℝ) ≃ᵐ (Fin n → Fin m × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => packedTagEquiv e
  have hp (n : ℕ) : MeasurePreserving (E n) (Fredholm.tupleMeasure (fredholmMeasure (b ∘ e)) n)
      (Fredholm.tupleMeasure (fredholmMeasure b) n) :=
    measurePreserving_pi _ _ fun _ => packedTagEquiv_preserving e b
  refine ⟨fun n => ((hp n).integrable_comp_emb (E n).measurableEmbedding).mp
    (hQ.integrable_minor n), ?_⟩
  refine hQ.summable_abs_integrals.congr fun n => ?_
  congr 1
  exact (hp n).integral_comp' (fun z => ‖Fredholm.minor Q z‖)

theorem isAdmissible_oneSidedPackedKernel_of_inputs
    (h_mqrHeightIntegrand_eq_left_of_nonpos :
      ∀ {m : ℕ} (h : FiniteWedge) (_hh : ∀ y : h.sites, y.val ≤ 0) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (z : ℝ),
        mqrHeightIntegrand h r ξ u v z =
          hittingAiryKernel h true r (-ξ u.1) z u.2 * airyKernel r (ξ v.1) z v.2)
    {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (hξ : Function.Injective ξ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    Fredholm.IsAdmissible (fredholmMeasure b) (oneSidedPackedKernel h 0 r ξ) := by
  let e := Tuple.sort ξ
  have he : StrictMono (ξ ∘ e) :=
    (Tuple.monotone_sort ξ).strictMono_of_injective (hξ.comp e.injective)
  let : SigmaFinite (fredholmMeasure (b ∘ e)) := Fredholm.sigmaFinite_fredholmMeasure (b ∘ e)
  apply packedAdmissible_of_reindex e b
  change Fredholm.IsAdmissible (fredholmMeasure (b ∘ e)) (oneSidedPackedKernel h 0 r (ξ ∘ e))
  rw [oneSidedPackedKernel_eq_mqr_of_inputs h_mqrHeightIntegrand_eq_left_of_nonpos
    h 0 (h.time_nonneg 0) r (ξ ∘ e) he]
  exact isAdmissible_mqrExtendedKernel _ _ _ _ _

end KPZDirectedLandscape.KPZFixedPoint
