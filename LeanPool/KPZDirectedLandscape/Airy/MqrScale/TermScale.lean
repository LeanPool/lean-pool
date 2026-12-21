/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Admissible.AiryFredholm
public import LeanPool.KPZDirectedLandscape.Airy.MqrWedge.ZeroSite
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmTerm
import LeanPool.KPZDirectedLandscape.Airy.MqrScale.OnePointMeasure

/-!
For the one-point Fredholm series (equation (A.1) of the Acta edition of MQR,
landscape.tex lines 685–691),
the power from scaling the sampled determinant cancels the Jacobian of
the tuple measure. The same calculation includes the order-zero term.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem scale_tagged_minor
    (Q : (Fin 1 × ℝ) → (Fin 1 × ℝ) → ℝ) (a : ℝ)
    (hQ : ∀ v w : ℝ, Q (0, v) (0, w) = a * airyGramKernel (a * v) (a * w))
    {n : ℕ} (z : Fin n → Fin 1 × ℝ) :
    fredholmMinor Q z = a ^ n * Fredholm.minor airyGramKernel (fun i => a * (z i).2) := by
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => airyGramKernel (a * (z i).2) (a * (z j).2)
  have hz (i : Fin n) : z i = (0, (z i).2) :=
    Prod.ext (Subsingleton.elim _ _) rfl
  have hmatrix : (Matrix.of fun i j => Q (z i) (z j)) = a • A := by
    ext i j
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    change Q (z i) (z j) = a * airyGramKernel (a * (z i).2) (a * (z j).2)
    calc
      _ = Q (0, (z i).2) (0, (z j).2) := congrArg₂ Q (hz i) (hz j)
      _ = _ := hQ _ _
  rw [fredholmMinor, hmatrix, Matrix.det_smul, Fintype.card_fin]
  rfl

private theorem integral_scale_tagged_minor
    (Q : (Fin 1 × ℝ) → (Fin 1 × ℝ) → ℝ) (b a : ℝ) (ha : 0 < a)
    (hQ : ∀ v w : ℝ, Q (0, v) (0, w) = a * airyGramKernel (a * v) (a * w))
    (n : ℕ) :
    (∫ z, fredholmMinor Q z ∂fredholmMinorMeasure (fun _ : Fin 1 => b) n) =
      ∫ z, Fredholm.minor airyGramKernel z
        ∂Fredholm.tupleMeasure (volume.restrict (Ioi (b * a))) n := by
  let μ := fredholmMinorMeasure (fun _ : Fin 1 => b) n
  let ν := Fredholm.tupleMeasure (volume.restrict (Ioi (b * a))) n
  let f : (Fin n → Fin 1 × ℝ) → (Fin n → ℝ) := fun z i => a * (z i).2
  let D : (Fin n → ℝ) → ℝ := Fredholm.minor airyGramKernel
  have hf : Measurable f := Measurable.of_eval fun i =>
    (measurable_const_mul a).comp (measurable_snd.comp (measurable_pi_apply i))
  have hmap : μ.map f = (ENNReal.ofReal a⁻¹) ^ n • ν := mqrScale_map_tuple b a ha n
  have hD : Integrable D ν := (isAdmissible_airyGramKernel (b * a)).integrable_minor n
  have hDm : AEStronglyMeasurable D (μ.map f) := by
    rw [hmap]
    exact hD.aestronglyMeasurable.smul_measure ((ENNReal.ofReal a⁻¹) ^ n)
  change (∫ z, fredholmMinor Q z ∂μ) = ∫ z, D z ∂ν
  calc
    (∫ z, fredholmMinor Q z ∂μ) = ∫ z, a ^ n * D (f z) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (scale_tagged_minor Q a hQ))
    _ = a ^ n * ∫ z, D z ∂μ.map f := by
      rw [integral_const_mul, integral_map hf.aemeasurable hDm]
    _ = ∫ z, D z ∂ν := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le), smul_eq_mul, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ ha.ne', one_pow, one_mul]

/-- Every certified zero-wedge term equals the corresponding unit-scale Airy term. -/
theorem fredholmTerm_zeroWedge_eq_airyTerm_of_inputs
    (h_mqrExtendedKernel_zeroWedge : ∀ (r : Ioi (0 : ℝ)) (v w : ℝ),
      mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0)
          strictMono_zeroObservation (0, v) (0, w) =
        r.val ^ (-(1 / 3) : ℝ) *
          airyGramKernel (r.val ^ (-(1 / 3) : ℝ) * v) (r.val ^ (-(1 / 3) : ℝ) * w))
    (h_isAdmissible_mqrExtendedKernel_zeroWedge : ∀ (r : Ioi (0 : ℝ)) (b : ℝ),
      letI : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
        Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b)
      Fredholm.IsAdmissible (fredholmMeasure (fun _ : Fin 1 => b))
        (fun v w => mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0)
          strictMono_zeroObservation v w))
    (r : Ioi (0 : ℝ)) (b : ℝ) (n : ℕ) :
    fredholmTerm (fun _ : Fin 1 => b)
        (mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0) strictMono_zeroObservation) n
        (by
          let : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
            Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b)
          exact (h_isAdmissible_mqrExtendedKernel_zeroWedge r b).integrable_minor n) =
      Fredholm.term (airyFredholmKernel (b * r.val ^ (-(1 / 3) : ℝ))) n := by
  let a := r.val ^ (-(1 / 3) : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos r.property _
  unfold fredholmTerm Fredholm.term
  congr 1
  exact integral_scale_tagged_minor _ b a ha (h_mqrExtendedKernel_zeroWedge r) n

end KPZDirectedLandscape.Airy

end
