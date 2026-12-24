/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import LeanPool.KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Determinant
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# NQR's change of variables in the Fredholm determinant

The finite-`N` gap probability is a Fredholm determinant of the hitting kernel (2.2) on
`{(j, z) | z ≤ a'_j}` with increasing rows. In the coordinates `z = c_i + σ u` of
Nica–Quastel–Remenik §3, with the index reversed (their rows decrease in `i`), it is the Fredholm
series on `{(i, u) | u ≤ −a_i}` of the kernel multiplied by the Jacobian `σ` and conjugated by
`e^{z_j − z_i}`, as in NQR (2.3).
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace KPZIdentification.Existence.Assembly

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel

/-- The change of variables `(i, u) ↦ (rev i, c_i + σ u)`. -/
private noncomputable def scaleMap {m : ℕ} (c : Fin m → ℝ) (σ : ℝ) (p : Fin m × ℝ) : Fin m × ℝ :=
  (p.1.rev, c p.1 + σ * p.2)

private theorem measurable_scaleMap {m : ℕ} (c : Fin m → ℝ) (σ : ℝ) :
    Measurable (scaleMap c σ) := by
  have h1 : Measurable fun p : Fin m × ℝ => p.1.rev :=
    (Measurable.of_discrete : Measurable (Fin.rev : Fin m → Fin m)).comp measurable_fst
  have h2 : Measurable fun p : Fin m × ℝ => c p.1 :=
    (Measurable.of_discrete : Measurable c).comp measurable_fst
  exact h1.prodMk (h2.add (measurable_snd.const_mul σ))

private theorem map_scaleMap_prod {m : ℕ} (c : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (Measure.count.prod volume : Measure (Fin m × ℝ)).map (scaleMap c σ) =
      ENNReal.ofReal σ⁻¹ • Measure.count.prod volume := by
  ext S hS
  rw [Measure.map_apply (measurable_scaleMap c σ) hS, smul_apply,
    Measure.prod_apply (measurable_scaleMap c σ hS), Measure.prod_apply hS, lintegral_count,
    lintegral_count, tsum_fintype, tsum_fintype, smul_eq_mul, Finset.mul_sum,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpre : Prod.mk (Fin.revPerm i) ⁻¹' (scaleMap c σ ⁻¹' S) =
      (fun u => σ * u) ⁻¹' ((fun v => c i.rev + v) ⁻¹' (Prod.mk i ⁻¹' S)) := by
    ext u
    simp only [mem_preimage, scaleMap, Fin.revPerm_apply, Fin.rev_rev]
  rw [hpre, Real.volume_preimage_mul_left hσ.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr hσ)]

private theorem map_scaleMap {m : ℕ} (c : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) (a : Fin m → ℝ) :
    (nqrFredholmMeasure a).map (scaleMap c σ) =
      ENNReal.ofReal σ⁻¹ • rbmGapMeasure fun j => c j.rev - σ * a j.rev := by
  have hS : MeasurableSet {z : Fin m × ℝ | z.2 ≤ c z.1.rev - σ * a z.1.rev} :=
    measurableSet_le measurable_snd
      ((Measurable.of_discrete : Measurable fun j : Fin m => c j.rev - σ * a j.rev).comp
        measurable_fst)
  have hpre : {p : Fin m × ℝ | p.2 ≤ -a p.1} =
      scaleMap c σ ⁻¹' {z | z.2 ≤ c z.1.rev - σ * a z.1.rev} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, scaleMap, Fin.rev_rev]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  unfold nqrFredholmMeasure rbmGapMeasure
  rw [hpre, ← Measure.restrict_map (measurable_scaleMap c σ) hS, map_scaleMap_prod c hσ,
    Measure.restrict_smul]

private theorem map_scaleMap_tuple {m : ℕ} (c : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) (a : Fin m → ℝ)
    (k : ℕ) :
    (Fredholm.tupleMeasure (nqrFredholmMeasure a) k).map (fun z i => scaleMap c σ (z i)) =
      ENNReal.ofReal σ⁻¹ ^ k •
        Fredholm.tupleMeasure (rbmGapMeasure fun j => c j.rev - σ * a j.rev) k := by
  set ν := rbmGapMeasure fun j => c j.rev - σ * a j.rev
  have hm : (nqrFredholmMeasure a).map (scaleMap c σ) = ENNReal.ofReal σ⁻¹ • ν :=
    map_scaleMap c hσ a
  have hs : SigmaFinite (ENNReal.ofReal σ⁻¹ • ν) := by
    change SigmaFinite (σ⁻¹.toNNReal • ν)
    infer_instance
  have hs' : SigmaFinite ((nqrFredholmMeasure a).map (scaleMap c σ)) := hm ▸ hs
  unfold Fredholm.tupleMeasure
  rw [Measure.pi_map_pi (hμ := fun _ => hs') fun _ => (measurable_scaleMap c σ).aemeasurable]
  simp only [hm]
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **NQR's change of variables.** The Fredholm determinant of the hitting kernel with increasing
rows `n ∘ rev` and thresholds `c_i − σ a_i` is the Fredholm series on `{u ≤ −a_i}` of any kernel
`K` that equals the hitting kernel in the coordinates `z = c_i + σ u`, conjugated by
`e^{z_j − z_i}` and multiplied by `σ`. -/
theorem detOneSub_rbmHitKernel_eq_nqrFredholmSeries {m : ℕ} (X0 : ℕ → ℝ) (T : ℝ) (n : Fin m → ℕ)
    (c : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) (a : Fin m → ℝ) (K : Fin m × ℝ → Fin m × ℝ → ℝ)
    (hK : ∀ p q, K p q = σ * (Real.exp ((c q.1 + σ * q.2) - (c p.1 + σ * p.2)) *
      rbmHitKernelAt X0 T (n p.1, c p.1 + σ * p.2) (n q.1, c q.1 + σ * q.2)))
    (h : Fredholm.IsAdmissible (rbmGapMeasure fun j => c j.rev - σ * a j.rev)
      (rbmHitKernel X0 T fun j => n j.rev)) :
    Fredholm.detOneSub (⟨_, h⟩ : Fredholm.Kernel ℝ
      (rbmGapMeasure fun j => c j.rev - σ * a j.rev)) = nqrFredholmSeries a K := by
  set R := rbmHitKernel X0 T fun j => n j.rev with hR
  have hminor (k : ℕ) (z : Fin k → Fin m × ℝ) :
      Fredholm.minor K z = σ ^ k * Fredholm.minor R fun i => scaleMap c σ (z i) := by
    let d : Fin m × ℝ → ℝˣ := fun p => Units.mk0 (Real.exp (-p.2)) (Real.exp_ne_zero _)
    rw [← Fredholm.minor_conjugate d R]
    unfold Fredholm.minor
    have hdet := Matrix.det_smul (Matrix.of fun i j : Fin k => Fredholm.conjugate d R
      (scaleMap c σ (z i)) (scaleMap c σ (z j))) σ
    rw [Fintype.card_fin] at hdet
    rw [← hdet]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hK, Fredholm.conjugate, hR,
      rbmHitKernel, scaleMap, Fin.rev_rev, d, Units.val_mk0]
    rw [sub_eq_neg_add, Real.exp_add, ← Real.exp_neg, neg_neg]
    ring
  unfold Fredholm.detOneSub Fredholm.term nqrFredholmSeries
  refine tsum_congr fun k => ?_
  congr 1
  have hmeas : Measurable fun (z : Fin k → Fin m × ℝ) (i : Fin k) => scaleMap c σ (z i) :=
    Measurable.of_eval fun i => (measurable_scaleMap c σ).comp (measurable_pi_apply i)
  have hint := integral_map (μ := Fredholm.tupleMeasure (nqrFredholmMeasure a) k)
    hmeas.aemeasurable (f := Fredholm.minor (k := k) R) (by
      rw [map_scaleMap_tuple c hσ a k]
      exact (h.integrable_minor k).aestronglyMeasurable.smul_measure _)
  rw [map_scaleMap_tuple c hσ a k, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_pos.mpr hσ).le, smul_eq_mul] at hint
  simp only [hminor k, integral_const_mul]
  rw [← hint, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hσ.ne', one_pow, one_mul]

end KPZIdentification.Existence.Assembly

end
