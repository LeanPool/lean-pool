/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Amplitude
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # A detector sampling finitely many native space-time events -/

@[expose] public section

namespace YoungInterference

noncomputable section
open Native Amplitude
open scoped BigOperators Topology
open Filter

/-- The same finite support and time weights are used in every control run.
A physical detector can use a compact region and a common clock reference. -/
structure LocalDetector (N : ℕ) (Event : Type*) where
  /-- Location at which the specified event samples the transverse component. -/
  site : Event → Torus N
  /-- Native layer used at the specified sampling event. -/
  time : Event → ℕ
  /-- Complex weight of the specified local sample in the detector record. -/
  weight : Event → ℂ

namespace LocalDetector
variable {N : ℕ} {Event : Type*} [Fintype Event]

/-- Weighted sum of transverse scalar samples at the detector events. -/
def record (D : LocalDetector N Event) (f : ℕ → Torus N → ℝ) : ℂ :=
  ∑ j, D.weight j * (f (D.time j) (D.site j) : ℂ)

/-- Sum of absolute weights controlling the detector error. -/
def recordWeight (D : LocalDetector N Event) : ℝ :=
  ∑ j, ‖D.weight j‖

theorem record_error (D : LocalDetector N Event) (f g : ℕ → Torus N → ℝ) (e : ℝ)
    (hb : ∀ j, |f (D.time j) (D.site j) - g (D.time j) (D.site j)| ≤ e) :
    ‖D.record f - D.record g‖ ≤ D.recordWeight * e := by
  unfold record recordWeight
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _)

/-- Detector record of the exact nonlinear transverse history. -/
def nativeRecord (D : LocalDetector N Event) (h a : ℝ) (u v : Scalar N) : ℂ :=
  D.record (fun n x => launched h (transverse u) (transverse v) a n x 1)

/-- Record of the transverse first variation with respect to launch strength. -/
def tangentRecord (D : LocalDetector N Event) (h : ℝ) (u v : Scalar N) : ℂ :=
  D.record (fun n x => tangent h (transverse u) (transverse v) n x 1)

/-- Detector record of the scaled transverse remainder. -/
def residualRecord (D : LocalDetector N Event) (h a : ℝ) (u v : Scalar N) : ℂ :=
  D.record (fun n x => (history h a u v n).error x)

theorem nativeRecord_exact (D : LocalDetector N Event) (h a : ℝ) (u v : Scalar N) :
    D.nativeRecord h a u v =
      (a : ℂ) * D.tangentRecord h u v + (a : ℂ) ^ 11 * D.residualRecord h a u v := by
  simp only [nativeRecord, tangentRecord, residualRecord, record, transverse_exact,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem residualRecord_continuous (D : LocalDetector N Event) (h : ℝ) (u v : Scalar N) :
    Continuous (fun a => D.residualRecord h a u v) := by
  unfold residualRecord record
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    (coordinate_continuity h u v (D.time j) (D.site j)).2.2)

theorem normalizedRecord_bound (D : LocalDetector N Event) (h : ℝ) (u v : Scalar N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, a ≠ 0 → |a| ≤ 1 →
      ‖D.nativeRecord h a u v / (a : ℂ) - D.tangentRecord h u v‖ ≤ K * |a| ^ 10 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (residualRecord_continuous D h u v).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun a ha hb => ?_⟩
  have haz : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [nativeRecord_exact, show ((a : ℂ) * D.tangentRecord h u v +
      (a : ℂ) ^ 11 * D.residualRecord h a u v) / (a : ℂ) - D.tangentRecord h u v =
      (a : ℂ) ^ 10 * D.residualRecord h a u v by field_simp [haz]; ring]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC a (abs_le.mp hb)).trans (le_max_left _ _)) (by positivity)

theorem darkness_depth (D : LocalDetector N Event) (h : ℝ) (u v : Scalar N)
    (hdark : D.tangentRecord h u v = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, a ≠ 0 → |a| ≤ 1 →
      Complex.normSq (D.nativeRecord h a u v / (a : ℂ)) ≤ K ^ 2 * |a| ^ 20 := by
  obtain ⟨K, hK, hbound⟩ := D.normalizedRecord_bound h u v
  refine ⟨K, hK, fun a ha hb => ?_⟩
  have he := hbound a ha hb
  rw [hdark, sub_zero] at he
  rw [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (K * |a| ^ 10) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    _ = _ := by ring

theorem intensity_error (a b : ℂ) (E : ℝ) (hE : 0 ≤ E) (h : ‖a - b‖ ≤ E) :
    |Complex.normSq a - Complex.normSq b| ≤ E * (2 * ‖b‖ + E) := by
  have hab : |‖a‖ - ‖b‖| ≤ E := (abs_norm_sub_norm_le a b).trans h
  have ha : ‖a‖ ≤ ‖b‖ + E := by linarith [(abs_le.mp hab).2]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  exact mul_le_mul hab (by linarith) (by positivity) hE

/-- The tangent prediction gives a quantitative contrast error in the exact
native readout at every sufficiently weak nonzero amplitude. -/
theorem normalizedIntensity_bound (D : LocalDetector N Event) (h : ℝ) (u v : Scalar N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, a ≠ 0 → |a| ≤ 1 →
      let E := K * |a| ^ 10
      |Complex.normSq (D.nativeRecord h a u v / (a : ℂ)) -
        Complex.normSq (D.tangentRecord h u v)| ≤ E * (2 * ‖D.tangentRecord h u v‖ + E) := by
  obtain ⟨K, hK, ha⟩ := D.normalizedRecord_bound h u v
  exact ⟨K, hK, fun a hn hb => intensity_error _ _ _ (by positivity) (ha a hn hb)⟩

/-- Refinement transports a controlled field bound to the same local detector.
The weights may depend on resolution, with bounded total absolute weight. -/
theorem refinedRecord_tendsto_zero {Size : ℕ → ℕ}
    (D : ∀ j, LocalDetector (Size j) Event)
    (f g : ∀ j, ℕ → Torus (Size j) → ℝ) (E : ℕ → ℝ) (M : ℝ)
    (hE0 : ∀ j, 0 ≤ E j) (hE : Tendsto E atTop (𝓝 0))
    (hw : ∀ j, (D j).recordWeight ≤ M)
    (hfg : ∀ j e, |f j ((D j).time e) ((D j).site e) -
      g j ((D j).time e) ((D j).site e)| ≤ E j) :
    Tendsto (fun j => (D j).record (f j) - (D j).record (g j)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun j => M * E j) (fun j => ?_) ?_
  · exact ((D j).record_error _ _ _ (hfg j)).trans
      (mul_le_mul_of_nonneg_right (hw j) (hE0 j))
  · simpa using hE.const_mul M


/-- Local readout of the actual pair of C19Core initial layers. The finite
detector uses a representative of its periodic site and the evolved χ. -/
theorem nativeRecord_core [NeZero N] (D : LocalDetector N Event) (h a : ℝ)
    (u v : Scalar N) :
    D.nativeRecord h a u v = ∑ e, D.weight e *
      (LeanEinstein.Stage1.InfiniteDynamics.evolve h
        (lift (prepare a (transverse u))) (lift (prepare a (transverse v))) (D.time e)).chi
        (fun j => (((D.site e) j).val : ℤ)) 1 := by
  unfold nativeRecord record launched
  apply Finset.sum_congr rfl
  intro e _
  rw [history_lift]
  have hx : wrap (N := N) (fun j => (((D.site e) j).val : ℤ)) = D.site e := by
    funext j
    simp [wrap]
  change D.weight e *
      (layers h (prepare a (transverse u)) (prepare a (transverse v)) (D.time e) (D.site e) 1 : ℂ) =
    D.weight e * (layers h (prepare a (transverse u)) (prepare a (transverse v)) (D.time e)
      (wrap (fun j => (((D.site e) j).val : ℤ))) 1 : ℂ)
  rw [hx]

end LocalDetector
end
end YoungInterference
