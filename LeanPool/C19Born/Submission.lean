/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Memory
public import LeanPool.C19Born.Trials
public import LeanPool.C19Born.TauCetiComparison
public import LeanPool.C19Born.MathlibProjectionComparison
public import LeanPool.C19Born.AxQMComparison
meta import LeanPoolLinters.Challenge

/-! # Spin fractions from charge and face readings -/

challenge_pair

open LeanDirac (UniformCell2 uniformCell2Density)
open LeanEinstein.Stage1 LeanEinstein.V37Substrate
open C19Pauli C19Born C19Born.Angles Filter

public theorem problem_unique_split :
    ∀ (u : Direction), u.dot u = 1 → ∀ v p m : UniformCell2,
      Split u v p m ↔ p = filter2 u 1 v ∧ m = filter2 u (-1) v :=
  _root_.C19Born.Angles.unique_split

public theorem problem_weights_from_action :
    ∀ (L : ℕ) [NeZero L] (v : UniformCell2), v ≠ 0 → ∀ u : Direction, u.dot u = 1 →
      let θ := angle (axis v) u
      let Q := actionCharge (rest L v)
      let plus := componentCharge L v u 1
      let minus := componentCharge L v u (-1)
      0 < Q ∧ plus + minus = Q ∧
      plus / Q = Real.cos (θ / 2) ^ 2 ∧ minus / Q = Real.sin (θ / 2) ^ 2 ∧
      ∀ b : Bool, cornerShare (rest L v) b u 1 = plus / Q ∧
                  cornerShare (rest L v) b u (-1) = minus / Q :=
  _root_.C19Born.Angles.weights_from_action

public theorem problem_all_steps :
    ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
      ∀ {a b : ℂ}, 0 < Live.turn a b → ∀ c d : C3,
      let f := run h (Live.flat v a c) (Live.flat v b d)
      FreelyEvolves h f ∧ ∀ n : ℕ,
        Live.charge h (Live.read (f n)) (Live.read (f (n + 1))) =
          Live.turn a b / h * uniformCell2Density v ∧
        0 < Live.charge h (Live.read (f n)) (Live.read (f (n + 1))) ∧
        ∀ u : Direction, u.dot u = 1 →
          Live.fraction h (f n) (f (n + 1)) u 1 = Real.cos (angle (axis v) u / 2) ^ 2 ∧
          Live.fraction h (f n) (f (n + 1)) u (-1) = Real.sin (angle (axis v) u / 2) ^ 2 :=
  _root_.C19Born.Live.all_steps

public theorem problem_combined :
    ∀ (L : ℕ) [NeZero L] (u : Direction), u.dot u = 1 →
      ∃ p : C19Born.Field, ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
        ∀ {a b : ℂ}, 0 < Live.turn a b → ∀ c d : C3,
        let f := run h (Live.flat v a c) (Live.flat v b d)
        let θ := angle (axis v) u
        let Q := actionCharge (rest L v)
        FreelyEvolves h f ∧ FreelyEvolves h (run h p (Optics.pulse v)) ∧
        Optics.pair h p v = (Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2) ∧
        Optics.pair h p v = (componentCharge L v u 1 / Q, componentCharge L v u (-1) / Q) ∧
        ∀ n : ℕ, Optics.pair h p v = (Live.fraction h (f n) (f (n + 1)) u 1,
          Live.fraction h (f n) (f (n + 1)) u (-1)) :=
  _root_.C19Born.Optics.combined

public theorem problem_symmetry_iff :
    ∀ {h : ℝ} {f : ℕ → C19Born.Field}, FreelyEvolves h f → ∀ k : ℕ,
      (Memory.swap (f k) = f k ∧ Memory.swap (f (k + 1)) = f (k + 1)) ↔
      (Memory.swap (f 0) = f 0 ∧ Memory.swap (f 1) = f 1) :=
  _root_.C19Born.Memory.symmetry_iff

public theorem problem_two_contacts :
    ∀ (a d : ℝ) (b c z w t : ℂ), w ≠ 0 → t ≠ 0 →
      ∀ {read : Memory.Read}, Memory.FairLabels read →
      ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
        let p := lab a b z
        let q := lab d c w
        let f := run h (Memory.mark p t) q
        let firstOff := run h (Memory.mark p t) (lab d c 0)
        let secondOff := run h p q
        FreelyEvolves h f ∧
        (f 2).psi arm 0 ≠ (firstOff 2).psi arm 0 ∧
        (f 2).psi arm = (secondOff 2).psi arm ∧
        (f 2).chi = (secondOff 2).chi ∧
        (f 3).psi arm 0 ≠ (secondOff 3).psi arm 0 ∧
        (∀ k n, run h (f k) (f (k + 1)) n = f (k + n)) ∧
        (∀ n, strength (f n) arm 1 = strength (f n) (-arm) (-1)) ∧
        (∀ n, read f n = none) ∧ ∀ side N, Memory.counts read f side N = 0 :=
  _root_.C19Born.Memory.two_contacts

public theorem problem_equal_weights_no_wins :
    ∀ (a d : ℝ) (b c z w t : ℂ), w ≠ 0 → t ≠ 0 → ∀ sample : ℕ → ℕ,
      ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
        let p := lab a b z
        let q := lab d c w
        let f := run h (Memory.mark p t) q
        FreelyEvolves h f ∧
        (∀ r : ℝ, r ^ 2 = 1 → strength (f 1) 0 r = Complex.normSq w / 2) ∧
        0 < Complex.normSq w / 2 ∧
        (f 2).psi arm 0 ≠ (run h (Memory.mark p t) (lab d c 0) 2).psi arm 0 ∧
        (f 3).psi arm 0 ≠ (run h p q 3).psi arm 0 ∧
        (∀ n, Memory.stronger sample f n = none) ∧
        ∀ side N, Memory.counts (Memory.stronger sample) f side N = 0 :=
  _root_.C19Born.Memory.equal_weights_no_wins


open LeanDirac C19Pauli C19Born.Angles C19Born.TauCetiComparison
open scoped InnerProductSpace LinearAlgebra.Projectivization ComplexConjugate

public theorem problem_native_charge_to_ray :
    ∀ (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2),
      componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) =
      importedProbability v hv j :=
  _root_.C19Born.TauCetiComparison.native_charge_to_ray

public theorem problem_complete_probability_mass :
    ∀ (v : UniformCell2) (hv : v ≠ 0),
      ∑ j : Fin 2, importedProbability v hv j = 1 :=
  _root_.C19Born.TauCetiComparison.complete_probability_mass

public theorem problem_native_charge_range :
    ∀ (L : ℕ) [NeZero L] (v : UniformCell2)
    (_ : v ≠ 0) (j : Fin 2),
      0 ≤ componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) ∧
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) ≤ 1 :=
  _root_.C19Born.TauCetiComparison.native_charge_range

public theorem problem_native_charge_zero_iff :
    ∀ (L : ℕ) [NeZero L] (v : UniformCell2)
    (_ : v ≠ 0) (j : Fin 2),
      componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) = 0 ↔
      v j = 0 :=
  _root_.C19Born.TauCetiComparison.native_charge_zero_iff

public theorem problem_native_charge_one_iff :
    ∀ (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2),
      componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) = 1 ↔
      coordinateRay j = sourceRay v hv :=
  _root_.C19Born.TauCetiComparison.native_charge_one_iff

public theorem problem_unequal_native_ray_weights :
    ∀ (L : ℕ) [NeZero L],
      importedProbability unequalInput unequal_nonzero 0 = 9 / 25 ∧
    importedProbability unequalInput unequal_nonzero 1 = 16 / 25 ∧
    componentCharge L unequalInput (axisDir 0) (-1) / actionCharge (rest L unequalInput) =
      9 / 25 ∧
    componentCharge L unequalInput (axisDir 0) 1 / actionCharge (rest L unequalInput) =
      16 / 25 :=
  _root_.C19Born.TauCetiComparison.unequal_native_ray_weights

public theorem problem_native_ray_angle :
    ∀ (v w : UniformCell2) (hv : v ≠ 0) (hw : w ≠ 0),
      (sourceRay w hw).rayTransitionProbability (sourceRay v hv) =
      (1 + (axis v).dot (axis w)) / 2 :=
  _root_.C19Born.TauCetiComparison.native_ray_angle

public theorem problem_native_charge_to_reference_ray :
    ∀ (L : ℕ) [NeZero L]
    (v w : UniformCell2) (hv : v ≠ 0) (hw : w ≠ 0),
      componentCharge L v (axis w) 1 / actionCharge (rest L v) =
      (sourceRay w hw).rayTransitionProbability (sourceRay v hv) ∧
    componentCharge L v (axis w) (-1) / actionCharge (rest L v) =
      1 - (sourceRay w hw).rayTransitionProbability (sourceRay v hv) :=
  _root_.C19Born.TauCetiComparison.native_charge_to_reference_ray

public theorem problem_complex_reference_witness :
    ∀ (L : ℕ) [NeZero L],
      (sourceRay complexReference complex_reference_nonzero).rayTransitionProbability
        (sourceRay complexInput complex_input_nonzero) = 9 / 10 ∧
    componentCharge L complexInput (axis complexReference) 1 /
      actionCharge (rest L complexInput) = 9 / 10 ∧
    componentCharge L complexInput (axis complexReference) (-1) /
      actionCharge (rest L complexInput) = 1 / 10 :=
  _root_.C19Born.TauCetiComparison.complex_reference_witness



open LeanDirac C19Pauli C19Born.Angles C19Born.TauCetiComparison C19Born.MathlibProjectionComparison
open scoped InnerProductSpace ComplexConjugate LinearAlgebra.Projectivization

public theorem problem_positive_filter_eq :
    ∀ (v w : UniformCell2) (_ : w ≠ 0),
      readInput (filter2 (axis w) 1 v) =
      (referenceLine w).starProjection (readInput v) :=
  _root_.C19Born.MathlibProjectionComparison.positive_filter_eq

public theorem problem_negative_filter_eq :
    ∀ (v w : UniformCell2) (_ : w ≠ 0),
      readInput (filter2 (axis w) (-1) v) =
      (referenceLine w)ᗮ.starProjection (readInput v) :=
  _root_.C19Born.MathlibProjectionComparison.negative_filter_eq

public theorem problem_independent_projection_pair :
    ∀ (w : UniformCell2),
      (referenceLine w).starProjection.IsSymmetricProjection ∧
      (referenceLine w)ᗮ.starProjection.IsSymmetricProjection ∧
      ∀ v : Carrier, (referenceLine w).starProjection v +
        (referenceLine w)ᗮ.starProjection v = v :=
  _root_.C19Born.MathlibProjectionComparison.independent_projection_pair

public theorem problem_independent_norm_partition :
    ∀ (v w : UniformCell2) (_ : w ≠ 0),
      uniformCell2Density v =
      uniformCell2Density (filter2 (axis w) 1 v) +
      uniformCell2Density (filter2 (axis w) (-1) v) :=
  _root_.C19Born.MathlibProjectionComparison.independent_norm_partition

public theorem problem_native_charge_to_projector_norms :
    ∀ (L : ℕ) [NeZero L]
    (v w : UniformCell2) (_ : v ≠ 0) (_ : w ≠ 0),
      componentCharge L v (axis w) 1 / actionCharge (rest L v) =
      ‖(referenceLine w).starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2 ∧
    componentCharge L v (axis w) (-1) / actionCharge (rest L v) =
      ‖(referenceLine w)ᗮ.starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2 :=
  _root_.C19Born.MathlibProjectionComparison.native_charge_to_projector_norms

public theorem problem_independent_projector_ray_probabilities :
    ∀ (L : ℕ) [NeZero L]
    (v w : UniformCell2) (hv : v ≠ 0) (hw : w ≠ 0),
      let p := (sourceRay w hw).rayTransitionProbability (sourceRay v hv)
    let a := ‖(referenceLine w).starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2
    let b := ‖(referenceLine w)ᗮ.starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2
    a = p ∧ b = 1 - p ∧ a + b = 1 :=
  _root_.C19Born.MathlibProjectionComparison.independent_projector_ray_probabilities

public theorem problem_coordinate_native_outcomes :
    ∀ (L : ℕ) [NeZero L] (v : UniformCell2)
    (_ : v ≠ 0) (j : Fin 2),
      componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) =
      ‖(ℂ ∙ coordinateBasis j).starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2 :=
  _root_.C19Born.MathlibProjectionComparison.coordinate_native_outcomes



open LeanDirac C19Pauli C19Born.Angles C19Born.TauCetiComparison C19Born.AxQMComparison
open scoped InnerProductSpace ComplexConjugate

public theorem problem_native_measurement_projective :
    ∀ (w : UniformCell2) (hw : w ≠ 0),
      (nativeMeasurement w hw).IsProjective :=
  _root_.C19Born.AxQMComparison.native_measurement_projective

public theorem problem_positive_measurement_filter :
    ∀ (v w : UniformCell2) (hw : w ≠ 0),
      (nativeMeasurement w hw).op 0 (readInput v) =
      readInput (filter2 (axis w) 1 v) :=
  _root_.C19Born.AxQMComparison.positive_measurement_filter

public theorem problem_negative_measurement_filter :
    ∀ (v w : UniformCell2) (hw : w ≠ 0),
      (nativeMeasurement w hw).op 1 (readInput v) =
      readInput (filter2 (axis w) (-1) v) :=
  _root_.C19Born.AxQMComparison.negative_measurement_filter

public theorem problem_native_charge_to_measurement :
    ∀ (L : ℕ) [NeZero L]
    (v w : UniformCell2) (hv : v ≠ 0) (hw : w ≠ 0),
      componentCharge L v (axis w) 1 / actionCharge (rest L v) =
      (nativeMeasurement w hw).bornProb (pureRead v hv).toState 0 ∧
    componentCharge L v (axis w) (-1) / actionCharge (rest L v) =
      (nativeMeasurement w hw).bornProb (pureRead v hv).toState 1 :=
  _root_.C19Born.AxQMComparison.native_charge_to_measurement

public theorem problem_independent_unequal_measurement_witness :
    ∀ (L : ℕ) [NeZero L],
      (nativeMeasurement complexReference complex_reference_nonzero).bornProb
      (pureRead complexInput complex_input_nonzero).toState 0 = 9 / 10 ∧
    (nativeMeasurement complexReference complex_reference_nonzero).bornProb
      (pureRead complexInput complex_input_nonzero).toState 1 = 1 / 10 :=
  _root_.C19Born.AxQMComparison.independent_unequal_measurement_witness
