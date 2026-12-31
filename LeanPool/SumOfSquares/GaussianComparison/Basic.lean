/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import TauCeti.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite Gaussian processes

A centered Gaussian process indexed by a finite set `T` is given here by vectors `φ t ∈ ℝ^P`:
`G_t = ⟨φ t, g⟩` for a standard Gaussian vector `g` with law `gaussianPi P = N(0, 1)^P`. Every
finite centered Gaussian process has such a representation, and independent copies and
symmetries of a process are then copies and coordinate permutations of `g`.

* `ProbabilityTheory.gaussianPi P`: the standard Gaussian measure `N(0, 1)^P` on `ℝ^P`.
* `ProbabilityTheory.gaussDist φ s t = (E (G_s - G_t)²)^{1/2} = ‖φ s - φ t‖`, the canonical
  distance of the process, and its square `gaussDistSq` (a variance proxy).
* `ProbabilityTheory.gaussBall φ c r`: the closed ball of radius `r` around `c` for `gaussDist`.
* `ProbabilityTheory.expMax φ S = E max_{t ∈ S} G_t` for a nonempty finite `S`, and `0` for
  `S = ∅`.

The basic facts: the coordinates `g_l` have finite moments of every order
(`ProbabilityTheory.memLp_eval_gaussianPi`), `g_l` and `⟨v, g⟩` have mean `0`, maxima of finitely
many affine functions of `g` are integrable, and `expMax` is nonnegative and monotone in `S`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset Matrix
open scoped NNReal ENNReal

/-- The standard Gaussian measure `N(0, 1)^P` on `ℝ^P`. -/
noncomputable def gaussianPi (P : Type*) [Fintype P] : Measure (P → ℝ) :=
  Measure.pi fun _ : P ↦ gaussianReal 0 1

instance (P : Type*) [Fintype P] : IsProbabilityMeasure (gaussianPi P) := by
  unfold gaussianPi
  infer_instance

variable {T P : Type*} [Fintype P]

/-- The squared canonical distance `E (G_s - G_t)² = ‖φ s - φ t‖²` of the Gaussian process
`G_t = ⟨φ t, g⟩`, as a variance proxy. -/
noncomputable def gaussDistSq (φ : T → P → ℝ) (s t : T) : ℝ≥0 :=
  ⟨∑ l, (φ s l - φ t l) ^ 2, sum_nonneg fun _ _ ↦ sq_nonneg _⟩

/-- The canonical distance `(E (G_s - G_t)²)^{1/2} = ‖φ s - φ t‖` of the Gaussian process
`G_t = ⟨φ t, g⟩`. -/
noncomputable def gaussDist (φ : T → P → ℝ) (s t : T) : ℝ := √(gaussDistSq φ s t : ℝ)

/-- The closed ball `{t : gaussDist φ c t ≤ r}`. -/
noncomputable def gaussBall [Fintype T] (φ : T → P → ℝ) (c : T) (r : ℝ) : Finset T :=
  univ.filter fun t ↦ gaussDist φ c t ≤ r

/-- The expected maximum `E max_{t ∈ S} ⟨φ t, g⟩` of the Gaussian process over a nonempty `S`,
and `0` over the empty set. -/
noncomputable def expMax (φ : T → P → ℝ) (S : Finset T) : ℝ :=
  if h : S.Nonempty then ∫ g, S.sup' h (fun t ↦ φ t ⬝ᵥ g) ∂gaussianPi P else 0

private theorem coe_gaussDistSq (φ : T → P → ℝ) (s t : T) :
    (gaussDistSq φ s t : ℝ) = ∑ l, (φ s l - φ t l) ^ 2 :=
  rfl

theorem gaussDist_self (φ : T → P → ℝ) (t : T) : gaussDist φ t t = 0 := by
  simp [gaussDist, coe_gaussDistSq]

theorem gaussDist_comm (φ : T → P → ℝ) (s t : T) : gaussDist φ s t = gaussDist φ t s := by
  simp only [gaussDist, coe_gaussDistSq]
  congr 1
  exact sum_congr rfl fun l _ ↦ by ring

theorem gaussDist_nonneg (φ : T → P → ℝ) (s t : T) : 0 ≤ gaussDist φ s t :=
  Real.sqrt_nonneg _

/-- The canonical distance is the Euclidean distance of the vectors `φ s` and `φ t`. -/
private theorem gaussDist_eq_dist (φ : T → P → ℝ) (s t : T) :
    gaussDist φ s t = dist (WithLp.toLp 2 (φ s) : EuclideanSpace ℝ P) (WithLp.toLp 2 (φ t)) := by
  simp [gaussDist, coe_gaussDistSq, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

theorem gaussDist_triangle (φ : T → P → ℝ) (s t u : T) :
    gaussDist φ s u ≤ gaussDist φ s t + gaussDist φ t u := by
  simp only [gaussDist_eq_dist]
  exact dist_triangle _ _ _

theorem sq_gaussDist (φ : T → P → ℝ) (s t : T) :
    gaussDist φ s t ^ 2 = (gaussDistSq φ s t : ℝ) :=
  Real.sq_sqrt (gaussDistSq φ s t).val_nonneg

theorem mem_gaussBall [Fintype T] {φ : T → P → ℝ} {c t : T} {r : ℝ} :
    t ∈ gaussBall φ c r ↔ gaussDist φ c t ≤ r := by
  simp [gaussBall]

theorem mem_gaussBall_self [Fintype T] (φ : T → P → ℝ) (c : T) {r : ℝ} (hr : 0 ≤ r) :
    c ∈ gaussBall φ c r := by
  rwa [mem_gaussBall, gaussDist_self]

/-- A coordinate `g_l` of `g ~ N(0, 1)^P` has finite moments of every order `p < ∞`. -/
theorem memLp_eval_gaussianPi (l : P) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun g : P → ℝ ↦ g l) p (gaussianPi P) := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) p hp
  rw [← (measurePreserving_eval (fun _ : P ↦ gaussianReal 0 1) l).map_eq] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply l).aemeasurable).1 h

/-- A coordinate `g_l` of `g ~ N(0, 1)^P` is integrable. -/
theorem integrable_eval_gaussianPi (l : P) :
    Integrable (fun g : P → ℝ ↦ g l) (gaussianPi P) :=
  memLp_one_iff_integrable.1 (memLp_eval_gaussianPi l 1 ENNReal.one_ne_top)

/-- `E g_l = 0` for `g ~ N(0, 1)^P`. -/
theorem integral_eval_gaussianPi (l : P) : ∫ g : P → ℝ, g l ∂gaussianPi P = 0 := by
  have h := integral_map (μ := gaussianPi P) (f := fun x : ℝ ↦ x) (measurePreserving_eval
    (fun _ : P ↦ gaussianReal 0 1) l).measurable.aemeasurable aestronglyMeasurable_id
  rw [gaussianPi, (measurePreserving_eval _ l).map_eq, integral_id_gaussianReal] at h
  exact h.symm

/-- `⟨v, g⟩` is integrable under `N(0, 1)^P`. -/
theorem integrable_dotProduct (v : P → ℝ) : Integrable (fun g ↦ v ⬝ᵥ g) (gaussianPi P) := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun l _ ↦ (integrable_eval_gaussianPi l).const_mul _

/-- `E ⟨v, g⟩ = 0`. -/
theorem integral_dotProduct (v : P → ℝ) : ∫ g, v ⬝ᵥ g ∂gaussianPi P = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun l _ ↦ (integrable_eval_gaussianPi l).const_mul _]
  exact sum_eq_zero fun l _ ↦ by rw [integral_const_mul, integral_eval_gaussianPi, mul_zero]

/-- The maximum of finitely many affine functions `aᵢ + ⟨φ i, g⟩` is integrable under
`N(0, 1)^P`. -/
theorem integrable_sup' {I : Type*} (S : Finset I) (hS : S.Nonempty) (a : I → ℝ)
    (φ : I → P → ℝ) :
    Integrable (fun g ↦ S.sup' hS fun i ↦ a i + φ i ⬝ᵥ g) (gaussianPi P) := by
  have h : (fun g ↦ S.sup' hS fun i ↦ a i + φ i ⬝ᵥ g) =
      S.sup' hS fun i g ↦ a i + φ i ⬝ᵥ g := by
    ext g
    rw [Finset.sup'_apply]
  rw [h]
  exact sup'_induction (p := fun f ↦ Integrable f (gaussianPi P)) hS _
    (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun i _ ↦
    (integrable_const _).add (integrable_dotProduct _)

/-- `E max_{t ∈ S} G_t ≥ 0`, since it is at least `E G_t = 0`. -/
theorem expMax_nonneg (φ : T → P → ℝ) (S : Finset T) : 0 ≤ expMax φ S := by
  unfold expMax
  split_ifs with hS
  · obtain ⟨t, ht⟩ := hS
    rw [← integral_dotProduct (φ t)]
    refine integral_mono (integrable_dotProduct _) ?_ fun g ↦ le_sup' (fun t ↦ φ t ⬝ᵥ g) ht
    simpa using integrable_sup' S ⟨t, ht⟩ 0 φ
  · exact le_rfl

/-- `E max_{t ∈ S} G_t` is monotone in a nonempty `S`. -/
theorem expMax_mono (φ : T → P → ℝ) {S S' : Finset T} (hS : S.Nonempty) (h : S ⊆ S') :
    expMax φ S ≤ expMax φ S' := by
  rw [expMax, expMax, dite_eq_left hS, dite_eq_left (hS.mono h)]
  refine integral_mono (by simpa using integrable_sup' S hS 0 φ)
    (by simpa using integrable_sup' S' (hS.mono h) 0 φ) fun g ↦ ?_
  exact sup'_mono _ h hS

end ProbabilityTheory
