/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.Expansion

/-! # A converse for arbitrary resources and failure for product pairs -/

@[expose] public section

noncomputable section

namespace C19Teleportation

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Bell
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

/-- Contract against the unturned alternative with an arbitrary shared pair. -/
def idle (z : ℂ) (R : Coeff) (v : UniformCell2) : UniformCell2 :=
  project z (attach v R) 0

theorem idle_entry (z : ℂ) (R : Coeff) (v : UniformCell2) (k : Fin 2) :
    idle z R v k = conj z * (v 0 * R 1 k - v 1 * R 0 k) :=
  (coefficients z (slice (attach v R) k)).1

/-- Recovering the input on the two coordinate columns forces every entry
of the resource. The readout scale must be nonzero. -/
theorem test_columns {z : ℂ} (hz : z ≠ 0) (R : Coeff) (y : ℂ)
    (a : idle z R ![1, 0] = (-(conj z * y)) • (![1, 0] : UniformCell2))
    (b : idle z R ![0, 1] = (-(conj z * y)) • (![0, 1] : UniformCell2)) :
    R = pair y := by
  have nz : conj z ≠ 0 := by simpa using hz
  have a0 := congrFun a 0
  have a1 := congrFun a 1
  have b0 := congrFun b 0
  have b1 := congrFun b 1
  simp [idle_entry, nz] at a0 a1 b0 b1
  funext i j
  apply mul_left_cancel₀ nz
  fin_cases i <;> fin_cases j <;> simp [pair, a0, a1, b0, b1]

theorem resource_converse {z : ℂ} (hz : z ≠ 0) (R : Coeff) (y : ℂ) :
    (∀ v, idle z R v = (-(conj z * y)) • v) ↔ R = pair y := by
  constructor
  · intro h
    exact test_columns hz R y (h _) (h _)
  · rintro rfl v
    exact (four_columns z y v).1

/-- Determinant of a pair table in the two spin coordinates. -/
def detPair (R : Coeff) : ℂ := R 0 0 * R 1 1 - R 0 1 * R 1 0

/-- An uncorrelated pair. -/
def productPair (u v : UniformCell2) : Coeff := fun i j => u i * v j

theorem product_det (u v : UniformCell2) : detPair (productPair u v) = 0 := by
  unfold detPair productPair
  ring

theorem pair_det (y : ℂ) : detPair (pair y) = y ^ 2 := by
  simp [detPair, pair, sq]

theorem nonproduct {y : ℂ} (hy : balanced y) (u v : UniformCell2) :
    pair y ≠ productPair u v := by
  intro e
  have h := congrArg detPair e
  rw [pair_det, product_det] at h
  exact pow_ne_zero 2 (balanced_nonzero hy) h

/-- The alternating product of two columns. -/
def wedge (v u : UniformCell2) : ℂ := v 0 * u 1 - v 1 * u 0

theorem area_transfer (z : ℂ) (R : Coeff) (v u : UniformCell2) :
    wedge (idle z R v) (idle z R u) = conj z ^ 2 * detPair R * wedge v u := by
  simp only [wedge, idle_entry, detPair]
  ring

theorem idle_injective {z : ℂ} (hz : z ≠ 0) {R : Coeff} (hr : detPair R ≠ 0) :
    Function.Injective (idle z R) := by
  intro v u e
  have nz : conj z ^ 2 * detPair R ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by simpa using hz)) hr
  have h (w : UniformCell2) : wedge v w = wedge u w := by
    apply mul_left_cancel₀ nz
    rw [← area_transfer, ← area_transfer, e]
  funext i
  fin_cases i
  · simpa [wedge] using h ![0, 1]
  · simpa [wedge] using h ![1, 0]

/-- If the determinant vanishes, exhibit a lost input even when the first
column vanishes. -/
theorem lost_direction (z : ℂ) {R : Coeff} (hr : detPair R = 0) :
    ∃ v : UniformCell2, v ≠ 0 ∧ idle z R v = 0 := by
  by_cases h : R 0 0 = 0 ∧ R 1 0 = 0
  · by_cases g : R 0 1 = 0 ∧ R 1 1 = 0
    · refine ⟨![1, 0], fun e => ?_, ?_⟩
      · simpa using congrFun e 0
      · funext i
        fin_cases i <;> simp [idle_entry, h, g]
    refine ⟨![R 0 1, R 1 1], fun e => g ?_, ?_⟩
    · exact ⟨congrFun e 0, congrFun e 1⟩
    · funext i
      fin_cases i
      · simp [idle_entry, h]
      · rw [idle_entry]
        change conj z * (R 0 1 * R 1 1 - R 1 1 * R 0 1) = 0
        ring
  refine ⟨![R 0 0, R 1 0], fun e => h ?_, ?_⟩
  · exact ⟨congrFun e 0, congrFun e 1⟩
  · funext i
    fin_cases i
    · simp [idle_entry, mul_comm]
    · change _ = (0 : ℂ)
      rw [idle_entry]
      change conj z * (R 0 0 * R 1 1 - R 1 0 * R 0 1) = 0
      rw [mul_comm (R 1 0)]
      exact mul_eq_zero_of_right _ hr

theorem recoverable_iff {z : ℂ} (hz : z ≠ 0) (R : Coeff) :
    Function.Injective (idle z R) ↔ detPair R ≠ 0 := by
  refine ⟨fun h e => ?_, idle_injective hz⟩
  obtain ⟨v, hv, he⟩ := lost_direction z e
  apply hv
  apply h
  rw [he]
  funext i
  simp [idle_entry]

theorem product_impossible (z : ℂ) (u v : UniformCell2)
    (D : UniformCell2 → UniformCell2) :
    ¬ ∀ w, D (idle z (productPair u v) w) = w := by
  intro h
  obtain ⟨w, hw, e⟩ := lost_direction z (product_det u v)
  have a : idle z (productPair u v) 0 = 0 := by
    funext i
    simp [idle_entry]
  exact hw ((h w).symm.trans ((congrArg D (e.trans a.symm)).trans (h 0)))

end C19Teleportation
