/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.Recovery

/-! # Weights, receiver coherence and the unrevealed label -/

@[expose] public section

noncomputable section

namespace C19Teleportation

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Bell
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

/-- Squared length, with no normalization assumed. -/
def weight (v : UniformCell2) : ℝ := ∑ i, Complex.normSq (v i)

/-- Input overlap, linear in the first argument. -/
def innerSpin (v u : UniformCell2) : ℂ := ∑ i, v i * conj (u i)

/-- An individual matrix element. Keeping the two arguments independent
will also test interference between different inputs. -/
def cross (v u : UniformCell2) : Coeff := fun i j => v i * conj (u j)

/-- Sum branch matrices with their original unnormalized amplitudes. -/
def unread (z y : ℂ) (v u : UniformCell2) : Coeff :=
  fun i j => ∑ a, cross (branch z y v a) (branch z y u a) i j

/-- The receiver matrix after the label-controlled rotations. -/
def delivered (z y : ℂ) (v u : UniformCell2) : Coeff :=
  fun i j => ∑ a, cross (corrected z y v a) (corrected z y u a) i j

theorem weight_scale (c : ℂ) (v : UniformCell2) :
    weight (c • v) = Complex.normSq c * weight v := by
  simp [weight, mul_add]

theorem weight_inner (v : UniformCell2) :
    innerSpin v v = (weight v : ℂ) := by
  simp [innerSpin, weight, Complex.mul_conj]

theorem weight_zero (v : UniformCell2) : weight v = 0 ↔ v = 0 := by
  simp only [weight, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    have a : ‖v 0‖ = 0 := by nlinarith [sq_nonneg ‖v 1‖]
    have b : ‖v 1‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖]
    funext i
    fin_cases i
    · exact norm_eq_zero.mp a
    · exact norm_eq_zero.mp b
  · intro h
    simp [h]

theorem turn_isometry (a : Fin 4) (v : UniformCell2) :
    weight (rotor a v) = weight v := by
  obtain ⟨e, f, g, h⟩ := turns v
  fin_cases a <;> simp [weight, Fin.sum_univ_two, e, f, g, h, add_comm]

theorem quarter {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (v : UniformCell2) (a : Fin 4) :
    weight (branch z y v a) = weight v / 4 := by
  rw [← turn_isometry a, ← corrected, correction, weight_scale]
  simp [balanced_norm hz, balanced_norm hy]
  ring

theorem all_present {z y : ℂ} (hz : balanced z) (hy : balanced y)
    {v : UniformCell2} (hv : v ≠ 0) (a : Fin 4) : branch z y v a ≠ 0 := by
  apply (weight_zero _).not.mp
  rw [quarter hz hy]
  exact div_ne_zero ((weight_zero v).not.mpr hv) (by norm_num)

theorem total_weight {z y : ℂ} (hz : balanced z) (hy : balanced y) (v : UniformCell2) :
    (∑ a, weight (branch z y v a)) = weight v := by
  simp only [quarter hz hy, Fin.sum_univ_four]
  ring

theorem pair_columns {y : ℂ} (hy : balanced y) (i j : Fin 2) :
    (∑ k, conj (pair y k j) * pair y k i) = if i = j then 1 / 2 else 0 := by
  unfold balanced at hy
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, pair, hy]

/-- Resolution of the first two indices leaves exactly the partial trace.
This step works even for resources that are neither alternating nor normalized. -/
theorem trace_rule {z : ℂ} (hz : balanced z) (T U : Triple) (i j : Fin 2) :
    (∑ a, cross (project z T a) (project z U a) i j) =
      ∑ k, ∑ l, conj (U k l j) * T k l i := by
  simp only [cross, project, mul_comm (analyze z (slice T i) _) _]
  exact parseval hz (slice U j) (slice T i)

theorem before_message {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (v u : UniformCell2) (i j : Fin 2) :
    unread z y v u i j = if i = j then innerSpin v u / 2 else 0 := by
  unfold unread branch
  rw [trace_rule hz]
  calc
    _ = ∑ k, (v k * conj (u k)) * (∑ l, conj (pair y l j) * pair y l i) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [attach, map_mul]
      ring
    _ = _ := by
      simp only [pair_columns hy, ← Finset.sum_mul, innerSpin]
      split <;> ring

theorem no_signal {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (v u : UniformCell2) (e : weight v = weight u) :
    unread z y v v = unread z y u u := by
  funext i j
  rw [before_message hz hy, before_message hz hy, weight_inner, weight_inner, e]

theorem corrected_cross {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (v u : UniformCell2) (a : Fin 4) (i j : Fin 2) :
    cross (corrected z y v a) (corrected z y u a) i j = cross v u i j / 4 := by
  rw [cross, cross, correction, correction]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_neg, starRingEnd_self_apply]
  calc
    _ = (conj z * z) * (conj y * y) * (v i * conj (u j)) := by ring
    _ = _ := by rw [hz, hy]; ring

theorem after_message {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (v u : UniformCell2) : delivered z y v u = cross v u := by
  funext i j
  simp only [delivered, corrected_cross hz hy, Fin.sum_univ_four]
  ring

end C19Teleportation
