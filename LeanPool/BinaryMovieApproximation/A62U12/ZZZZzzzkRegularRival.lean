/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzdReverseBudget

/-! Supports the binary-movie formalization, beginning with `dust`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
/-- Off-diagonal refresh rate proportional to the destination’s stationary weight. -/
def dust (t : ℝ) (i j : X) := if i=j then 0 else |t| *C.π j
theorem dust_nonneg (t : ℝ) (i j : X) : 0≤dust C t i j := by
  unfold dust;split <;> first | exact le_rfl | exact mul_nonneg (abs_nonneg _) (C.positive _).le
theorem dust_balance (t : ℝ) (i j : X) : C.π i*dust C t i j=C.π j*dust C t j i := by
  by_cases h : i=j
  · subst j;rfl
  · simp [dust,h,Ne.symm h];ring
/-- Add symmetric-in-flux refresh transitions to a rival without changing its stationary
weights. -/
def smoothRival (t : ℝ) : Rival X where
  π:=C.π
  rate i j:=C.rate i j+dust C t i j
  positive:=C.positive
  norm:=C.norm
  nonneg i j:=add_nonneg (C.nonneg ..) (dust_nonneg C t ..)
  loop i:=by simp [dust,C.loop]
  live i:=(C.live i).trans_le (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right
    (dust_nonneg C t i j))
  reciprocal i j h:=by
    by_cases s : 0<C.rate i j
    · exact add_pos_of_pos_of_nonneg (C.reciprocal i j s) (dust_nonneg C t ..)
    · have z:=(not_lt.mp s).antisymm (C.nonneg ..)
      rw [z,zero_add] at h
      have eq:=dust_balance C t i j
      have pos:=mul_pos (C.positive i) h
      rw [eq] at pos
      exact add_pos_of_nonneg_of_pos (C.nonneg ..) (pos_of_mul_pos_right pos (C.positive _).le)
  stationary i:=by simp only [mul_add,Finset.sum_add_distrib,
      C.stationary i];congr 1;exact Finset.sum_congr rfl (fun j _ => dust_balance C t i j)
theorem smooth_zero : smoothRival C 0=C := by cases C;simp [smoothRival,dust]
theorem smooth_rate_positive {t : ℝ} (ht : 0 < t) {i j : X} (hij : i ≠ j) :
    0<(smoothRival C t).rate i j := by
  change 0<C.rate i j+dust C t i j
  exact add_pos_of_nonneg_of_pos (C.nonneg
    ..) (by simp [dust,hij,abs_of_pos ht,mul_pos ht (C.positive _)])
theorem smooth_peak (t Λ : ℝ) (peak : ∀ i,
    exits C i ≤ Λ) (i : X) : exits (smoothRival C t) i≤Λ+|t| := by
  have h (j : X) : dust C t i j≤|t| *C.π j := by
    unfold dust;split <;> first | exact le_rfl | exact mul_nonneg (abs_nonneg _) (C.positive _).le
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  rw [←Finset.mul_sum,C.norm,mul_one] at s
  simpa [exits,smoothRival,Finset.sum_add_distrib] using add_le_add (peak i) s
theorem smooth_rate_cont (i j : X) : Continuous (fun t => (smoothRival C t).rate i j) := by
  change Continuous (fun t => C.rate i j + dust C t i j)
  by_cases h : i = j
  · have h₀ : Continuous (fun _ : ℝ => C.rate i j + 0) := continuous_const
    simpa only [dust, ite_eq_left h] using h₀
  · have h₁ : Continuous (fun t : ℝ => C.rate i j + |t| * C.π j) := by fun_prop
    simpa only [dust, ite_eq_right h] using h₁
theorem smooth_entropy_cont : ContinuousAt (fun t => dissipation (smoothRival C t)) 0 := by
  unfold dissipation
  apply tendsto_finsetSum;intro i _
  apply tendsto_finsetSum;intro j _
  have cont (i j : X) : Continuous (fun t => flux (smoothRival C t) i j) :=
    continuous_const.mul (smooth_rate_cont C i j)
  by_cases pos : 0<C.rate i j
  · have hi : 0<flux (smoothRival C 0) i j:=by rw [smooth_zero];exact mul_pos (C.positive i) pos
    have hj : 0<flux (smoothRival C 0) j i := by
      rw [smooth_zero]
      exact mul_pos (C.positive j) (C.reciprocal _ _ pos)
    exact (cont i j).continuousAt.mul (((cont i j).continuousAt.div
      (cont j i).continuousAt hj.ne').log (div_pos hi hj).ne')
  · have z:=(not_lt.mp pos).antisymm (C.nonneg ..)
    have z':=(not_lt.mp fun h => pos (C.reciprocal _ _ h)).antisymm (C.nonneg ..)
    have eq (t : ℝ) : flux (smoothRival C t) i j=flux (smoothRival C t) j i := by
      simpa [flux,smoothRival,z,z'] using dust_balance C t i j
    have zz (t : ℝ) : flux (smoothRival C t) i j*Real.log (flux (smoothRival C t) i j/flux
      (smoothRival C t) j i)=0 := by
      rw [eq];by_cases h : flux (smoothRival C t) j i=0 <;> simp [h]
    simp_rw [zz];exact continuousAt_const
/-- Move the gate weight toward one by smoothing with `|t|`. -/
def wet (t x : ℝ) := (x+|t|)/(1+|t|)
theorem wet_bounds (t x : ℝ) (h : x ∈ Icc 0 1) : wet t x∈Icc 0 1 := by
  unfold wet
  exact ⟨div_nonneg (add_nonneg h.1 (abs_nonneg _))
    (by positivity),(div_le_one (by positivity)).mpr (add_le_add_left h.2 _)⟩
theorem wet_pos {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : 0<wet t x := div_pos
    (add_pos_of_nonneg_of_pos hx (abs_pos.mpr ht.ne')) (by positivity)
theorem wet_cont (x : ℝ) : Continuous (fun t => wet t x) :=
  (continuous_const.add continuous_abs).div (continuous_const.add continuous_abs) (fun _
    => by positivity)
end A62U12.Ideal
