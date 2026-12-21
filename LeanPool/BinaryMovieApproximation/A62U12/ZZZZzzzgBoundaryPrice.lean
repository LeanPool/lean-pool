/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzfTransientEntropy

/-! Supports the binary-movie formalization, beginning with `entering_cap`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
omit [DecidableEq X] in
theorem entering_cap (Λ : ℝ) (hΛ : ∀ i, exits C i ≤ Λ) (i : Inside b) :
    entering C b i≤C.π i*Λ := by
  have le : entering C b i≤∑ j,flux C j i := Finset.sum_le_sum fun j _ => by
    split <;> first | exact le_rfl | exact mul_nonneg (C.positive _).le (C.nonneg ..)
  have eq : (∑ j,flux C j i)=C.π i*exits C i := by
    rw [exits,Finset.mul_sum];exact (C.stationary i).symm
  exact le.trans (eq ▸ mul_le_mul_of_nonneg_left (hΛ i) (C.positive i).le)
omit [DecidableEq X] in
theorem boundary_minorant (p : Inside b → ℝ) (hp : ∀ i, 0 < p i) (i : Inside b) (e : X)
    (t Λ : ℝ) (hΛ : 0 < Λ) :
    -edgeLeak C b p i e ≤
      (if b e then 0 else flux C e i) * (Real.exp (-t) / Λ) +
        (t + Real.log Λ) * (p i * (if b e then 0 else C.rate i e)) := by
  cases he : b e
  case true => simp [he, edgeLeak]
  case false =>
    simp only [he, edgeLeak, Bool.false_eq_true, ite_false]
    by_cases h : 0 < C.rate i e
    · have hv := C.reciprocal _ _ h
      let A := p i * C.rate i e; let D := flux C e i
      have ha : 0 < A := mul_pos (hp i) h
      have hd : 0 < D := mul_pos (C.positive _) hv
      have hh := A62U12.entropy_minorant ha (mul_pos hd (div_pos (Real.exp_pos (-t)) hΛ))
      have lg :
        Real.log (A / (D * (Real.exp (-t) / Λ))) =
          affinityQ C i e + relLog C b p i + t + Real.log Λ := by
        simp only [Real.log_div ha.ne' (mul_pos hd (div_pos (Real.exp_pos _) hΛ)).ne',
          Real.log_mul hd.ne' (div_pos (Real.exp_pos _) hΛ).ne',
          Real.log_div (Real.exp_pos _).ne' hΛ.ne', Real.log_exp]
        simp only [affinityQ, relLog, A, D, flux,
          Real.log_div (mul_pos (C.positive _) h).ne' (mul_pos (C.positive _) hv).ne',
          Real.log_mul (C.positive _).ne' h.ne', Real.log_mul (C.positive _).ne' hv.ne',
          Real.log_div (hp _).ne' (C.positive _).ne', Real.log_mul (hp _).ne' h.ne'];
        ring
      change A - D * (Real.exp (-t) / Λ) ≤ A * Real.log (A / (D * (Real.exp (-t) / Λ))) at hh
      rw [lg] at hh
      change -(A * _) ≤ D * (Real.exp (-t) / Λ) + (t + Real.log Λ) * A
      linarith only [hh, ha]
    · have z := (not_lt.mp h).antisymm (C.nonneg ..)
      suffices c195SimpTarget : 0 ≤ flux C e ↑i * (Real.exp (-t) / Λ) by
        simpa [z] using c195SimpTarget
      exact
        mul_nonneg (mul_nonneg (C.positive _).le (C.nonneg ..))
          (div_nonneg (Real.exp_pos _).le hΛ.le)
variable (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
local notation "P" => palmPass C b g hg
theorem negative_leaks (t Λ : ℝ) (hΛ : 0 < Λ) (peak : ∀ i, exits C i ≤ Λ)
    (hp : ∀ i, 0 < ageRow P t i) :
    -(∑ i, ∑ e, edgeLeak C b (ageRow P t) i e) ≤
      Real.exp (-t) + (t + Real.log Λ) * successDensity P (fun _ _ => 1) t := by
  let p := ageRow P t
  have h :=
    Finset.sum_le_sum (s := Finset.univ)
      (fun (i : Inside b) _ =>
        Finset.sum_le_sum (s := Finset.univ)
          (fun e _ => boundary_minorant C b p hp i e t Λ hΛ))
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum] at h
  have he : (∑ i : Inside b, entering C b i) ≤ Λ := by
    have h1 :=
      Finset.sum_le_sum (s := Finset.univ) (fun (i : Inside b) _ => entering_cap C b Λ peak i)
    rw [← Finset.sum_mul] at h1
    have nn : 0 ≤ ∑ j, if b j then 0 else C.π j :=
      Finset.sum_nonneg fun j _ => by
        split <;>
          first
          | exact le_rfl
          | exact (C.positive _).le
    have m : (∑ i : Inside b, C.π i) ≤ 1 := by linarith [C.norm, palette_sum b C.π]
    exact h1.trans (mul_le_of_le_one_left hΛ.le m)
  have h2 := mul_le_mul_of_nonneg_right he (div_nonneg (Real.exp_pos (-t)).le hΛ.le)
  have eq : Λ * (Real.exp (-t) / Λ) = Real.exp (-t) := by field_simp
  rw [eq] at h2
  apply h.trans; apply add_le_add h2
  apply le_of_eq; congr 1
  simp only [successDensity, mul_one, ← Finset.mul_sum]; rfl
end A62U12.Ideal
