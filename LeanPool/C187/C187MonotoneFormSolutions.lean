/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CutoffFormResidual

/-! Solutions for increasing symmetric forms on a common weak domain. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace C187.PassB

private theorem monotone_form_difference_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : ℕ → E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ n x y, B n x y = B n y x)
    (hmono : ∀ x, Monotone (fun n => B n x x))
    (f : E →L[ℝ] ℝ) (u : ℕ → E) (hsol : ∀ n v, B n (u n) v = f v)
    {n m : ℕ} (hnm : n ≤ m) :
    B n (u n - u m) (u n - u m) ≤ f (u n) - f (u m) := by
  rw [map_sub (B n) (u n) (u m)]
  change B n (u n) (u n - u m) - B n (u m) (u n - u m) ≤ _
  simp only [map_sub, hsol]
  have h₁ : B n (u m) (u n) = f (u m) := (hsym n (u m) (u n)).trans (hsol n (u m))
  have h₂ : B n (u m) (u m) ≤ f (u m) := (hmono (u m) hnm).trans_eq (hsol m (u m))
  rw [h₁]
  linarith only [h₂]

/-- At a common coercive shift, increasing symmetric forms give strongly
convergent fixed-source weak solutions in the common base form norm. -/
theorem exists_tendsto_monotone_form_solutions {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (B : ℕ → E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ n x y, B n x y = B n y x)
    (hmono : ∀ x, Monotone (fun n => B n x x))
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ n v, c * ‖v‖ ^ 2 ≤ B n v v)
    (f : E →L[ℝ] ℝ) (u : ℕ → E) (hsol : ∀ n v, B n (u n) v = f v) :
    ∃ limit, Tendsto u atTop (𝓝 limit) := by
  have hdiff {n m : ℕ} (hnm : n ≤ m) :
      c * ‖u n - u m‖ ^ 2 ≤ f (u n) - f (u m) :=
    (hcoer n (u n - u m)).trans (monotone_form_difference_le B hsym hmono f u hsol hnm)
  have hanti : Antitone (fun n => f (u n)) := by
    intro n m hnm
    exact sub_nonneg.mp ((mul_nonneg hc.le (sq_nonneg _)).trans (hdiff hnm))
  have hlower : BddBelow (range fun n => f (u n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := (mul_nonneg hc.le (sq_nonneg ‖u n‖)).trans (hcoer n (u n))
    simpa only [hsol] using h
  have hscal := (tendsto_atTop_ciInf hanti hlower).cauchySeq
  have hu : CauchySeq u := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hscal (c * ε ^ 2) (mul_pos hc (sq_pos_of_pos hε))
    have ordered (n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) (hnm : n ≤ m) :
        dist (u n) (u m) < ε := by
      have h := hN n hn m hm
      change dist (f (u n)) (f (u m)) < c * ε ^ 2 at h
      rw [Real.dist_eq] at h
      have hsq : c * ‖u n - u m‖ ^ 2 < c * ε ^ 2 :=
        (hdiff hnm).trans_lt ((le_abs_self _).trans_lt h)
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (lt_of_mul_lt_mul_left hsq hc.le)
    refine ⟨N, fun n hn m hm => ?_⟩
    rcases le_total n m with hnm | hmn
    · exact ordered n m hn hm hnm
    · rw [dist_comm]
      exact ordered m n hm hn hmn
  exact cauchySeq_tendsto_of_complete hu

end C187.PassB
