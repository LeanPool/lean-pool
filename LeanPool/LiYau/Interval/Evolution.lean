/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Cosine

/-! # Exact heat evolution in the form domain and the integrated equation -/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ContDiff

namespace LiYau.Interval
noncomputable section

/-- The heat decay factor associated with a cosine eigenmode. -/
def decay (n : ℕ) (t : ℝ) := exp (-rate n * t)
/-- The time-evolved cosine eigenmode. -/
def wave (n : ℕ) (t : ℝ) (x : X) := decay n t * cosine n x

lemma decay_add (n : ℕ) (s t : ℝ) : decay n (s+t) = decay n s * decay n t := by
  unfold decay
  rw [mul_add,exp_add]

theorem wave_initial (n : ℕ) (x : X) : wave n 0 x = cosine n x := by simp [wave,decay]

lemma decay_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (decay n) (-rate n * decay n t) t := by
  unfold decay
  convert ((hasDerivAt_id' t).const_mul (-rate n)).exp using 1
  ring

theorem wave_deriv (n : ℕ) (t : ℝ) (x : X) :
    HasDerivAt (fun s => wave n s x) (-rate n * wave n t x) t := by
  simpa only [wave,mul_assoc] using (decay_deriv n t).mul_const (cosine n x)

theorem wave_weak (n : ℕ) {I : Set ℝ} {U : Set X} (hi : MeasurableSet I)
    (hu : MeasurableSet U) : form.Weak I U (wave n) := by
  have hc : Continuous (fun q : ℝ × X => wave n q.1 q.2) := by
    unfold wave decay cosine
    fun_prop
  refine ⟨hc.measurable.indicator (hi.prod hu),?_⟩
  intro J hj _ _ V _ _ _
  let f := fun t => decay n t • mode n
  have hf : ContDiff ℝ ∞ f := by unfold f decay; fun_prop
  refine ⟨J.indicator f,⟨?_,?_⟩,?_⟩
  · apply (memLp_indicator_iff_restrict hj.measurableSet.nullMeasurableSet).mpr
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by simpa using hj.measure_lt_top⟩
    obtain ⟨C,hC⟩ := hj.exists_bound_of_continuousOn hf.continuous.continuousOn
    exact MemLp.of_bound (f := f) (by
      have h : Continuous (decay n) := by unfold decay; fun_prop
      exact h.aestronglyMeasurable.smul aestronglyMeasurable_const) C
      ((ae_restrict_mem hj.measurableSet).mono hC)
  · refine Eventually.of_forall fun t ht => ?_
    rw [indicator_of_mem ht]
    unfold f
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (decay n t) (form.j (mode n)),mode_value n] with x hx he
    intro _
    rw [hx,Pi.smul_apply,smul_eq_mul,he]
    rfl
  have he : form.Equation J V f := by
    apply FormData.equation_of_slice hf hj
    intro t _ φ _
    have hd : deriv f t = (-rate n * decay n t) • mode n :=
      ((decay_deriv n t).smul_const (mode n)).deriv
    rw [hd,map_smul,smul_eq_mul]
    unfold f
    rw [map_smul]
    change _ + decay n t * form.energy (mode n) φ = 0
    rw [mode_eigen]
    ring
  exact he.indicator_window Subset.rfl Subset.rfl

theorem finite_heat_weak (S : Finset ℕ) (a : ℕ → ℝ) {I : Set ℝ} {U : Set X}
    (hi : MeasurableSet I) (hu : MeasurableSet U) :
    form.Weak I U (fun t x => ∑ n ∈ S, a n * wave n t x) := by
  induction S using Finset.induction_on with
  | empty => simpa using dirichlet.weak_const 0 hi hu
  | @insert n S hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact ((wave_weak n hi hu).smul (a n)).add ih

end
end LiYau.Interval
