/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzjTwoPhysicalLaws

/-! Rational observations suffice to identify each succeeding switch
in either direction, clipped at the end of the observed window. -/

@[expose] public section
noncomputable section


namespace A62U12.Ideal
open MeasureTheory Set Real
/-- Return an admissible rational hit of the color, or the horizon as sentinel. -/
def probe (R a : ℝ) (m : Film) (b : Bool) (q : ℚ) : ℝ :=
  if 0≤(q:ℝ) ∧ (q:ℝ)<R ∧ a<(q:ℝ) ∧ m q=b then q else R
/-- Infimum of admissible rational probes for the next occurrence of the chosen color. -/
def seek (R a : ℝ) (m : Film) (b : Bool) : ℝ := ⨅ q : ℚ,probe R a m b q
theorem seek_meas {X : Type*} [MeasurableSpace X] (R : ℝ) {a : X → ℝ} {m : X → Film}
    (ma : Measurable a) (mm : Measurable m) (b : Bool) : Measurable (fun x => seek R (a x)
      (m x) b) := by
  apply Measurable.iInf;intro q
  apply Measurable.ite _ measurable_const measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((measurableSet_lt ma
    measurable_const).inter
    (measurableSet_eq_fun ((measurable_pi_apply (q:ℝ)).comp mm) measurable_const)))
theorem seek_step {R a d e : ℝ} {m : Film} {b : Bool}
    (hR : 0 ≤ R) (ha : 0 ≤ a) (ad : a < d) (de : d < e)
    (absent : ∀ t, a < t → t < d → m t ≠ b) (present : ∀ t, d < t → t < e → m t = b) :
    seek R (min R a) m b=min R d := by
  have lb : BddBelow (Set.range (probe R (min R a) m b)) := by
    refine ⟨0,?_⟩;rintro _ ⟨q,rfl⟩;unfold probe;split <;> grind
  apply le_antisymm
  · apply le_of_forall_gt;intro x hx
    by_cases h : d<R
    · rw [min_eq_right h.le] at hx
      obtain ⟨q,hq,up⟩ := exists_rat_btwn (lt_min h (lt_min de hx))
      have pr : probe R (min R a) m b q=(q:ℝ) := by
        apply ite_eq_left;exact ⟨by linarith,up.trans_le (min_le_left ..),
            (min_le_right R a).trans_lt (ad.trans hq),
            present q hq (up.trans_le ((min_le_right ..).trans (min_le_left ..)))⟩
      exact (ciInf_le lb q).trans_lt (pr ▸ (up.trans_le ((min_le_right ..).trans
        (min_le_right ..))))
    · rw [min_eq_left (le_of_not_gt h)] at hx
      refine (ciInf_le lb (-1:ℚ)).trans_lt ?_;norm_num [probe];exact hx
  · apply le_ciInf;intro q;unfold probe
    split_ifs with h
    · have aq : a < (q : ℝ) := by
        rcases min_lt_iff.mp h.2.2.1 with hr | ar
        · exact False.elim ((not_lt_of_ge hr.le) h.2.1)
        · exact ar
      exact (min_le_right R d).trans (le_of_not_gt (fun lt => absent _ aq lt h.2.2.2))
    · exact min_le_left ..
/-- Decode successive alternating color boundaries starting from time zero. -/
def layer (R : ℝ) (m : Film) : ℕ→ℝ
  | 0 => 0
  | n+1 => seek R (layer R m n) m (on false (n+1:ℕ))
theorem layer_meas (R : ℝ) (n : ℕ) : Measurable (fun m => layer R m n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact seek_meas R ih measurable_id _
theorem layer_local (R : ℝ) {f g : Film} (h : ∀ t,
    0 ≤ t → t < R → f t = g t) (n : ℕ) : layer R f n=layer R g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [layer,ih,seek];congr 1;funext q
    by_cases l : 0≤(q:ℝ); · by_cases r : (q:ℝ)<R <;> simp [probe,l,r,h]
    · simp [probe,l]
theorem on_next (b : Bool) (i : ℤ) : on b (i+1)=!(on b i) := by
  have toggles (n : ℤ) : decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  cases b
  · simpa [on, slot] using toggles i
  · simpa [on, slot, add_assoc, add_left_comm, add_comm] using toggles (i + 1)
end A62U12.Ideal
