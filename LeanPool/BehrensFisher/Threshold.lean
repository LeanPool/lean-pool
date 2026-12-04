/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import LeanPool.BehrensFisher.Defs

/- Mathematics: G. Taraldsen, "Validity of the Behrens–Fisher solution",
   arXiv:2611.06987 v2 (2026). -/

/-!
# Quantile thresholds: attainment (Taraldsen, Lemma 1)

For a finite measure `ν`, a measurable `g`, and a level `a`, put
`q = sInf {t | 0 ≤ t ∧ a ≤ ν {g ≤ t}}`.  If the set is nonempty, `q` belongs to it
(right-continuity of the distribution function).  If `ν` is a probability measure and `a < 1`,
the set is nonempty.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BehrensFisher

variable {α : Type*} [MeasurableSpace α]

/-- If `x ≤ y + c / (n + 1)` for all `n` with `c ≥ 0`, then `x ≤ y`. -/
lemma le_of_forall_le_add_div {x y c : ℝ} (h : ∀ n : ℕ, x ≤ y + c / (n + 1)) : x ≤ y := by
  by_contra hxy
  push Not at hxy
  have hpos : 0 < x - y := sub_pos.2 hxy
  by_cases hc : c ≤ 0
  · have := h 0
    have : c / ((0 : ℕ) + 1 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  push Not at hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hpos hc)
  have h1 := h n
  have h2 : 1 / ((n : ℝ) + 1) * c < x - y := (lt_div_iff₀ hc).1 hn
  have : c / ((n : ℝ) + 1) < x - y := by
    calc c / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) * c := by ring
      _ < x - y := h2
  linarith

/-- Continuity from above, in the form used twice in the proof. -/
lemma le_measure_iInter {ν : Measure α} [IsFiniteMeasure ν] {A : ℕ → Set α}
    (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A) {a : ℝ≥0∞}
    (h : ∀ n, a ≤ ν (A n)) : a ≤ ν (⋂ n, A n) := by
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hA n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  exact ge_of_tendsto ht (Eventually.of_forall h)

/-- The admissible set `{t ≥ 0 | a ≤ ν {g ≤ t}}`. -/
def admissible (ν : Measure α) (g : α → ℝ) (a : ℝ≥0∞) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ a ≤ ν {x | g x ≤ t}}

lemma sInf_admissible_nonneg (ν : Measure α) (g : α → ℝ) (a : ℝ≥0∞) :
    0 ≤ sInf (admissible ν g a) :=
  Real.sInf_nonneg fun _ ht => ht.1

lemma sInf_admissible_le {ν : Measure α} {g : α → ℝ} {a : ℝ≥0∞} {t : ℝ}
    (ht : t ∈ admissible ν g a) : sInf (admissible ν g a) ≤ t :=
  csInf_le ⟨0, fun _ hs => hs.1⟩ ht

/-- **Attainment** (Lemma 1): the infimum belongs to the admissible set when it is nonempty. -/
lemma sInf_admissible_mem {ν : Measure α} [IsFiniteMeasure ν] {g : α → ℝ} (hg : Measurable g)
    {a : ℝ≥0∞} (hne : (admissible ν g a).Nonempty) :
    sInf (admissible ν g a) ∈ admissible ν g a := by
  set q := sInf (admissible ν g a)
  refine ⟨sInf_admissible_nonneg ν g a, ?_⟩
  have hbdd : BddBelow (admissible ν g a) := ⟨0, fun _ hs => hs.1⟩
  have key : ∀ n : ℕ, a ≤ ν {x | g x ≤ q + 1 / (n + 1)} := by
    intro n
    have hlt : q < q + 1 / (n + 1) := by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]
    obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ht.2.trans (measure_mono fun x hx => le_trans hx htlt.le)
  have hset : {x | g x ≤ q} = ⋂ n : ℕ, {x | g x ≤ q + 1 / (n + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx n
      linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]
    · intro hx
      exact le_of_forall_le_add_div hx
  rw [hset]
  refine le_measure_iInter (fun n => measurableSet_le hg measurable_const) ?_ key
  intro m n hmn x hx
  simp only [mem_ofPred_eq] at hx ⊢
  refine le_trans hx ?_
  gcongr

/-- Nonemptiness: for a probability measure and a level `a < 1`. -/
lemma admissible_nonempty {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ}
    {a : ℝ≥0∞} (ha : a < 1) : (admissible ν g a).Nonempty := by
  have hmono : Monotone fun n : ℕ => {x | g x ≤ (n : ℝ)} := by
    intro m n hmn x hx
    simp only [mem_ofPred_eq] at hx ⊢
    exact le_trans hx (by exact_mod_cast hmn)
  have hU : (⋃ n : ℕ, {x | g x ≤ (n : ℝ)}) = univ := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (g x)
    exact ⟨n, hn⟩
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hU, measure_univ] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds ha)).exists
  exact ⟨n, Nat.cast_nonneg n, hn.le⟩

end BehrensFisher
