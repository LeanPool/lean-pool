/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonRankLowerGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonStoppingGoodEvent

/-! The uniform lower tail in Corwin–Hammond Lemma 5.2. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace PathLaws.DL

-- The variance-one bridge on [-A,A] has duration 2A and exponent -u²/A.
private theorem bridge_budget (A η : ℝ) (hA : 0 < A) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ u : ℝ, 0 < u ∧ Real.exp 2 * Real.exp (-(u ^ 2) / A) ≤ η / 2 := by
  have hq : 0 < 2 / η := by positivity
  have hq1 : 1 ≤ 2 / η := (le_div_iff₀ hη).2 (by linarith)
  have hl : 0 ≤ Real.log (2 / η) := Real.log_nonneg hq1
  let u := Real.sqrt (A * (2 + Real.log (2 / η)))
  have hu : 0 < u := Real.sqrt_pos.2 (mul_pos hA (by linarith))
  have husq : u ^ 2 = A * (2 + Real.log (2 / η)) := Real.sq_sqrt (by positivity)
  refine ⟨u, hu, ?_⟩
  have he : -(u ^ 2) / A = -(2 + Real.log (2 / η)) := by rw [husq]; field_simp
  rw [he, show -(2 + Real.log (2 / η)) = -2 - Real.log (2 / η) by ring,
    Real.exp_sub, Real.exp_neg, Real.exp_log hq]
  have hepos : Real.exp 2 ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp
  norm_num

/-- Corwin–Hammond Lemma 5.2, (28), for the normalized melon. The strict
crossing cutoff is `-(b + u)`; the variance-one bridge duration is `2 * A`.
The fixed-time bounds are `rescaledMelon_normalized_rank_lower_tail` and the
bridge comparison is `rescaledMelon_rank_lower_step`. -/
theorem rescaledMelon_normalized_uniform_rank_lower_tail
    (rank : ℕ) {U V A : ℝ}
    (hL : U ≤ -A) (hA : 0 < A) (hR : A ≤ V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ m : ℕ in atTop,
      ∃ hi : rank < m + 2,
        let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
          (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
            (rescaledMelonNormalizedWindow U V)
        P.real {X | ∃ t : Icc U V,
          t.val ∈ Icc (-A) A ∧ X ⟨rank, hi⟩ t < -M} ≤ ε := by
  classical
  induction rank using Nat.strong_induction_on generalizing ε with
  | ind rank ih =>
    let η := min ε 1
    have hη : 0 < η := lt_min hε (by norm_num)
    have hη1 : η ≤ 1 := min_le_right _ _
    have hηε : η ≤ ε := min_le_left _ _
    let l : Icc U V := ⟨-A, hL, by linarith⟩
    let r : Icc U V := ⟨A, by linarith, hR⟩
    -- The predecessor is vacuous at rank zero; otherwise use the induction.
    have hpred : ∃ x : ℝ, 0 ≤ x ∧ ∀ᶠ m : ℕ in atTop,
        let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
          (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
            (rescaledMelonNormalizedWindow U V)
        P.real {X | ∃ j : Fin (m + 2), j.val + 1 = rank ∧
          ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ X j t < -x} ≤ η / 4 := by
      by_cases hz : rank = 0
      · refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
        intro m
        have he : {X : Fin (m + 2) → C(Icc U V, ℝ) |
            ∃ j : Fin (m + 2), j.val + 1 = rank ∧
              ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ X j t < -(0 : ℝ)} = ∅ := by
          ext X; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨j, hj, _⟩; omega
        rw [he]; dsimp; rw [measureReal_empty]; positivity
      · have hr : rank - 1 < rank := by omega
        obtain ⟨x, hx, ht⟩ := ih (rank - 1) hr (η / 4) (by positivity)
        refine ⟨x, hx.le, ?_⟩
        filter_upwards [ht] with m hm
        obtain ⟨hi, hm⟩ := hm
        apply (measureReal_mono (μ := (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
          (rescaledMelonNormalizedWindow U V)) ?_).trans hm
        intro X hX
        obtain ⟨j, hj, t, ht, hc⟩ := hX
        have hj' : j = ⟨rank - 1, hi⟩ := Fin.ext (by dsimp; omega)
        exact ⟨t, ht, hj' ▸ hc⟩
    obtain ⟨x, _, hp⟩ := hpred
    -- Apply the actual fixed-rank lower law at each deterministic endpoint.
    obtain ⟨d, hd, hleft⟩ := rescaledMelon_normalized_rank_lower_tail U V l rank (η / 8) (by
      positivity)
    obtain ⟨e, _, hright⟩ := rescaledMelon_normalized_rank_lower_tail U V r rank (η / 8) (by
      positivity)
    obtain ⟨u, hu, hub⟩ := bridge_budget A η hA hη hη1
    -- Fix one endpoint threshold and the explicit bridge budget before choosing m.
    let b := max (x + Real.sqrt A) (max d e)
    have hbx : Real.sqrt A ≤ b - x := by
      dsimp [b]
      linarith only [le_max_left (x + Real.sqrt A) (max d e)]
    have hbd : d ≤ b := (le_max_left d e).trans (le_max_right _ _)
    have hbe : e ≤ b := (le_max_right d e).trans (le_max_right _ _)
    have hb : 0 ≤ b := hd.trans hbd
    refine ⟨b + u, by linarith, ?_⟩
    filter_upwards [hp, hleft, hright,
      (tendsto_add_atTop_nat 1).eventually (rescaledMelonTime_eventually_pos_at U),
      eventually_ge_atTop rank] with m hp hl hr hc hm
    obtain ⟨hi, hl⟩ := hl
    obtain ⟨_, hr⟩ := hr
    have hinext : rank + 1 < m + 2 := by omega
    let i : Fin (m + 2) := ⟨rank, hi⟩
    let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow U V)
    let D : Set (Fin (m + 2) → C(Icc U V, ℝ)) :=
      {X | ∃ j : Fin (m + 2), j.val + 1 = rank ∧
        ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ X j t < -x}
    let B : Set (Fin (m + 2) → C(Icc U V, ℝ)) := {X | X i l < -b}
    let C : Set (Fin (m + 2) → C(Icc U V, ℝ)) := {X | X i r < -b}
    let G : Set (Fin (m + 2) → C(Icc U V, ℝ)) := {X |
      (∀ j : Fin (m + 2), j.val + 1 = i.val →
        ∀ t : Icc U V, t.val ∈ Icc (-A) A → -x ≤ X j t) ∧
      -b ≤ X i l ∧ -b ≤ X i r}
    let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
      (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
        (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
    have hB : P.real B < η / 8 := by
      apply (measureReal_mono (μ := P) (show B ⊆ {X | X i l < -d} from ?_)).trans_lt hl
      intro X hX; exact hX.trans_le (neg_le_neg hbd)
    have hC : P.real C < η / 8 := by
      apply (measureReal_mono (μ := P) (show C ⊆ {X | X i r < -e} from ?_)).trans_lt hr
      intro X hX; exact hX.trans_le (neg_le_neg hbe)
    -- A bad exterior is covered by the predecessor crossing and endpoint tails.
    have hcover : Gᶜ ⊆ D ∪ B ∪ C := by
      intro X hX
      simp only [G, D, B, C, mem_compl_iff, mem_ofPred_eq, not_and_or,
        not_forall, not_le, mem_union] at hX ⊢
      dsimp [i] at hX
      rcases hX with ⟨j, hj, t, ht, hc⟩ | hl | hr
      · exact Or.inl (Or.inl ⟨j, hj, t, ht, hc⟩)
      · exact Or.inl (Or.inr hl)
      · exact Or.inr hr
    have hbad : P.real Gᶜ ≤ η / 2 := by
      have h₁ := measureReal_mono (μ := P) hcover
      have h₂ := measureReal_union_le (μ := P) (D ∪ B) C
      have h₃ := measureReal_union_le (μ := P) D B
      change P.real D ≤ η / 4 at hp
      linarith
    -- The rank step adds the bridge crossing budget to the bad exterior.
    have hstep := rescaledMelon_rank_lower_step m i hinext hL hA hR hc hbx hu
    refine ⟨hi, ?_⟩
    change P.real {X | ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ X i t < -(b + u)} ≤ ε
    have heq : -(b + u) = -b - u := by ring
    rw [heq]
    change P.real {X | ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ X i t < -b - u} ≤ P.real Gᶜ + _ at hstep
    linarith

end PathLaws.DL
