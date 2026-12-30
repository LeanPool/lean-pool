/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawInterface
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicTimeGrid

/-! # Continuum dyadic landscape law interface -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- Dyadic times, represented with a positive power-of-two denominator
(DOV `L:landscape-S`). -/
abbrev DyadicClock :=
  {t : ℝ // ∃ k : ℕ, ∃ i : ℤ, (2 : ℝ)^k * t = (i : ℝ)}

/-- Strict intervals with dyadic endpoints (DOV `L:landscape-S`). -/
abbrev DyadicInterval :=
  {p : DyadicClock × DyadicClock // p.1.val < p.2.val}

/-- A dyadic landscape is a whole continuous sheet on every strict dyadic
interval (DOV `L:landscape-S`). -/
abbrev DyadicLandscape := DyadicInterval → C(ℝ × ℝ, ℝ)

/-- Dyadic clocks are countable by the explicit positive-denominator
parameterization (DOV `L:landscape-S`). -/
theorem countable_dyadicClock : Countable DyadicClock := by
  let f : ℕ × ℤ → DyadicClock := fun p =>
    ⟨(p.2 : ℝ) / (2 : ℝ)^p.1, ⟨p.1, p.2, by
      have hp : (2 : ℝ)^p.1 ≠ 0 := by positivity
      field_simp⟩⟩
  have hsurj : Function.Surjective f := by
    intro t
    obtain ⟨k, i, hi⟩ := t.property
    refine ⟨(k, i), ?_⟩
    apply Subtype.ext
    have hp : (2 : ℝ)^k ≠ 0 := by positivity
    change (i : ℝ) / (2 : ℝ)^k = t.val
    apply (div_eq_iff hp).2
    nlinarith [hi]
  exact hsurj.countable

/-- Strict dyadic intervals are countable as a subtype of two clocks. -/
theorem countable_dyadicInterval : Countable DyadicInterval := by
  exact @Function.Injective.countable DyadicInterval (DyadicClock × DyadicClock)
    (by
      let : Countable DyadicClock := countable_dyadicClock
      infer_instance) Subtype.val Subtype.val_injective

/-- The three source clauses for the countable family of dyadic whole-sheet
coordinates (DOV `D:directed-landscape`, `L:landscape-S`). -/
def IsDyadicLandscapeLaw (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) : Prop :=
  (∀ (I : DyadicInterval),
    P.toMeasure.map (fun f => f I) =
      σ.toMeasure.map (continuumLandscapeScaleSheet
        (I.val.2.val - I.val.1.val) (sub_pos.mpr I.property))) ∧
  (∀ (k : ℕ) (I : Fin k → DyadicInterval),
    (∀ i j, i ≠ j → (I i).val.2.val ≤ (I j).val.1.val ∨
      (I j).val.2.val ≤ (I i).val.1.val) →
    iIndepFun (fun i f => f (I i)) P.toMeasure) ∧
  (∀ᵐ f ∂P.toMeasure, ∀ (t r s : DyadicClock) (x y : ℝ)
      (htr : t.val < r.val) (hrs : r.val < s.val),
    (∀ z : ℝ,
      f ⟨(t, r), htr⟩ (x, z) + f ⟨(r, s), hrs⟩ (z, y) ≤
        f ⟨(t, s), htr.trans hrs⟩ (x, y)) ∧
    ∃ z : ℝ,
      f ⟨(t, r), htr⟩ (x, z) + f ⟨(r, s), hrs⟩ (z, y) =
        f ⟨(t, s), htr.trans hrs⟩ (x, y))

/-- A finite family of dyadic endpoints admits one common level, with integer
numerators at that level (DOV `L:landscape-S`). -/
theorem finite_common_dyadicClockLevel (F : Finset DyadicClock) :
    ∃ k : ℕ, ∀ t ∈ F, ∃ i : ℤ, (2 : ℝ)^k * t.val = (i : ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert t F ht ih =>
      obtain ⟨k, i, hi⟩ := t.property
      obtain ⟨l, hl⟩ := ih
      refine ⟨max k l, ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · refine ⟨(2 : ℤ)^(max k l - k) * i, ?_⟩
        have hk : k + (max k l - k) = max k l := by omega
        rw [← hk, pow_add, mul_comm ((2 : ℝ)^k), mul_assoc, hi]
        have hex : max k l - k = k + (max k l - k) - k := by omega
        rw [hex]
        push_cast
        simp only [Nat.add_sub_cancel_left]
      · obtain ⟨i, hi⟩ := hl u hu
        refine ⟨(2 : ℤ)^(max k l - l) * i, ?_⟩
        have hk : l + (max k l - l) = max k l := by omega
        rw [← hk, pow_add, mul_comm ((2 : ℝ)^l), mul_assoc, hi]
        have hex : max k l - l = l + (max k l - l) - l := by omega
        rw [hex]
        push_cast
        simp only [Nat.add_sub_cancel_left]

/-- Every finite family of strict dyadic intervals has a common endpoint
resolution and integer numerators for both endpoints (DOV `L:landscape-S`). -/
theorem finite_common_dyadicIntervalLevel (F : Finset DyadicInterval) :
    ∃ k : ℕ, ∀ I ∈ F, ∃ a b : ℤ,
      (2 : ℝ)^k * I.val.1.val = (a : ℝ) ∧
      (2 : ℝ)^k * I.val.2.val = (b : ℝ) := by
  classical
  let E : Finset DyadicClock := F.image (fun I => I.val.1) ∪ F.image (fun I => I.val.2)
  obtain ⟨k, hk⟩ := finite_common_dyadicClockLevel E
  refine ⟨k, ?_⟩
  intro I hI
  obtain ⟨a, ha⟩ := hk I.val.1 (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨I, hI, rfl⟩)))
  obtain ⟨b, hb⟩ := hk I.val.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨I, hI, rfl⟩)))
  exact ⟨a, b, ha, hb⟩

end PathLaws.DL
