/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Hitting events for compact intervals -/

public section

open MeasureTheory Set

namespace FPPLattice

/-- The event that the random set hits the closed interval with these endpoints. -/
@[expose] def intIntervalHit {Ω : Type*} (Z : Ω → Set ℝ) (a b : ℝ) : Set Ω :=
  {ω | (Z ω ∩ Icc a b).Nonempty}

/-- A fixed point with zero probability of being hit has rational neighborhoods
with positive probability of being missed. -/
theorem int_exists_rat_interval_miss {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Set ℝ)
    (hclosed : ∀ ω, IsClosed (Z ω))
    (hmeas : ∀ I : Set ℝ, IsCompact I → MeasurableSet {ω | (Z ω ∩ I).Nonempty})
    {x : ℝ} (hx : P {ω | x ∈ Z ω} = 0) :
    ∃ a b : ℚ, (a : ℝ) < x ∧ x < (b : ℝ) ∧ 0 < P (intIntervalHit Z a b)ᶜ := by
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hranti : Antitone r := by
    intro n m hnm
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  let K (n : ℕ) := Icc (x - r n) (x + r n)
  have hK : Antitone K := fun _ _ hnm =>
    Icc_subset_Icc (sub_le_sub_left (hranti hnm) _) (add_le_add_right (hranti hnm) _)
  let E (n : ℕ) := intIntervalHit Z (x - r n) (x + r n)
  have hE : Antitone E := by
    intro n m hnm ω hω
    exact Set.Nonempty.mono (inter_subset_inter_right _ (hK hnm)) hω
  have heq : (⋂ n, E n) = {ω | x ∈ Z ω} := by
    ext ω
    constructor
    · intro hω
      have hne (n : ℕ) : (Z ω ∩ K n).Nonempty := mem_iInter.mp hω n
      obtain ⟨y, hy⟩ :=
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun n => Z ω ∩ K n)
          (fun n => inter_subset_inter_right _ (hK (Nat.le_succ n))) hne
          (isCompact_Icc.inter_left (hclosed ω)) (fun _ => (hclosed ω).inter isClosed_Icc)
      have hyZ := (mem_iInter.mp hy 0).1
      have hyK (n : ℕ) : y ∈ K n := (mem_iInter.mp hy n).2
      have hxy : y = x := by
        by_contra hne'
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne'))
        have hp := hyK n
        have hle : |y - x| ≤ r n := abs_le.mpr ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
        exact (not_lt_of_ge hle) hn
      change x ∈ Z ω
      simpa only [hxy] using hyZ
    · intro hω
      exact mem_iInter.mpr fun n =>
        ⟨x, hω, sub_le_self _ (hr n).le, le_add_of_nonneg_right (hr n).le⟩
  have hsmall : ∃ n, P (E n) < 1 := by
    by_contra! h
    have hlim := hE.measure_iInter (μ := P) (fun n => (hmeas (K n) isCompact_Icc).nullMeasurableSet)
      ⟨0, measure_ne_top P _⟩
    rw [heq, hx] at hlim
    have : 1 ≤ (⨅ n, P (E n)) := le_iInf h
    rw [← hlim] at this
    exact (not_le_of_gt zero_lt_one) this
  obtain ⟨n, hn⟩ := hsmall
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (sub_lt_self x (hr n))
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (lt_add_of_pos_right x (hr n))
  refine ⟨a, b, ha₂, hb₁, ?_⟩
  have hsub : intIntervalHit Z a b ⊆ E n := fun _ hω =>
    hω.mono (inter_subset_inter_right _ (Icc_subset_Icc ha₁.le hb₂.le))
  have hlt : P (intIntervalHit Z a b) < 1 := (measure_mono hsub).trans_lt hn
  have hm : MeasurableSet (intIntervalHit Z a b) := hmeas _ isCompact_Icc
  rw [measure_compl hm (measure_ne_top P _), measure_univ]
  exact tsub_pos_of_lt hlt

/-- The independence assumption extends to intervals sharing a null endpoint. -/
theorem int_interval_hit_inter_eq_mul_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → Set ℝ)
    (hnoatom : ∀ x : ℝ, P {ω | x ∈ Z ω} = 0)
    (hind : ∀ a b c d : ℝ, b < c →
      P (intIntervalHit Z a b ∩ intIntervalHit Z c d) =
        P (intIntervalHit Z a b) * P (intIntervalHit Z c d))
    {a b c d : ℝ} (hbc : b ≤ c) :
    P (intIntervalHit Z a b ∩ intIntervalHit Z c d) =
      P (intIntervalHit Z a b) * P (intIntervalHit Z c d) := by
  rcases hbc.lt_or_eq with h | rfl
  · exact hind a b c d h
  let b' (n : ℕ) : ℝ := b - 1 / (n + 1)
  let A (n : ℕ) := intIntervalHit Z a (b' n)
  let B := intIntervalHit Z b d
  have hb' (n : ℕ) : b' n < b := sub_lt_self _ (by positivity)
  have hA : Monotone A := by
    intro n m hnm ω hω
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
    exact hω.mono (inter_subset_inter_right _ (Icc_subset_Icc le_rfl
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hnm') _)))
  have hae : intIntervalHit Z a b =ᵐ[P] (⋃ n, A n) := by
    have hnothit : ∀ᵐ ω ∂P, b ∉ Z ω := ae_iff.mpr (by simpa only [not_not] using hnoatom b)
    filter_upwards [hnothit] with ω hω
    constructor
    · rintro ⟨x, hx, hax, hxb⟩
      have hlt : x < b := hxb.lt_of_ne (fun h => hω (h ▸ hx))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact mem_iUnion.mpr ⟨n, x, hx, hax, by dsimp [b']; linarith only [hn]⟩
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact hn.mono (inter_subset_inter_right _ (Icc_subset_Icc le_rfl (hb' n).le))
  have hpair : Monotone (fun n => A n ∩ B) :=
    fun _ _ hnm => inter_subset_inter_left _ (hA hnm)
  change P (intIntervalHit Z a b ∩ B) = P (intIntervalHit Z a b) * P B
  have hB : B =ᵐ[P] B := Filter.Eventually.of_forall fun _ => Iff.rfl
  rw [measure_congr (ae_eq_set_inter hae hB),
    measure_congr hae, iUnion_inter, hpair.measure_iUnion, hA.measure_iUnion]
  simp_rw [show ∀ n, P (A n ∩ B) = P (A n) * P B from fun n => hind _ _ _ _ (hb' n)]
  exact (ENNReal.iSup_mul _ _).symm

end FPPLattice

end
