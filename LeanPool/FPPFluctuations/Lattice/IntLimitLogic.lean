/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntLimitLogic.Deterministic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.Real.Lemmas
import LeanPool.FPPFluctuations.Lattice.IntLimitLogic.Grid
import LeanPool.FPPFluctuations.Lattice.IntLimitLogic.HitCount
import LeanPool.FPPFluctuations.Lattice.IntLimitLogic.IntervalEvents
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # The supporting line, sparse zeros and space superadditivity -/

public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace FPPLattice

private theorem int_ae_finite_of_positive_interval_miss {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Set ℝ)
    (hmeas : ∀ I : Set ℝ, IsCompact I → MeasurableSet {ω | (Z ω ∩ I).Nonempty})
    (hind : ∀ a b c d : ℝ, b ≤ c →
      P (intIntervalHit Z a b ∩ intIntervalHit Z c d) =
        P (intIntervalHit Z a b) * P (intIntervalHit Z c d))
    {a b : ℝ} (hab : a < b) (hmiss : 0 < P (intIntervalHit Z a b)ᶜ) :
    ∀ᵐ ω ∂P, (Z ω ∩ Icc a b).Finite := by
  classical
  let A (n : ℕ) (i : Fin (n + 1)) :=
    intIntervalHit Z (intGridPoint a b n i) (intGridPoint a b n ((i : ℕ) + 1))
  let C (n : ℕ) (ω : Ω) : ℝ :=
    ∑ i, (A n i).indicator (fun _ => (1 : ℝ)) ω
  let F (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (C n ω)
  have hA (n : ℕ) (i : Fin (n + 1)) : MeasurableSet (A n i) := hmeas _ isCompact_Icc
  have hF (n : ℕ) : Measurable (F n) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_fun_sum Finset.univ
      (fun i _ => measurable_const.indicator (hA n i)))
  have hbound (n : ℕ) : (∫⁻ ω, F n ω ∂P) ≤ ENNReal.ofReal (1 / (P (intIntervalHit Z a b)ᶜ).toReal)
    := by
    refine int_lintegral_hit_count_le P (A n) (hA n) ?_ _ hmiss ?_
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hind _ _ _ _ (int_grid_point_succ_le_of_lt hab.le h)
      · rw [inter_comm, mul_comm]
        exact hind _ _ _ _ (int_grid_point_succ_le_of_lt hab.le h)
    · intro i ω hω hi
      exact hω (hi.mono (inter_subset_inter_right _ (int_grid_cell_subset hab.le i)))
  have hlim := lintegral_liminf_le hF (u := atTop) (μ := P)
  have hlimbound : liminf (fun n => ∫⁻ ω, F n ω ∂P) atTop ≤
      ENNReal.ofReal (1 / (P (intIntervalHit Z a b)ᶜ).toReal) := by
    refine liminf_le_of_le (by isBoundedDefault) fun q hq => ?_
    obtain ⟨n, hn⟩ := hq.exists
    exact hn.trans (hbound n)
  filter_upwards [ae_lt_top (Measurable.liminf hF)
    ((hlim.trans hlimbound).trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
  by_contra hf
  let : Infinite (Z ω ∩ Icc a b : Set ℝ) := Set.infinite_coe_iff.mpr hf
  let e := Infinite.natEmbedding (Z ω ∩ Icc a b : Set ℝ)
  have hcounts (k : ℕ) : ∀ᶠ n in atTop, (k : ℝ≥0∞) ≤ F n ω := by
    let x : Fin k ↪ ℝ := ⟨fun i => (e i : ℝ), fun _ _ h =>
      Fin.ext (e.injective (Subtype.ext h))⟩
    filter_upwards [int_eventually_grid_cells_injective hab x (fun i => (e i).property.2)] with n hn
    obtain ⟨f, hcell⟩ := hn
    have hh (i : Fin k) : ω ∈ A n (f i) := ⟨x i, (e i).property.1, hcell i⟩
    let X (j : Fin (n + 1)) := (A n j).indicator (fun _ => (1 : ℝ)) ω
    have hsum : (∑ i : Fin k, X (f i)) = (k : ℝ) := by
      calc
        _ = ∑ _ : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun i _ => indicator_of_mem (hh i) _
        _ = _ := by simp
    have hle : (k : ℝ) ≤ C n ω := by
      rw [← hsum, ← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        indicator_nonneg (fun _ _ => zero_le_one) ω
    simpa only [F, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hle
  have htop : (⊤ : ℝ≥0∞) ≤ liminf (fun n => F n ω) atTop := by
    rw [← ENNReal.iSup_natCast]
    exact iSup_le fun k => le_liminf_of_le (by isBoundedDefault) (hcounts k)
  exact (not_le_of_gt hω) htop

/-- A random closed set with null fixed-point hits and independent separated
interval hits is almost surely locally finite. -/
theorem int_zero_projection_locally_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Set ℝ)
    (hclosed : ∀ ω, IsClosed (Z ω))
    (hmeas : ∀ I : Set ℝ, IsCompact I → MeasurableSet {ω | (Z ω ∩ I).Nonempty})
    (hnoatom : ∀ x : ℝ, P {ω | x ∈ Z ω} = 0)
    (hind : ∀ a b c d : ℝ, b < c →
      P ({ω | (Z ω ∩ Icc a b).Nonempty} ∩ {ω | (Z ω ∩ Icc c d).Nonempty}) =
        P {ω | (Z ω ∩ Icc a b).Nonempty} * P {ω | (Z ω ∩ Icc c d).Nonempty}) :
    ∀ᵐ ω ∂P, ∀ I : Set ℝ, IsCompact I → (Z ω ∩ I).Finite := by
  classical
  let J := {p : ℚ × ℚ // (p.1 : ℝ) < (p.2 : ℝ) ∧ 0 < P (intIntervalHit Z p.1 p.2)ᶜ}
  let U (j : J) : Set ℝ := Ioo (j.val.1 : ℝ) j.val.2
  let K (j : J) : Set ℝ := Icc (j.val.1 : ℝ) j.val.2
  have hcover (x : ℝ) : x ∈ ⋃ j, U j := by
    obtain ⟨a, b, ha, hb, hmiss⟩ := int_exists_rat_interval_miss P Z hclosed hmeas (hnoatom x)
    exact mem_iUnion.mpr ⟨⟨(a, b), ha.trans hb, hmiss⟩, ha, hb⟩
  have hfinite (j : J) : ∀ᵐ ω ∂P, (Z ω ∩ K j).Finite :=
    int_ae_finite_of_positive_interval_miss P Z hmeas
      (fun _ _ _ _ => int_interval_hit_inter_eq_mul_of_le P Z hnoatom hind)
      j.property.1 j.property.2
  filter_upwards [ae_all_iff.2 hfinite] with ω hω
  intro I hI
  obtain ⟨s, hs⟩ := hI.elim_finite_subcover U (fun _ => isOpen_Ioo) (fun x _ => hcover x)
  refine (s.finite_toSet.biUnion (t := fun j => Z ω ∩ K j) (fun j _ => hω j)).subset ?_
  rintro x ⟨hxZ, hxI⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs hxI)
  exact mem_iUnion₂.mpr ⟨j, hj, hxZ, Ioo_subset_Icc_self hxj⟩

end FPPLattice

end
