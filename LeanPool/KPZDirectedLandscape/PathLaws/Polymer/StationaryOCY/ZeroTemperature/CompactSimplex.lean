/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeAux
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Compact simplex -/

@[expose] public section

/-!
# Geometry of the compact jump simplex

The compact-simplex argument in R, `FE_blpp`, preceding `low_B13`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace PathLaws.StationaryOCY.CompactLaplaceAux

/-- The compact simplex used in R, `FE_blpp`. -/
def truncatedSimplex (m : ℕ) (R : ℝ) : Set (JumpTimes m) :=
  {γ | γ ∈ closedSimplex m ∧ jump γ (Fin.last m) ≤ R}

private theorem continuous_jump (m : ℕ) (j : Fin (m + 1)) :
    Continuous (fun γ : JumpTimes m => jump γ j) := by
  unfold jump
  split
  · exact continuous_const
  · exact continuous_apply _

/-- The truncated closed simplex is compact; R, `FE_blpp`. -/
theorem isCompact_truncatedSimplex (m : ℕ) (R : ℝ) :
    IsCompact (truncatedSimplex m R) := by
  have he : closedSimplex m =
      ⋂ j : Fin m, {γ | jump γ j.castSucc ≤ jump γ j.succ} := by
    ext γ
    simp only [closedSimplex, mem_ofPred_eq, Fin.monotone_iff_le_succ, mem_iInter]
  have hc : IsClosed (truncatedSimplex m R) := by
    unfold truncatedSimplex
    change IsClosed (closedSimplex m ∩ {γ | jump γ (Fin.last m) ≤ R})
    rw [he]
    exact (isClosed_iInter fun _ =>
      isClosed_le (continuous_jump _ _) (continuous_jump _ _)).inter
        (isClosed_le (continuous_jump _ _) continuous_const)
  apply (isCompact_Icc : IsCompact (Icc (0 : JumpTimes m) (fun _ => R))).of_isClosed_subset hc
  intro γ hγ
  constructor <;> intro j
  · simpa only [Pi.zero_apply, jump_succ] using (jump_bounds hγ.1 j.succ).1
  · exact (jump_succ γ j ▸ (jump_bounds hγ.1 j.succ).2).trans hγ.2

private theorem jump_combo {m : ℕ} (γ η : JumpTimes m) (t : ℝ)
    (j : Fin (m + 1)) :
    jump ((1 - t) • γ + t • η) j =
      (1 - t) * jump γ j + t * jump η j := by
  unfold jump
  split <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]

private theorem exists_strict_point (m : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ q : JumpTimes m, q ∈ simplex m ∧ jump q (Fin.last m) < R := by
  let q : JumpTimes m := fun j => R * ((j.val : ℝ) + 1) / ((m : ℝ) + 1)
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have hq (j : Fin (m + 1)) : jump q j = R * (j.val : ℝ) / ((m : ℝ) + 1) := by
    unfold jump
    split
    · next hj => simp only [hj, Nat.cast_zero, mul_zero, zero_div]
    · next hj =>
      dsimp only [q]
      rw [Nat.cast_sub (show 1 ≤ j.val by omega), Nat.cast_one]
      ring
  refine ⟨q, ?_, ?_⟩
  · intro i j hij
    rw [hq, hq]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hR) hden
  · rw [hq, Fin.val_last, div_lt_iff₀ hden]
    nlinarith only [hR]

/-- Strict paths with terminal time below the cutoff are dense in the compact
simplex; R, `FE_blpp`, the volume step before `low_B13`. -/
theorem truncatedSimplex_subset_closure (m : ℕ) (R : ℝ) (hR : 0 < R) :
    truncatedSimplex m R ⊆
      closure (simplex m ∩ {γ | jump γ (Fin.last m) < R}) := by
  obtain ⟨q, hq, hqR⟩ := exists_strict_point m R hR
  intro γ hγ
  have ht : Tendsto (fun t : ℝ => (1 - t) • γ + t • q) (𝓝[>] 0) (𝓝 γ) := by
    have hc : Continuous (fun t : ℝ => (1 - t) • γ + t • q) := by fun_prop
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t ht0 ht1
  have htpos : 0 < t := ht0
  have htnonneg : 0 ≤ 1 - t := (sub_pos.mpr ht1).le
  constructor
  · intro i j hij
    rw [jump_combo, jump_combo]
    have ha := mul_le_mul_of_nonneg_left (hγ.1 hij.le) htnonneg
    have hb := mul_lt_mul_of_pos_left (hq hij) htpos
    linarith only [ha, hb]
  · change jump ((1 - t) • γ + t • q) (Fin.last m) < R
    rw [jump_combo]
    have ha := mul_le_mul_of_nonneg_left hγ.2 htnonneg
    have hb := mul_lt_mul_of_pos_left hqR htpos
    nlinarith only [ha, hb]

/-- Every ball about a point of the compact simplex has positive strict-simplex
volume; R, `FE_blpp`, the volume step before `low_B13`. -/
theorem ball_inter_volume_pos (m : ℕ) (R : ℝ) (hR : 0 < R)
    (r : ℝ) (hr : 0 < r) (γ : truncatedSimplex m R) :
    0 < volume (ball γ.val r ∩ (truncatedSimplex m R ∩ simplex m)) := by
  let U : Set (JumpTimes m) := simplex m ∩ {η | jump η (Fin.last m) < R}
  have ho : IsOpen U := (isOpen_simplex m).inter
    (isOpen_lt (continuous_jump _ _) continuous_const)
  have hne : (ball γ.val r ∩ U).Nonempty := by
    obtain ⟨η, hηball, hηU⟩ := mem_closure_iff_nhds.mp
      (truncatedSimplex_subset_closure m R hR γ.property)
        (ball γ.val r) (ball_mem_nhds _ hr)
    exact ⟨η, hηball, hηU⟩
  apply ((isOpen_ball.inter ho).measure_pos volume hne).trans_le
  apply measure_mono
  rintro η ⟨hηball, hη, hηR⟩
  exact ⟨hηball, ⟨hη.monotone, hηR.le⟩, hη⟩

/-- Compactness makes the positive ball-volume bound uniform in its centre;
R, `FE_blpp`, the volume step before `low_B13`. -/
theorem uniform_ball_volume (m : ℕ) (R : ℝ) (hR : 0 < R)
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : truncatedSimplex m R,
      c ≤ volume.real (ball γ.val r ∩ (truncatedSimplex m R ∩ simplex m)) := by
  classical
  let K := truncatedSimplex m R
  have hK := isCompact_truncatedSimplex m R
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun γ : K => ball γ.val (r / 2)) (fun _ => isOpen_ball) (by
      intro γ hγ
      exact mem_iUnion.mpr ⟨⟨γ, hγ⟩, mem_ball_self (half_pos hr)⟩)
  have hpos (γ : K) :
      0 < volume.real (ball γ.val (r / 2) ∩ (K ∩ simplex m)) := by
    apply ENNReal.toReal_pos
    · exact (ball_inter_volume_pos m R hR (r / 2) (half_pos hr) γ).ne'
    · exact ne_of_lt (lt_of_le_of_lt (measure_mono fun _ h => h.2.1)
        hK.measure_lt_top)
  obtain ⟨c, hc, hcs⟩ : ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ s,
      c ≤ volume.real (ball γ.val (r / 2) ∩ (K ∩ simplex m)) := by
    refine Finset.induction_on s ?_ ?_
    · exact ⟨1, zero_lt_one, by simp only [Finset.notMem_empty, false_implies, implies_true]⟩
    · intro γ s _ ih
      obtain ⟨c, hc, hcs⟩ := ih
      refine ⟨min c (volume.real (ball γ.val (r / 2) ∩ (K ∩ simplex m))),
        lt_min hc (hpos γ), ?_⟩
      intro η hη
      rcases Finset.mem_insert.mp hη with rfl | hη
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hcs η hη)
  refine ⟨c, hc, fun γ => ?_⟩
  obtain ⟨η, hηs, hγη⟩ := mem_iUnion₂.mp (hs γ.property)
  apply (hcs η hηs).trans
  have hfinite : volume (ball γ.val r ∩ (K ∩ simplex m)) ≠ ∞ :=
    ((measure_mono (inter_subset_right.trans inter_subset_left)).trans_lt hK.measure_lt_top).ne
  apply measureReal_mono _ hfinite
  rintro ζ ⟨hζη, hζ⟩
  refine ⟨?_, hζ⟩
  calc
    dist ζ γ.val ≤ dist ζ η.val + dist η.val γ.val := dist_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add hζη (by simpa only [mem_ball, dist_comm] using hγη)
    _ = r := add_halves r

end PathLaws.StationaryOCY.CompactLaplaceAux
