/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173UniformStopGrid
public import LeanPool.C173.C173StoppedRiemann

/-! # Common uniform meshes and native harmonic terminal prefixes -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace C173

noncomputable section

/-- The cells starting strictly before the terminal date form a prefix. -/
theorem uniform_harmonic_prefix_exists {H : ℝ≥0} (hH : 0 < H) (m : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    ∃ k ≤ m + 1, ∀ j, (uniformStopGrid H m j : ℝ) < t ↔ j < k := by
  let active (j : ℕ) := (uniformStopGrid H m j : ℝ) < t
  have hback (i j : ℕ) (hij : i ≤ j) (hj : active j) : active i :=
    lt_of_le_of_lt
      (NNReal.coe_le_coe.2 ((uniformStopGrid_strictMono hH m).monotone hij)) hj
  have hterminal : ¬ active (m + 1) := by
    change ¬ (uniformStopGrid H m (m + 1) : ℝ) < t
    rw [uniformStopGrid_end]
    exact not_lt_of_ge ht.2
  exact Call11.strict_active_cutoff active hback (m + 1) hterminal

/-- Number of active cells of the common mesh for one physical date. -/
def uniformHarmonicPrefix {H : ℝ≥0} (hH : 0 < H) (m : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 (H : ℝ)) : ℕ :=
  Classical.choose (uniform_harmonic_prefix_exists hH m ht)

theorem uniformHarmonicPrefix_le {H : ℝ≥0} (hH : 0 < H) (m : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 (H : ℝ)) : uniformHarmonicPrefix hH m ht ≤ m + 1 :=
  (Classical.choose_spec (uniform_harmonic_prefix_exists hH m ht)).1

theorem uniformHarmonicPrefix_active {H : ℝ≥0} (hH : 0 < H) (m : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 (H : ℝ)) (j : ℕ) :
    j < uniformHarmonicPrefix hH m ht ↔ (uniformStopGrid H m j : ℝ) < t :=
  ((Classical.choose_spec (uniform_harmonic_prefix_exists hH m ht)).2 j).symm

theorem uniformHarmonicPrefix_end {H : ℝ≥0} (hH : 0 < H) (m : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 (H : ℝ)) :
    (uniformStopGrid H m (uniformHarmonicPrefix hH m ht) : ℝ) ∈ Icc t (H : ℝ) ∧
      (uniformStopGrid H m (uniformHarmonicPrefix hH m ht) : ℝ) - t ≤ uniformStopMesh H m := by
  let k := uniformHarmonicPrefix hH m ht
  have hge : t ≤ (uniformStopGrid H m k : ℝ) :=
    le_of_not_gt fun hb ↦ Nat.lt_irrefl k ((uniformHarmonicPrefix_active hH m ht k).mpr hb)
  have hle : (uniformStopGrid H m k : ℝ) ≤ (H : ℝ) := by
    have hn := NNReal.coe_le_coe.2 ((uniformStopGrid_strictMono hH m).monotone
      (uniformHarmonicPrefix_le hH m ht))
    simpa only [uniformStopGrid_end] using hn
  refine ⟨⟨hge, hle⟩, ?_⟩
  change (uniformStopGrid H m k : ℝ) - t ≤ uniformStopMesh H m
  rcases Nat.eq_zero_or_pos k with hz | hkp
  · rw [hz, uniformStopGrid_zero]
    simpa only [NNReal.coe_zero, zero_sub] using
      (neg_nonpos.mpr ht.1).trans (uniformStopMesh_nonneg H m)
  · have hprev : k - 1 < k := by omega
    have hb := (uniformHarmonicPrefix_active hH m ht (k - 1)).mp hprev
    have hstep := uniformStopGrid_step H m (k - 1)
    rw [show k - 1 + 1 = k by omega] at hstep
    linarith only [hb, hstep]

theorem uniformHarmonicPrefix_min {H : ℝ≥0} (hH : 0 < H) (m : ℕ) {s t : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ)) :
    min (uniformHarmonicPrefix hH m hs) (uniformHarmonicPrefix hH m ht) =
      uniformHarmonicPrefix hH m (show min s t ∈ Icc 0 (H : ℝ) from
        ⟨le_min hs.1 ht.1, min_le_left _ _ |>.trans hs.2⟩) := by
  apply le_antisymm
  · by_contra! h
    have hs' := (uniformHarmonicPrefix_active hH m hs _).mp (h.trans_le (min_le_left _ _))
    have ht' := (uniformHarmonicPrefix_active hH m ht _).mp (h.trans_le (min_le_right _ _))
    exact Nat.lt_irrefl _ ((uniformHarmonicPrefix_active hH m _ _).mpr (lt_min hs' ht'))
  · by_contra! h
    have hm := (uniformHarmonicPrefix_active hH m _ _).mp h
    exact Nat.lt_irrefl _
      (lt_min ((uniformHarmonicPrefix_active hH m hs _).mpr (hm.trans_le (min_le_left _ _)))
        ((uniformHarmonicPrefix_active hH m ht _).mpr (hm.trans_le (min_le_right _ _))))

end
end C173
