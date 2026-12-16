/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Geometry.Tracking

/-! # Common vertices of walks tracking nonparallel lines

The entire argument reduces
to finite lattice crossings, including the vertical-direction case.
-/

public section

open Filter AhlbergHoffman.Planar

namespace AhlbergHoffman.Strict.R415.P1

theorem meet_of_tracking_nonzero_fst (p q : ℤ → ℤ × ℤ)
    (hp : ∀ i, squareLattice.Adj (p i) (p (i + 1)))
    (hq : ∀ i, squareLattice.Adj (q i) (q (i + 1))) (t u : ℤ → ℝ)
    (htb : Tendsto t atBot atBot) (htt : Tendsto t atTop atTop)
    (hub : Tendsto u atBot atBot) (hut : Tendsto u atTop atTop)
    (a b : ℝ × ℝ) (C D : ℝ) (ha : a.1 ≠ 0) (hb : b.1 ≠ 0)
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0)
    (hpC : ∀ i, |(p i).1 - a.1 * t i| ≤ C ∧ |(p i).2 - a.2 * t i| ≤ C)
    (hqD : ∀ i, |(q i).1 - b.1 * u i| ≤ D ∧ |(q i).2 - b.2 * u i| ≤ D) :
    ∃ i j, p i = q j := by
  obtain ⟨p', hp', hpb, hpt, hpO⟩ := exists_oriented_coordinate p hp Prod.fst t htb htt a.1 C ha
    (fun i => (hpC i).1)
  obtain ⟨q', hq', hqb, hqt, hqO⟩ := exists_oriented_coordinate q hq Prod.fst u hub hut b.1 D hb
    (fun i => (hqD i).1)
  let A := C + |a.2 / a.1| * C
  let B := D + |b.2 / b.1| * D
  have hpS (i : ℤ) : |(p' i).2 - (a.2 / a.1) * (p' i).1| ≤ max A B := by
    obtain ⟨j, hj⟩ := hpO i
    rw [hj]
    exact (slope_bound_of_tracking _ _ _ _ _ _ ha (hpC j).1 (hpC j).2).trans (le_max_left A B)
  have hqS (i : ℤ) : |(q' i).2 - (b.2 / b.1) * (q' i).1| ≤ max A B := by
    obtain ⟨j, hj⟩ := hqO i
    rw [hj]
    exact (slope_bound_of_tracking _ _ _ _ _ _ hb (hqD j).1 (hqD j).2).trans (le_max_right A B)
  have hne : a.2 / a.1 ≠ b.2 / b.1 := by
    intro he
    have hmul := (div_eq_div_iff ha hb).mp he
    apply hdet
    nlinarith only [hmul]
  have hmeet : ∃ i j, p' i = q' j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact twoSided_meet_of_slope_bounds p' q' hp' hq' hpb hpt hqb hqt _ _ _ h hpS hqS
    · obtain ⟨j, i, hi⟩ := twoSided_meet_of_slope_bounds q' p' hq' hp' hqb hqt hpb hpt
        _ _ _ h hqS hpS
      exact ⟨i, j, hi.symm⟩
  obtain ⟨i, j, hij⟩ := hmeet
  obtain ⟨i₀, hi₀⟩ := hpO i
  obtain ⟨j₀, hj₀⟩ := hqO j
  exact ⟨i₀, j₀, hi₀.symm.trans (hij.trans hj₀)⟩

theorem meet_of_tracking_zero_fst (p q : ℤ → ℤ × ℤ)
    (hp : ∀ i, squareLattice.Adj (p i) (p (i + 1)))
    (hq : ∀ i, squareLattice.Adj (q i) (q (i + 1))) (t u : ℤ → ℝ)
    (htb : Tendsto t atBot atBot) (htt : Tendsto t atTop atTop)
    (hub : Tendsto u atBot atBot) (hut : Tendsto u atTop atTop)
    (a b : ℝ × ℝ) (C D : ℝ) (ha : a.1 = 0)
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0)
    (hpC : ∀ i, |(p i).1 - a.1 * t i| ≤ C ∧ |(p i).2 - a.2 * t i| ≤ C)
    (hqD : ∀ i, |(q i).1 - b.1 * u i| ≤ D ∧ |(q i).2 - b.2 * u i| ≤ D) :
    ∃ i j, p i = q j := by
  have ha' : a.2 ≠ 0 := by intro h; apply hdet; simp only [ha, h, zero_mul, sub_zero]
  have hb : b.1 ≠ 0 := by intro h; apply hdet; simp only [ha, h, zero_mul, mul_zero, sub_self]
  obtain ⟨p', hp', hpb, hpt, hpO⟩ := exists_oriented_coordinate p hp Prod.snd t htb htt a.2 C ha'
    (fun i => (hpC i).2)
  obtain ⟨q', hq', hqb, hqt, hqO⟩ := exists_oriented_coordinate q hq Prod.fst u hub hut b.1 D hb
    (fun i => (hqD i).1)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hpC 0).1
  have hceil : (0 : ℤ) ≤ ⌈C⌉ := by exact_mod_cast hC.trans (Int.le_ceil C)
  have hpX : ∀ i, -⌈C⌉ - 1 ≤ (p' i).1 ∧ (p' i).1 ≤ ⌈C⌉ + 1 := by
    intro i
    obtain ⟨j, hj⟩ := hpO i
    rw [hj]
    have hx : |((p j).1 : ℝ)| ≤ C := by simpa only [ha, zero_mul, sub_zero] using (hpC j).1
    have hxi : |(p j).1| ≤ ⌈C⌉ := by exact_mod_cast hx.trans (Int.le_ceil C)
    have hxi' := abs_le.mp hxi
    omega
  obtain ⟨i, j, hij⟩ := twoSided_meet_of_vertical_strip p' q' hp' hq' hpb hpt hqb hqt
    (-⌈C⌉ - 1) (⌈C⌉ + 1) (by omega) hpX
  obtain ⟨i₀, hi₀⟩ := hpO i
  obtain ⟨j₀, hj₀⟩ := hqO j
  exact ⟨i₀, j₀, hi₀.symm.trans (hij.trans hj₀)⟩

/-- Bounded tracking of two nonparallel lines forces a common lattice vertex. -/
theorem twoSided_meet_of_tracking (p q : ℤ → ℤ × ℤ)
    (hp : ∀ i, squareLattice.Adj (p i) (p (i + 1)))
    (hq : ∀ i, squareLattice.Adj (q i) (q (i + 1))) (t u : ℤ → ℝ)
    (htb : Tendsto t atBot atBot) (htt : Tendsto t atTop atTop)
    (hub : Tendsto u atBot atBot) (hut : Tendsto u atTop atTop)
    (a b : ℝ × ℝ) (C D : ℝ) (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0)
    (hpC : ∀ i, |(p i).1 - a.1 * t i| ≤ C ∧ |(p i).2 - a.2 * t i| ≤ C)
    (hqD : ∀ i, |(q i).1 - b.1 * u i| ≤ D ∧ |(q i).2 - b.2 * u i| ≤ D) :
    ∃ i j, p i = q j := by
  by_cases ha : a.1 = 0
  · exact meet_of_tracking_zero_fst p q hp hq t u htb htt hub hut a b C D ha hdet hpC hqD
  by_cases hb : b.1 = 0
  · have hdet' : b.1 * a.2 - b.2 * a.1 ≠ 0 := by
      intro he
      apply hdet
      nlinarith only [he]
    obtain ⟨j, i, hij⟩ := meet_of_tracking_zero_fst q p hq hp u t hub hut htb htt b a D C
      hb hdet' hqD hpC
    exact ⟨i, j, hij.symm⟩
  · exact meet_of_tracking_nonzero_fst p q hp hq t u htb htt hub hut a b C D ha hb hdet hpC hqD

end AhlbergHoffman.Strict.R415.P1
