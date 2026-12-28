/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Density
public import LeanPool.LeeApex.Trace
public import LeanPool.LeeApex.Ordered
public import LeanPool.LeeApex.Entropy
public import LeanPool.LeeApex.GridSize
public import LeanPool.LeeApex.GridHom
public import LeanPool.LeeApex.GridRatio
public import LeanPool.LeeApex.SingleEdge

/-! The trace inequality bounds every logarithmic ratio from above.
Integer grids approach this bound with an error at most 8 / k. -/

@[expose] public section

namespace Apex
open Real

theorem positive_gap : triangleDensity single < density single ^ 3 := by
  rw [single_gap.2.1, single_gap.2.2]
  norm_num

theorem homCount_pos {n : ℕ} {G : Host n} (hu : Uniform 4 G) (hg : 0 < G.card)
    (hn : 0 < n) : 0 < homCount G := by
  have hv : 0 < volume G := by rw [volume_eq G hu]; positivity
  have h := (trace_bound G hn hv).1
  rw [trace_eq] at h
  exact_mod_cast h

private theorem ratio_upper (s : ℝ) (hs : s ∈ ratios) : s ≤ 7 / 2 := by
  obtain ⟨n, G, hu, hd, hd', rfl⟩ := hs
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro he
    simp [density, he] at hd
  have hv : 0 < volume G := by
    rw [volume_eq G hu]
    exact (div_pos_iff_of_pos_right (by positivity : 0 < (n : ℝ) ^ 4)).mp hd
  obtain ⟨ht, hb⟩ := trace_bound G hn hv
  rw [div_le_iff_of_neg (log_neg hd hd'), density, triangleDensity,
    ← volume_eq G hu, ← trace_eq, log_div hv.ne' (by positivity),
    log_div ht.ne' (by positivity), log_pow, log_pow]
  push_cast
  linarith only [hb]

private theorem grid_ratio {k : ℕ} (hk : 3 ≤ k) :
    ∃ s ∈ ratios, 7 / 2 - 8 / (k : ℝ) ≤ s := by
  have hm : k + 1 ≤ 4 ^ k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) k)
  obtain ⟨r, hl, he⟩ := Grid.size k (4 ^ k) (by omega) hm
  have hg : 0 < (Grid.graph k (4 ^ k) r).card :=
    Nat.pos_of_mul_pos_right ((by positivity : 0 < (4 ^ k : ℕ) ^ (2 * k)).trans_le hl)
  have hu := Grid.uniform k (4 ^ k) r
  have hp := homCount_pos hu hg (by unfold Grid.order; positivity)
  obtain ⟨s, hs, hr⟩ := Grid.ratio hk _ hu hl he hp (Grid.hom_upper k (4 ^ k) r)
  refine ⟨s, hs, le_trans ?_ hr⟩
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  nlinarith only [hk', sq_nonneg (k : ℝ)]

theorem sidorenko_exact : sidorenko = 7 / 2 := by
  obtain ⟨s, hs, _⟩ := grid_ratio (k := 3) le_rfl
  refine le_antisymm (csSup_le ⟨s, hs⟩ ratio_upper) ?_
  by_contra! h
  have hgap : 0 < 7 / 2 - sidorenko := sub_pos.mpr h
  obtain ⟨k, hk⟩ := exists_nat_gt (max 3 (8 / (7 / 2 - sidorenko)))
  have hk₃ : (3 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hk' : 3 ≤ k := by exact_mod_cast hk₃.le
  obtain ⟨r, hr, hl⟩ := grid_ratio hk'
  have hu : r ≤ sidorenko := le_csSup ⟨7 / 2, ratio_upper⟩ hr
  have herr : 8 / (k : ℝ) < 7 / 2 - sidorenko :=
    (div_lt_iff₀' (by linarith only [hk₃])).mpr
      ((div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hk))
  linarith only [hu, hl, herr]

end Apex
